// SPDX-License-Identifier: MIT
// png-squeeze-01 entry: deterministic lossless PNG recompressor.
// Node 22, built-ins only. Reads $MAKEFUN_INPUT_DIR/<id>/image.png, writes
// $MAKEFUN_OUTPUT_DIR/<id>/image.png. Pipeline per image:
//  1. Decode to RGBA, analyse (opaque/grey/distinct colours).
//  2. Candidate forms (palette orders incl. co-occurrence chaining,
//     grey/RGB/RGBA, tRNS colour key) x per-row filters (fixed, min-sum,
//     fewest-distinct-pairs), screened by actual zlib level-6 bytes.
//  3. The best filtered stream is deflated at zlib level 9 with a strategy
//     sweep, plus a block-split variant (fresh Huffman per 32/64 KiB block
//     via Z_SYNC_FLUSH). On noisy streams (zlib-9 ratio > 0.022) a
//     from-scratch optimal-parse deflate (hash-chain sublen frontier,
//     shortest-path DP, both cost-model seeds, Huffman lengths from a heap)
//     runs as well, and the smallest deflate wins. Grey streams also get a
//     per-row brute-force filter pass, whose stream the optimal parse uses.
//  4. Self-verify by decoding the output and comparing RGBA exactly.
// Deterministic: fixed work counts everywhere, no clock, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateRawSync, deflateSync, inflateSync, constants } from 'node:zlib';

// ---------- CRC-32 / Adler-32 ----------
const CRC_TABLE: Int32Array = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG decode (to RGBA) ----------
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodePng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  if (bytes.length < 8 || SIG.some((v, i) => bytes[i] !== v)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header: { width: number; height: number; colourType: number } | null = null;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  if (!header || !ended || idat.length === 0) throw new Error('truncated PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('bad IDAT length');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0); }
    else if (ft === 2) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0); }
    else if (ft === 3) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1); }
    else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (!palette) throw new Error('palette missing');
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------- PNG encode ----------
function pngOf(chunks: Array<[string, Uint8Array]>): Uint8Array {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width); v.setUint32(4, height);
  d[8] = 8; d[9] = colourType;
  return d;
}

// ---------- Filters ----------
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); }
  else if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); }
  else if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); }
  else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
const PAIR_SEEN = new Uint32Array(65536);
let pairStamp = 0;
function pairsOf(row: Uint8Array): number {
  const stamp = ++pairStamp;
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (PAIR_SEEN[pair] !== stamp) { PAIR_SEEN[pair] = stamp; n++; }
  }
  return n;
}
type FilterChoice = number | 'minsum' | 'pairs';
function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: FilterChoice): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      const cost = choice === 'minsum' ? signedSum(trial[t]) : pairsOf(trial[t]);
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}
// Per-row filter by actual zlib-9 cost: each row's five filters are deflated
// with the previous 32 KiB of filtered data as dictionary, the smallest kept.
// Wins most on grey images with mixed row types; kept only when it beats the
// tournament winner, so it can never hurt the score, only the wall time.
function brute9(samples: Uint8Array, width: number, height: number, bpp: number): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride + 1));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      trial[t][0] = t;
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const before = raw.subarray(Math.max(0, at - 32768), at);
      const cost = deflateSync(trial[t], before.length === 0
        ? { level: 9, memLevel: 9 }
        : { level: 9, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// ---------- Analysis ----------
interface Colour { r: number; g: number; b: number; a: number; word: number; count: number }
function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours: Colour[] = [];
  for (const [word, count] of counts) {
    colours.push({ r: word & 0xff, g: (word >>> 8) & 0xff, b: (word >>> 16) & 0xff, a: (word >>> 24) & 0xff, word, count });
  }
  return { opaque, grey, colours };
}
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// ---------- Palette orders ----------
function paletteOrder(colours: Colour[], order: string): Colour[] {
  const lum = (c: Colour): number => 299 * c.r + 587 * c.g + 114 * c.b;
  return [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}
function zengOrder(colours: Colour[], rgba: Uint8Array, width: number, height: number): Colour[] {
  const n = colours.length;
  const pos = new Map<number, number>();
  colours.forEach((c, i) => pos.set(c.word, i));
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, rgba.length >>> 2);
  const co = new Float64Array(n * n);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const i = pos.get(u32[y * width + x]) as number;
      if (x + 1 < width) {
        const j = pos.get(u32[y * width + x + 1]) as number;
        if (i !== j) { co[i * n + j]++; co[j * n + i]++; }
      }
      if (y + 1 < height) {
        const j = pos.get(u32[(y + 1) * width + x]) as number;
        if (i !== j) { co[i * n + j]++; co[j * n + i]++; }
      }
    }
  }
  const transparent = colours.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || y.count - x.count);
  const opaque = colours.filter((c) => c.a === 255);
  const placed: Colour[] = [...transparent];
  const used = new Set<number>(transparent.map((c) => c.word));
  let cur: Colour | null = null;
  let bestFreq = -1;
  for (const c of opaque) if (c.count > bestFreq) { bestFreq = c.count; cur = c; }
  while (cur !== null) {
    placed.push(cur);
    used.add(cur.word);
    const ci = pos.get(cur.word) as number;
    let next: Colour | null = null;
    let nextScore = -1;
    for (const c of opaque) {
      if (used.has(c.word)) continue;
      const cj = pos.get(c.word) as number;
      const score = co[ci * n + cj] * 1000 + c.count;
      if (score > nextScore) { nextScore = score; next = c; }
    }
    cur = next;
  }
  return placed;
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  filterChoices: FilterChoice[];
}
function paletteForm(rgba: Uint8Array, entries: Colour[]): Form {
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(c.word, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]) as number;
  return { colourType: 3, bpp: 1, samples: indices, plte, trns, filterChoices: [0, 'pairs'] };
}
function channelForm(rgba: Uint8Array, grey: boolean, opaque: boolean): Form {
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  const n = rgba.length >>> 2;
  const samples = ct === 6 ? rgba : new Uint8Array(n * bpp);
  if (ct !== 6) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += bpp) {
      if (ct === 0) samples[s] = rgba[d];
      else if (ct === 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 3]; }
      else { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; }
    }
  }
  return { colourType: ct, bpp, samples, plte: null, trns, filterChoices: [0, 1, 2, 4, 'pairs'] };
}
function formsOf(rgba: Uint8Array, width: number, height: number): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    forms.push(paletteForm(rgba, paletteOrder(colours, 'count')));
    forms.push(paletteForm(rgba, paletteOrder(colours, 'luminance')));
    forms.push(paletteForm(rgba, zengOrder(colours, rgba, width, height)));
    if (grey) forms.push(channelForm(rgba, grey, opaque));
    else return forms;
  }
  forms.push(channelForm(rgba, grey, opaque));
  return forms;
}
function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// ---------- Deflate ----------
function deflateWhole(data: Uint8Array): Buffer {
  let best: Buffer | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (best === null || z.length < best.length) best = z;
  }
  return best as Buffer;
}
function deflateSplit(data: Uint8Array, blockSize: number, strategy: number): Buffer {
  const parts: Buffer[] = [];
  const nBlocks = Math.ceil(data.length / blockSize);
  for (let k = 0; k < nBlocks; k++) {
    const chunk = data.subarray(k * blockSize, Math.min(data.length, (k + 1) * blockSize));
    const last = k === nBlocks - 1;
    parts.push(deflateRawSync(chunk, {
      level: 9, memLevel: 9, strategy,
      flush: last ? constants.Z_FINISH : constants.Z_SYNC_FLUSH,
    }));
  }
  const head = Buffer.from([0x78, 0xda]);
  const tail = Buffer.alloc(4);
  tail.writeUInt32BE(adler32(data), 0);
  return Buffer.concat([head, ...parts, tail]);
}

// ---------- Optimal-parse deflate (zopfli-style, from scratch) ----------
// Replaces zlib for streams where it wins (see the ratio screen in
// compressImage). Three ideas, all reimplemented here:
//  * Per-position Pareto frontier of (match length, cheapest distance) —
//    the "sublen" table: for each length, the cheapest distance achieving
//    it. The DP can then take short matches at near distances, which a
//    longest/nearest-only candidate set cannot express.
//  * Shortest-path DP over literal + every length-symbol boundary, with the
//    Huffman cost model re-estimated from the previous parse. Two seeds are
//    tried per block (raw byte histogram = literal-heavy basin, greedy
//    parse = match-heavy basin); both refinement passes go to the winner.
//  * Plain Huffman lengths (heap) clamped to the bit limit, with the Kraft
//    sum repaired to exactly 1 on the count vector (zlib's combined move).
//    An earlier package-merge attempt built near-balanced trees (7.0 vs
//    2.7 bits/symbol on literal-heavy blocks) and is not used.
const OPT_LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const OPT_LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const OPT_DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const OPT_DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const OPT_LEN_SYM = new Uint16Array(259);
{ let s = 0; for (let l = 3; l <= 258; l++) { while (s < 28 && l >= OPT_LEN_BASE[s + 1]) s++; OPT_LEN_SYM[l] = 257 + s; } }
const OPT_DIST_SYM = new Uint8Array(32769);
{ let s = 0; for (let d = 1; d <= 32768; d++) { while (s < 29 && d >= OPT_DIST_BASE[s + 1]) s++; OPT_DIST_SYM[d] = s; } }
const OPT_LEN_BOUNDARY = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const OPT_CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const OPT_MAXR = 8;
const OPT_BLOCK = 65536;
const OPT_CHAIN = 64;

interface OptSym { lit: number; len: number; dist: number } // lit >= 0: literal; lit < 0: match (len, dist)
interface OptFrontier { cnt: Uint8Array; flen: Uint16Array; fdist: Uint16Array }

function optLengths(freq: Uint32Array, maxBits: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  interface HNode { w: number; sym: number; kids: HNode[] | null }
  const heap: HNode[] = syms.map((s) => ({ w: freq[s], sym: s, kids: null }));
  heap.sort((a, b) => a.w - b.w);
  const push = (x: HNode): void => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[i].w < heap[p].w) { const t = heap[i]; heap[i] = heap[p]; heap[p] = t; i = p; }
      else break;
    }
  };
  const pop = (): HNode => {
    const top = heap[0];
    const last = heap.pop() as HNode;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < heap.length && heap[l].w < heap[m].w) m = l;
        if (r < heap.length && heap[r].w < heap[m].w) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t; i = m;
      }
    }
    return top;
  };
  while (heap.length > 1) {
    const a = pop(), b = pop();
    push({ w: a.w + b.w, sym: -1, kids: [a, b] });
  }
  const walk = (nd: HNode, d: number): void => {
    if (nd.sym >= 0) { lengths[nd.sym] = Math.max(1, d); return; }
    walk((nd.kids as HNode[])[0], d + 1);
    walk((nd.kids as HNode[])[1], d + 1);
  };
  walk(heap[0], 0);
  // Clamp over-long codes, then repair the count vector to Kraft == 1.
  const blCount = new Uint32Array(maxBits + 1);
  for (const s of syms) {
    if (lengths[s] > maxBits) lengths[s] = maxBits;
    blCount[lengths[s]]++;
  }
  const target = 1 << maxBits;
  let kraftNum = 0;
  for (let l = 1; l <= maxBits; l++) kraftNum += blCount[l] * (1 << (maxBits - l));
  let guard = 0;
  while (kraftNum > target) {
    if (++guard > 100000) break;
    // Combined move: push one code one level deeper as two codes
    // (Kraft-neutral, count +1), then remove one overflow code at maxBits
    // (Kraft -1 unit, count -1). Net: Kraft -exactly 1 unit.
    let b = maxBits - 1;
    while (b > 0 && blCount[b] === 0) b--;
    if (b === 0) break;
    blCount[b]--;
    blCount[b + 1] += 2;
    blCount[maxBits]--;
    kraftNum -= 1;
  }
  const sorted = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let idx = 0;
  for (let l = 1; l <= maxBits; l++) {
    for (let k = 0; k < blCount[l]; k++) lengths[sorted[idx++]] = l;
  }
  return lengths;
}

function optCodes(lengths: Uint8Array): Uint32Array {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Uint16Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Uint32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) { code = (code + blCount[bits - 1]) << 1; nextCode[bits] = code; }
  const codes = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l > 0) {
      let c = nextCode[l]++;
      let rev = 0;
      for (let k = 0; k < l; k++) { rev = (rev << 1) | (c & 1); c >>>= 1; }
      codes[i] = rev;
    }
  }
  return codes;
}

class OptBitWriter {
  buf: Uint8Array;
  pos = 0;
  acc = 0;
  nbits = 0;
  constructor(cap: number) { this.buf = new Uint8Array(cap); }
  write(code: number, len: number): void {
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) { this.buf[this.pos++] = this.acc & 0xff; this.acc >>>= 8; this.nbits -= 8; }
  }
  flush(): Uint8Array {
    if (this.nbits > 0) { this.buf[this.pos++] = this.acc & 0xff; this.acc = 0; this.nbits = 0; }
    return this.buf.subarray(0, this.pos);
  }
}

function optFindFrontiers(data: Uint8Array, start: number, end: number, chainLimit: number): OptFrontier {
  const n = end - start;
  const base = Math.max(0, start - 32768);
  const cnt = new Uint8Array(n);
  const flen = new Uint16Array(n * OPT_MAXR);
  const fdist = new Uint16Array(n * OPT_MAXR);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(end - base).fill(-1);
  const hashAt = (p: number): number => {
    const v = (data[p] << 16) | (data[p + 1] << 8) | data[p + 2];
    return (Math.imul(v, 0x9e3779b1) >>> 16) & 0xffff;
  };
  for (let p = base; p < start; p++) {
    if (p + 2 >= end) break;
    const h = hashAt(p);
    prev[p - base] = head[h]; head[h] = p;
  }
  let prevLongestDist = 0;
  let prevLongestLen = 0;
  const candL = new Int16Array(OPT_MAXR + 1);
  const candD = new Int32Array(OPT_MAXR + 1);
  for (let i = 0; i < n; i++) {
    const p = start + i;
    const maxLen = Math.min(258, end - p);
    let nc = 0;
    if (prevLongestLen > 1 && prevLongestDist > 0 && p - prevLongestDist >= base) {
      const d = prevLongestDist;
      let l = 0;
      const lim = Math.min(maxLen, prevLongestLen - 1);
      while (l < lim && data[p - d + l] === data[p + l]) l++;
      if (l >= 3) { candL[nc] = l; candD[nc] = d; nc++; }
    }
    if (p + 2 < end) {
      const h = hashAt(p);
      let c = head[h];
      let tries = 0;
      let best = 0;
      while (c !== -1 && tries < chainLimit) {
        const dist = p - c;
        if (dist > 32768) break;
        tries++;
        // Verify the first three bytes ALWAYS: the hash is 16-bit, so
        // collisions happen, and the length check below only looks at
        // offset `best` — it cannot substitute for this check.
        if (data[c] !== data[p] || data[c + 1] !== data[p + 1] || data[c + 2] !== data[p + 2]) { c = prev[c - base]; continue; }
        if (best >= 3 && (best >= maxLen || data[c + best] !== data[p + best])) { c = prev[c - base]; continue; }
        let l = 3;
        while (l < maxLen && data[c + l] === data[p + l]) l++;
        if (l > best) {
          best = l;
          if (nc < OPT_MAXR + 1) { candL[nc] = l; candD[nc] = dist; nc++; }
          if (l >= maxLen) break;
        }
        c = prev[c - base];
      }
      prev[p - base] = head[h]; head[h] = p;
      for (let a = 1; a < nc; a++) {
        const L = candL[a], D = candD[a];
        let b = a - 1;
        while (b >= 0 && candD[b] > D) { candL[b + 1] = candL[b]; candD[b + 1] = candD[b]; b--; }
        candL[b + 1] = L; candD[b + 1] = D;
      }
      let kept = 0;
      let maxL = 0;
      for (let a = 0; a < nc; a++) {
        if (candL[a] > maxL) {
          maxL = candL[a];
          if (kept < OPT_MAXR) { flen[i * OPT_MAXR + kept] = candL[a]; fdist[i * OPT_MAXR + kept] = candD[a]; kept++; }
        }
      }
      cnt[i] = kept;
      prevLongestDist = maxL > 0 ? fdist[i * OPT_MAXR + kept - 1] : 0;
      prevLongestLen = maxL;
    } else {
      let kept = 0;
      let maxL = 0;
      for (let a = 0; a < nc; a++) {
        if (candL[a] > maxL) {
          maxL = candL[a];
          if (kept < OPT_MAXR) { flen[i * OPT_MAXR + kept] = candL[a]; fdist[i * OPT_MAXR + kept] = candD[a]; kept++; }
        }
      }
      cnt[i] = kept;
      prevLongestDist = 0; prevLongestLen = 0;
    }
  }
  return { cnt, flen, fdist };
}

function optGreedyParse(data: Uint8Array, start: number, end: number, fr: OptFrontier): OptSym[] {
  const n = end - start;
  const seq: OptSym[] = [];
  let i = 0;
  const bestAt = (j: number): [number, number] => {
    const k = fr.cnt[j];
    if (k === 0) return [0, 0];
    return [fr.flen[j * OPT_MAXR + k - 1], fr.fdist[j * OPT_MAXR + k - 1]];
  };
  while (i < n) {
    const [L, D] = bestAt(i);
    if (L >= 3 && i + 1 < n) {
      const [L2] = bestAt(i + 1);
      if (L2 > L) { seq.push({ lit: data[start + i], len: 0, dist: 0 }); i++; continue; }
    }
    if (L >= 3) { seq.push({ lit: -1, len: L, dist: D }); i += L; }
    else { seq.push({ lit: data[start + i], len: 0, dist: 0 }); i++; }
  }
  return seq;
}

function optFreqsOf(seq: OptSym[]): { llFreq: Uint32Array; dFreq: Uint32Array } {
  const llFreq = new Uint32Array(288);
  const dFreq = new Uint32Array(32);
  for (const s of seq) {
    if (s.lit >= 0) llFreq[s.lit]++;
    else { llFreq[OPT_LEN_SYM[s.len]]++; dFreq[OPT_DIST_SYM[s.dist]]++; }
  }
  llFreq[256] = 1;
  return { llFreq, dFreq };
}

function optDpParse(data: Uint8Array, start: number, end: number, fr: OptFrontier, llLengths: Uint8Array, distLengths: Uint8Array): OptSym[] {
  const n = end - start;
  const litCost = new Float64Array(256);
  for (let b = 0; b < 256; b++) litCost[b] = llLengths[b] === 0 ? 9 : llLengths[b];
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = (llLengths[OPT_LEN_SYM[l]] === 0 ? 7 : llLengths[OPT_LEN_SYM[l]]) + OPT_LEN_EXTRA[OPT_LEN_SYM[l] - 257];
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = (distLengths[OPT_DIST_SYM[d]] === 0 ? 5 : distLengths[OPT_DIST_SYM[d]]) + OPT_DIST_EXTRA[OPT_DIST_SYM[d]];
  const litPrefix = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) litPrefix[i + 1] = litPrefix[i] + litCost[data[start + i]];
  const cost = new Float64Array(n + 1).fill(Infinity);
  const dec = new Int32Array(n + 1);
  const decDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c0 = cost[i];
    if (!isFinite(c0)) continue;
    const nc = c0 + litCost[data[start + i]];
    if (nc < cost[i + 1]) { cost[i + 1] = nc; dec[i + 1] = 0; }
    const k = fr.cnt[i];
    if (k === 0) continue;
    const fbase = i * OPT_MAXR;
    let prevL = 0;
    for (let r = 0; r < k; r++) {
      const L = fr.flen[fbase + r];
      const D = fr.fdist[fbase + r];
      const dc = c0 + distCost[D];
      for (let bi = 0; bi < OPT_LEN_BOUNDARY.length; bi++) {
        const b = OPT_LEN_BOUNDARY[bi];
        if (b <= prevL) continue;
        if (b > L) break;
        // Dominance prune on the INCREMENTAL cost only (dist + len code):
        // if the literals covering the same span are no more expensive,
        // the match can never help (same landing position, no higher cost).
        const inc = distCost[D] + lenCost[b];
        if (inc >= litPrefix[i + b] - litPrefix[i]) continue;
        const mCost = dc + lenCost[b];
        if (mCost < cost[i + b]) { cost[i + b] = mCost; dec[i + b] = b; decDist[i + b] = D; }
      }
      if (L > prevL && L > 3 && OPT_LEN_BOUNDARY.indexOf(L) === -1) {
        const inc = distCost[D] + lenCost[L];
        if (inc < litPrefix[i + L] - litPrefix[i]) {
          const mCost = dc + lenCost[L];
          if (mCost < cost[i + L]) { cost[i + L] = mCost; dec[i + L] = L; decDist[i + L] = D; }
        }
      }
      prevL = L;
      if (L >= 258) break;
    }
  }
  const seq: OptSym[] = [];
  let i = n;
  while (i > 0) {
    const l = dec[i];
    if (l === 0) { seq.push({ lit: data[start + i - 1], len: 0, dist: 0 }); i -= 1; }
    else { seq.push({ lit: -1, len: l, dist: decDist[i] }); i -= l; }
  }
  seq.reverse();
  return seq;
}

function optEmitBlock(bw: OptBitWriter, seq: OptSym[], isLast: boolean, llLengths: Uint8Array, distLengths: Uint8Array): void {
  let hlit = 288; while (hlit > 257 && llLengths[hlit - 1] === 0) hlit--;
  let hdist = 32; while (hdist > 1 && distLengths[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist);
  all.set(llLengths.subarray(0, hlit), 0);
  all.set(distLengths.subarray(0, hdist), hlit);
  const clSeq: Array<{ sym: number; extra: number; bits: number }> = [];
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); clSeq.push({ sym: 18, extra: take - 11, bits: 7 }); r -= take; }
      while (r >= 3) { const take = Math.min(r, 10); clSeq.push({ sym: 17, extra: take - 3, bits: 3 }); r -= take; }
      while (r > 0) { clSeq.push({ sym: 0, extra: 0, bits: 0 }); r--; }
    } else {
      clSeq.push({ sym: v, extra: 0, bits: 0 });
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); clSeq.push({ sym: 16, extra: take - 3, bits: 2 }); r -= take; }
      while (r > 0) { clSeq.push({ sym: v, extra: 0, bits: 0 }); r--; }
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (const e of clSeq) clFreq[e.sym]++;
  const clLengths = optLengths(clFreq, 7);
  const clCodes = optCodes(clLengths);
  let hclen = 19;
  while (hclen > 4 && clLengths[OPT_CL_ORDER[hclen - 1]] === 0) hclen--;
  bw.write(isLast ? 1 : 0, 1);
  bw.write(2, 2);
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLengths[OPT_CL_ORDER[k]], 3);
  for (const e of clSeq) {
    bw.write(clCodes[e.sym], clLengths[e.sym]);
    if (e.bits) bw.write(e.extra, e.bits);
  }
  const llCodes = optCodes(llLengths);
  const dCodes = optCodes(distLengths);
  for (const s of seq) {
    if (s.lit >= 0) bw.write(llCodes[s.lit], llLengths[s.lit]);
    else {
      const ls = OPT_LEN_SYM[s.len];
      bw.write(llCodes[ls], llLengths[ls]);
      const eb = OPT_LEN_EXTRA[ls - 257];
      if (eb) bw.write(s.len - OPT_LEN_BASE[ls - 257], eb);
      const ds = OPT_DIST_SYM[s.dist];
      bw.write(dCodes[ds], distLengths[ds]);
      const deb = OPT_DIST_EXTRA[ds];
      if (deb) bw.write(s.dist - OPT_DIST_BASE[ds], deb);
    }
  }
  bw.write(llCodes[256], llLengths[256]);
}

// Optimal-parse deflate of one filtered stream: fixed 64 KiB blocks, both
// cost-model seeds per block (raw histogram + greedy parse), both refinement
// passes on the per-block winner. Returns the zlib-wrapped bytes.
function optDeflate(data: Uint8Array): Buffer {
  const nBlocks = Math.ceil(data.length / OPT_BLOCK);
  const bw = new OptBitWriter(data.length + 65536);
  for (let b = 0; b < nBlocks; b++) {
    const start = b * OPT_BLOCK;
    const end = Math.min(data.length, start + OPT_BLOCK);
    const measure = (seq: OptSym[]): { bytes: number; ll: Uint8Array; dd: Uint8Array } => {
      const f = optFreqsOf(seq);
      const ll = optLengths(f.llFreq, 15);
      const dd = optLengths(f.dFreq, 15);
      const tmp = new OptBitWriter((end - start) + 65536);
      optEmitBlock(tmp, seq, true, ll, dd);
      return { bytes: tmp.flush().length, ll, dd };
    };
    const fr = optFindFrontiers(data, start, end, OPT_CHAIN);
    const greedy = optGreedyParse(data, start, end, fr);
    const seeds: Array<[Uint8Array, Uint8Array]> = [];
    {
      const llFreq = new Uint32Array(288);
      const dFreq = new Uint32Array(32);
      for (let i = start; i < end; i++) llFreq[data[i]]++;
      for (const s of greedy) if (s.lit < 0) { llFreq[OPT_LEN_SYM[s.len]]++; dFreq[OPT_DIST_SYM[s.dist]]++; }
      llFreq[256] = 1;
      seeds.push([optLengths(llFreq, 15), optLengths(dFreq, 15)]);
    }
    {
      const f = optFreqsOf(greedy);
      seeds.push([optLengths(f.llFreq, 15), optLengths(f.dFreq, 15)]);
    }
    let bestSeq: OptSym[] | null = null;
    let bestBytes = Infinity;
    let winLl: Uint8Array | null = null;
    let winDd: Uint8Array | null = null;
    const consider = (seq: OptSym[]): void => {
      const m = measure(seq);
      if (m.bytes < bestBytes) { bestBytes = m.bytes; bestSeq = seq; winLl = m.ll; winDd = m.dd; }
    };
    let winner: OptSym[] | null = null;
    for (const [llL0, dL0] of seeds) {
      const res = optDpParse(data, start, end, fr, llL0, dL0);
      consider(res);
      if (winner === null || bestSeq === res) winner = res;
    }
    for (let it = 0; it < 2; it++) {
      const f = optFreqsOf(winner as OptSym[]);
      const llL = optLengths(f.llFreq, 15);
      const dL = optLengths(f.dFreq, 15);
      winner = optDpParse(data, start, end, fr, llL, dL);
      consider(winner);
    }
    optEmitBlock(bw, bestSeq as OptSym[], b === nBlocks - 1, winLl as Uint8Array, winDd as Uint8Array);
  }
  const rawDef = bw.flush();
  const head = Buffer.from([0x78, 0xda]);
  const tail = Buffer.alloc(4);
  tail.writeUInt32BE(adler32(data), 0);
  return Buffer.concat([head, rawDef, tail]);
}

// ---------- Per-image compression ----------
function compressImage(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const forms = formsOf(rgba, width, height);
  let best: { png: Uint8Array; bytes: number } | null = null;
  let bestCand: { form: Form; data: Uint8Array; size: number } | null = null;
  const consider = (form: Form, zlib: Buffer): void => {
    const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdrOf(width, height, form.colourType)]];
    if (form.plte !== null) chunks.push(['PLTE', form.plte]);
    if (form.trns !== null) chunks.push(['tRNS', form.trns]);
    chunks.push(['IDAT', zlib]);
    chunks.push(['IEND', new Uint8Array(0)]);
    const png = pngOf(chunks);
    if (best === null || png.length < best.bytes) best = { png, bytes: png.length };
  };
  for (const form of forms) {
    const extra = chunkBytes(form);
    const screened: Array<{ data: Uint8Array; size: number }> = [];
    for (const choice of form.filterChoices) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, { level: 6, memLevel: 8 });
      screened.push({ data, size: z.length + extra });
    }
    screened.sort((a, b) => a.size - b.size);
    for (const cand of screened.slice(0, 2)) {
      const z9 = deflateWhole(cand.data);
      consider(form, z9);
      if (bestCand === null || z9.length + extra < bestCand.size) {
        bestCand = { form, data: cand.data, size: z9.length + extra };
      }
    }
  }
  if (bestCand !== null) {
    for (const blockSize of [32768, 65536]) {
      const s = deflateSplit(bestCand.data, blockSize, constants.Z_DEFAULT_STRATEGY);
      consider(bestCand.form, s);
    }
    // Optimal-parse deflate on noisy streams (zlib-9 ratio screen): the DP
    // beats zlib where the stream is literal-heavy and loses (or ties)
    // where it is match-heavy, so run it only where the ratio says the
    // stream is noisy, and keep whichever deflate is smaller.
    const ratio = bestCand.size / bestCand.data.length;
    if (ratio > 0.022) {
      if (bestCand.form.bpp === 1 && bestCand.form.colourType !== 3) {
        // Grey (single-channel) streams also gain from per-row brute-force
        // filtering, which the global filter choice misses; the optimal
        // parse runs on that stream.
        const b9 = brute9(bestCand.form.samples, width, height, bestCand.form.bpp);
        consider(bestCand.form, deflateWhole(b9));
        consider(bestCand.form, optDeflate(b9));
      } else {
        consider(bestCand.form, optDeflate(bestCand.data));
      }
    }
  }
  if (best === null) throw new Error('no candidate');
  const check = decodePng(best.png);
  if (check.width !== width || check.height !== height || check.rgba.length !== rgba.length ||
      !check.rgba.every((v, i) => v === rgba[i])) {
    throw new Error('self-check failed');
  }
  return best.png;
}

// ---------- Main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const png = compressImage(image.rgba, image.width, image.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}
