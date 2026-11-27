// png-squeeze: lossless PNG re-encoder for 1280x720 RGBA screenshots.
//
// Reads each /input/<id>/image.png, decodes it to RGBA, then searches a small
// space of exact representations (palette / grey / grey+alpha / RGB / RGBA,
// with a tRNS transparency key where one applies) and per-row PNG filters
// (fixed, minimum-sum, fewest-pairs and brute-force-by-zlib), compressing
// every candidate with zlib level 9 and keeping the smallest file. Fully
// deterministic: the same input always yields the same bytes.
//
// Usage: node main.ts  (reads MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR, else
// /input and /output, as the harness provides them).

import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const W = 1280;
const H = 720;
const BPP = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

// ---------------------------------------------------------------------------
// CRC-32 (PNG's ISO 3309) and chunk assembly.
// ---------------------------------------------------------------------------

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------------------
// PNG decoding to RGBA (bit depth 8, colour types 0/2/3/4/6, filters 0-4).
// ---------------------------------------------------------------------------

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  if (bytes.length < 8 || bytes[0] !== 137 || bytes[1] !== 80) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
      if (header.depth !== 8 || header.interlace !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error(`chunk ${type} not accepted`);
  }
  if (!header || idat.length === 0) throw new Error('missing IHDR/IDAT');
  const { width, height, colourType } = header;
  const bpp = BPP[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('bad IDAT length');

  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error(`filter ${ft}`);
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
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis: opaque? grey? colours (when at most 256)?
// ---------------------------------------------------------------------------

function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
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
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}

// The one fully-transparent value the image may key by tRNS instead of an
// alpha channel: every non-opaque pixel is exactly that value at alpha 0,
// and no opaque pixel shares the value. Null when there is none.
function transparentKey(rgba, grey) {
  const valueOf = (d) => grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = valueOf(d);
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    if (valueOf(d) === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

const lumOf = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];

function paletteForm(rgba, colours, order) {
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lumOf(x) - lumOf(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// ---------------------------------------------------------------------------
// PNG row filters.
// ---------------------------------------------------------------------------

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// Filter every row of `samples` (height rows of width*bpp) by `choice`:
// a fixed type 0-4, or 'minsum' / 'pairs' / 'brute' per-row selection.
// 'brute' compresses each trial row with zlib at level 4, seeded with the
// 32 KiB written before it as dictionary, and keeps the smallest.
const BRUTE_CONTEXT = 32768;

function filtered(samples, width, height, bpp, choice, raw) {
  const stride = width * bpp;
  if (!raw) raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t]);
      else if (choice === 'pairs') cost = pairsOf(trial[t], seen, ++stamp);
      else {
        const rowBuf = new Uint8Array(stride + 1);
        rowBuf[0] = t;
        rowBuf.set(trial[t], 1);
        cost = deflateSync(rowBuf, before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------------------------------------------------------------------------
// A small optimal-parsing deflate (zopfli-style, written for this entry):
// hash-chain LZ77 with a shortest-path dynamic program over literal/match
// choices, iterated Huffman cost refinement, dynamic-Huffman blocks. It
// beats Node's zlib level 9 by a few percent on these screenshots, at the
// cost of seconds per image; zlib's stream is always kept as a fallback and
// the smaller of the two is written, so this can only help. Deterministic:
// fixed iteration count, no clock, no randomness.
// ---------------------------------------------------------------------------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymbol(len) {
  let s = 0;
  while (s < 28 && len >= LEN_BASE[s + 1]) s++;
  return s;
}
function distSymbol(dist) {
  let s = 0;
  while (s < 29 && dist >= DIST_BASE[s + 1]) s++;
  return s;
}

// Huffman code lengths from symbol frequencies, capped at maxLen (the
// overflow redistribution zlib's gen_bitlen uses).
function huffLengths(freq, maxLen) {
  const n = freq.length;
  const heap = [];
  const push = (node) => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p].f <= heap[i].f) break;
      const t = heap[p]; heap[p] = heap[i]; heap[i] = t;
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && heap[l].f < heap[m].f) m = l;
        if (r < heap.length && heap[r].f < heap[m].f) m = r;
        if (m === i) break;
        const t = heap[m]; heap[m] = heap[i]; heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (let s = 0; s < n; s++) if (freq[s] > 0) push({ f: freq[s], sym: s, left: null, right: null });
  if (heap.length === 0) return new Uint8Array(n);
  if (heap.length === 1) {
    const out = new Uint8Array(n);
    out[heap[0].sym] = 1;
    return out;
  }
  while (heap.length > 1) {
    const a = pop(), b = pop();
    push({ f: a.f + b.f, sym: -1, left: a, right: b });
  }
  const lengths = new Uint8Array(n);
  const walk = (node, depth) => {
    if (node.sym >= 0) { lengths[node.sym] = depth; return; }
    walk(node.left, depth + 1);
    walk(node.right, depth + 1);
  };
  walk(heap[0], 0);
  const blCount = new Int32Array(maxLen + 1);
  for (let s = 0; s < n; s++) if (lengths[s] > 0) blCount[Math.min(lengths[s], maxLen)]++;
  let overflow = 0;
  for (let s = 0; s < n; s++) if (lengths[s] > maxLen) { overflow++; lengths[s] = maxLen; }
  while (overflow > 0) {
    let bits = maxLen - 1;
    while (blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  const order = [...Array(n).keys()].filter((s) => freq[s] > 0).sort((a, b) => freq[a] - freq[b] || a - b);
  let idx = 0;
  for (let len = maxLen; len >= 1; len--) {
    for (let k = 0; k < blCount[len]; k++) lengths[order[idx++]] = len;
  }
  return lengths;
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Int32Array(16);
  for (let s = 0; s < n; s++) if (lengths[s] > 0) blCount[lengths[s]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    next[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let s = 0; s < n; s++) {
    const len = lengths[s];
    if (len > 0) codes[s] = next[len]++;
  }
  return codes;
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

class BitWriter {
  constructor(cap) {
    this.buf = new Uint8Array(cap);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitLen = 0;
  }
  write(code, len) {
    this.bitBuf |= code << this.bitLen;
    this.bitLen += len;
    while (this.bitLen >= 8) {
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitLen -= 8;
    }
  }
  align() {
    if (this.bitLen > 0) {
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0;
      this.bitLen = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

const DP_HASH_BITS = 15;
const DP_HASH_SIZE = 1 << DP_HASH_BITS;
const DP_MAX_CHAIN = 1024;
const DP_STALE = 64;
const DP_WINDOW = 32768;
const DP_BLOCK = 1 << 18;

function dpHash3(d, i) {
  return (((d[i] << 16) ^ (d[i + 1] << 8) ^ d[i + 2]) * 2654435761) >>> (32 - DP_HASH_BITS);
}

// Shortest-path parse of `d` under the given bit costs. At each position the
// options are a literal and matches of lengths {3..min(L,16)} and {L-2..L}
// at the longest match's distance, where L is the longest match found by a
// hash-chain walk (cut short after 64 candidates without improvement).
function optimalParse(d, litCost, distCost, maxChain) {
  const n = d.length;
  const head = new Int32Array(DP_HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const costs = new Float64Array(n + 1).fill(Infinity);
  const back = new Int32Array(n + 1);
  const blen = new Int16Array(n + 1);
  const bdist = new Int32Array(n + 1);
  costs[0] = 0;
  const lenBit = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const ls = lenSymbol(len);
    lenBit[len] = litCost[257 + ls] + LEN_EXT[ls];
  }
  const distBit = new Float64Array(DP_WINDOW + 1);
  for (let dist = 1; dist <= DP_WINDOW; dist++) {
    const ds = distSymbol(dist);
    distBit[dist] = distCost[ds] + DIST_EXT[ds];
  }
  const lens = new Int16Array(20);
  for (let i = 0; i < n; i++) {
    const ci = costs[i];
    if (ci === Infinity) continue;
    // Literal transition.
    const lc = ci + litCost[d[i]];
    if (lc < costs[i + 1]) { costs[i + 1] = lc; back[i + 1] = i; blen[i + 1] = 0; }
    // Longest match at i (chains hold only positions < i).
    if (i + 3 <= n) {
      const h = dpHash3(d, i);
      let bestLen = 2;
      let bestDist = 0;
      let cand = head[h];
      const maxLen = Math.min(258, n - i);
      let steps = 0;
      let stale = 0;
      while (cand !== -1 && steps < maxChain) {
        const dist = i - cand;
        if (dist > DP_WINDOW) break;
        steps++;
        let improved = false;
        if (d[cand + bestLen] === d[i + bestLen]) {
          let len = 0;
          while (len < maxLen && d[cand + len] === d[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            bestDist = dist;
            improved = true;
            if (len >= maxLen) break;
          }
        }
        if (improved) stale = 0;
        else if (++stale > DP_STALE) break;
        cand = prev[cand];
      }
      if (bestLen >= 3) {
        const db = distBit[bestDist];
        let nl = 0;
        const lim = Math.min(bestLen, 16);
        for (let len = 3; len <= lim; len++) lens[nl++] = len;
        for (let len = Math.max(17, bestLen - 2); len <= bestLen; len++) lens[nl++] = len;
        for (let t = 0; t < nl; t++) {
          const len = lens[t];
          const nc = ci + lenBit[len] + db;
          if (nc < costs[i + len]) {
            costs[i + len] = nc;
            back[i + len] = i;
            blen[i + len] = len;
            bdist[i + len] = bestDist;
          }
        }
      }
    }
    // Insert position i into the chains for later positions.
    if (i + 2 < n) {
      const h = dpHash3(d, i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  const kind = [], a = [], b = [];
  let p = n;
  while (p > 0) {
    const from = back[p];
    if (blen[p] === 0) { kind.push(0); a.push(d[from]); b.push(0); }
    else { kind.push(1); a.push(blen[p]); b.push(bdist[p]); }
    p = from;
  }
  kind.reverse();
  a.reverse();
  b.reverse();
  return { kind, a, b };
}

function seqFrequencies(seq) {
  const litFreq = new Float64Array(286);
  const distFreq = new Float64Array(30);
  for (let k = 0; k < seq.kind.length; k++) {
    if (seq.kind[k] === 0) litFreq[seq.a[k]]++;
    else {
      litFreq[257 + lenSymbol(seq.a[k])]++;
      distFreq[distSymbol(seq.b[k])]++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

// Emit `seq` as a zlib stream (0x78 0x9c header, dynamic-Huffman blocks of
// at most DP_BLOCK input bytes, Adler-32 trailer).
function emitDeflate(data, seq) {
  const n = data.length;
  const out = new BitWriter(2 * n + 4096);
  out.buf[out.pos++] = 0x78;
  out.buf[out.pos++] = 0x9c;
  let adA = 1, adB = 0;
  for (let i = 0; i < n;) {
    const end = Math.min(n, i + 5552);
    for (; i < end; i++) { adA += data[i]; adB += adA; }
    adA %= 65521; adB %= 65521;
  }
  const adler = ((adB << 16) | adA) >>> 0;
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let k = 0;
  while (k < seq.kind.length) {
    const blockStart = k;
    let blockInput = 0;
    while (k < seq.kind.length && blockInput < DP_BLOCK) {
      blockInput += seq.kind[k] === 0 ? 1 : seq.a[k];
      k++;
    }
    const last = k >= seq.kind.length;
    const { litFreq, distFreq } = seqFrequencies({ kind: seq.kind.slice(blockStart, k), a: seq.a.slice(blockStart, k), b: seq.b.slice(blockStart, k) });
    const litLen = huffLengths(litFreq, 15);
    const distLen = huffLengths(distFreq, 15);
    if (distLen.every((x) => x === 0)) distLen[0] = 1;
    let hlit = 286;
    while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
    let hdist = 30;
    while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
    const combined = new Uint8Array(hlit + hdist);
    combined.set(litLen.subarray(0, hlit), 0);
    combined.set(distLen.subarray(0, hdist), hlit);
    const items = [];
    for (let s = 0; s < combined.length;) {
      const v = combined[s];
      if (v === 0) {
        let run = 0;
        while (s + run < combined.length && combined[s + run] === 0 && run < 138) run++;
        if (run < 3) { for (let t = 0; t < run; t++) items.push([0, 0]); }
        else if (run <= 10) items.push([17, run - 3]);
        else items.push([18, run - 11]);
        s += run;
      } else {
        let run = 1;
        while (s + run < combined.length && combined[s + run] === v && run < 6) run++;
        items.push([v, 0]);
        if (run >= 4) items.push([16, run - 4]);
        else for (let t = 1; t < run; t++) items.push([v, 0]);
        s += run;
      }
    }
    const clFreq = new Float64Array(19);
    for (const [sym] of items) clFreq[sym]++;
    const clLen = huffLengths(clFreq, 7);
    const clCode = canonicalCodes(clLen);
    const litCode = canonicalCodes(litLen);
    const distCode = canonicalCodes(distLen);
    let hclen = 19;
    while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
    out.write(last ? 1 : 0, 1);
    out.write(2, 2);
    out.write(hlit - 257, 5);
    out.write(hdist - 1, 5);
    out.write(hclen - 4, 4);
    for (let t = 0; t < hclen; t++) out.write(clLen[CL_ORDER[t]], 3);
    for (const [sym, extra] of items) {
      out.write(reverseBits(clCode[sym], clLen[sym]), clLen[sym]);
      if (sym === 16) out.write(extra, 2);
      else if (sym === 17) out.write(extra, 3);
      else if (sym === 18) out.write(extra, 7);
    }
    for (let j = blockStart; j < k; j++) {
      if (seq.kind[j] === 0) {
        const s = seq.a[j];
        out.write(reverseBits(litCode[s], litLen[s]), litLen[s]);
      } else {
        const ls = lenSymbol(seq.a[j]);
        const ds = distSymbol(seq.b[j]);
        const sym = 257 + ls;
        out.write(reverseBits(litCode[sym], litLen[sym]), litLen[sym]);
        if (LEN_EXT[ls]) out.write(seq.a[j] - LEN_BASE[ls], LEN_EXT[ls]);
        out.write(reverseBits(distCode[ds], distLen[ds]), distLen[ds]);
        if (DIST_EXT[ds]) out.write(seq.b[j] - DIST_BASE[ds], DIST_EXT[ds]);
      }
    }
    out.write(reverseBits(litCode[256], litLen[256]), litLen[256]);
  }
  out.align();
  out.buf[out.pos++] = (adler >>> 24) & 0xff;
  out.buf[out.pos++] = (adler >>> 16) & 0xff;
  out.buf[out.pos++] = (adler >>> 8) & 0xff;
  out.buf[out.pos++] = adler & 0xff;
  return out.bytes();
}

// Two optimal-parse passes: the first under fixed-Huffman costs, the second
// under the costs of the first pass's frequencies. Returns the zlib stream.
function deflateOptimal(data) {
  let litCost = new Float64Array(286);
  for (let s = 0; s < 286; s++) litCost[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
  let distCost = new Float64Array(30).fill(5);
  let bestSeq = null;
  let bestCost = Infinity;
  // Pass 1 (fixed-Huffman costs) only needs a decent cost model, so it runs
  // with a short chain; pass 2 (refined costs) does the real optimisation.
  for (let it = 0; it < 2; it++) {
    const seq = optimalParse(data, litCost, distCost, it === 0 ? 256 : DP_MAX_CHAIN);
    let cost = litCost[256];
    for (let k = 0; k < seq.kind.length; k++) {
      if (seq.kind[k] === 0) cost += litCost[seq.a[k]];
      else {
        const ls = lenSymbol(seq.a[k]);
        const ds = distSymbol(seq.b[k]);
        cost += litCost[257 + ls] + LEN_EXT[ls] + distCost[ds] + DIST_EXT[ds];
      }
    }
    if (cost < bestCost) { bestCost = cost; bestSeq = seq; }
    const { litFreq, distFreq } = seqFrequencies(seq);
    const litLen = huffLengths(litFreq, 15);
    const distLen = huffLengths(distFreq, 15);
    litCost = Float64Array.from(litLen, (x) => (x === 0 ? 12 : x));
    distCost = Float64Array.from(distLen, (x) => (x === 0 ? 12 : x));
  }
  return emitDeflate(data, bestSeq);
}

// ---------------------------------------------------------------------------
// Candidate forms and the screen: try each at zlib level 6 (cheap), then
// re-compress the best two with several level-9 settings and keep the
// smallest file. Level 6 ranks the candidates; level 9 (and the filtered
// strategy / smaller window) only ever shrinks the winner's stream.
// ---------------------------------------------------------------------------

const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });
const FINAL_VARIANTS = Object.freeze([
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
  { level: 9, memLevel: 8, strategy: constants.Z_FILTERED },
]);

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  forms.push({
    colourType: ct,
    bpp: BPP[ct],
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function screen(rgba, width, height) {
  let best = null;
  let second = null;
  let spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice,
        spare !== null && spare.length === size ? spare : undefined);
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      const cand = { form, choice, data, bytes };
      if (best === null || bytes < best.bytes) {
        if (best !== null) {
          if (second === null || best.bytes < second.bytes) second = best;
          else spare = best.data;
        }
        best = cand;
      } else if (second === null || bytes < second.bytes) {
        if (second !== null) spare = second.data;
        second = cand;
      } else spare = data;
    }
  }
  // Re-compress the best two candidates with the level-9 variants.
  let winner = null;
  let winCand = null;
  for (const cand of [best, second]) {
    if (cand === null) continue;
    for (const opts of FINAL_VARIANTS) {
      const zlib = deflateSync(cand.data, opts);
      const bytes = zlib.length + chunkBytes(cand.form);
      if (winner === null || bytes < winner.bytes) {
        winner = { form: cand.form, zlib, bytes };
        winCand = cand;
      }
    }
  }
  // The optimal-parse deflate usually beats zlib; keep whichever is smaller.
  // Palette data's tiny alphabet is already handled well by zlib, so the
  // deflate is skipped there (it never won on the practice set's flat images).
  if (winCand !== null && winCand.form.colourType !== 3) {
    const dp = deflateOptimal(winCand.data);
    const dpBytes = dp.length + chunkBytes(winCand.form);
    if (dpBytes < winner.bytes) winner = { form: winCand.form, zlib: dp, bytes: dpBytes };
  }
  return winner;
}

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------------------
// Entry point: every instance in /input, one PNG each in /output.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (width !== W || height !== H) throw new Error(`${id}: ${width}x${height}, expected ${W}x${H}`);
  const { form, zlib } = screen(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOfForm(width, height, form, zlib));
}
