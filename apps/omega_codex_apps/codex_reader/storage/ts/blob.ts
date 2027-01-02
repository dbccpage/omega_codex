// Private Vercel Blob CAS helper with >256 KB truncation and local filesystem fallback.

import { createHash } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";

export const MAX_INLINE_BLOB_BYTES = 262_144;
export const HEAD_EXCERPT_BYTES = 8_192;

export interface PrivateBlobMeta {
  content_sha256: string;
  byte_size: number;
  access: "private";
  storage_key: string;
  body_omitted: boolean;
  is_truncated: boolean;
  head_excerpt: string | null;
  head_excerpt_bytes: number;
  provider: "vercel_blob" | "local_cas_fallback";
}

export interface PrivateBlobResult {
  meta: PrivateBlobMeta;
  data: Buffer | null;
}

export interface BlobSdkLike {
  put: (
    pathname: string,
    body: Buffer,
    options: { access: "private"; contentType?: string; addRandomSuffix?: boolean }
  ) => Promise<{ pathname: string; url?: string }>;
  get: (
    pathname: string,
    options: { access: "private" }
  ) => Promise<{ statusCode: number; stream?: ReadableStream<Uint8Array> | null } | null>;
}

export interface BlobAdapterOptions {
  fallbackDir?: string;
  token?: string;
  sdk?: BlobSdkLike;
}

function longestValidUtf8PrefixEnd(raw: Buffer, maxBytes: number): number {
  const limit = Math.max(0, Math.min(raw.byteLength, maxBytes));
  let i = 0;
  while (i < limit) {
    const b0 = raw[i];
    if (b0 <= 0x7f) {
      i += 1;
      continue;
    }
    if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 >= limit) break;
      const b1 = raw[i + 1];
      if (b1 < 0x80 || b1 > 0xbf) break;
      i += 2;
      continue;
    }
    if (b0 >= 0xe0 && b0 <= 0xef) {
      if (i + 2 >= limit) break;
      const b1 = raw[i + 1];
      const b2 = raw[i + 2];
      if (b2 < 0x80 || b2 > 0xbf) break;
      if (b0 === 0xe0 && (b1 < 0xa0 || b1 > 0xbf)) break;
      if (b0 === 0xed && (b1 < 0x80 || b1 > 0x9f)) break;
      if (b0 !== 0xe0 && b0 !== 0xed && (b1 < 0x80 || b1 > 0xbf)) break;
      i += 3;
      continue;
    }
    if (b0 >= 0xf0 && b0 <= 0xf4) {
      if (i + 3 >= limit) break;
      const b1 = raw[i + 1];
      const b2 = raw[i + 2];
      const b3 = raw[i + 3];
      if (b2 < 0x80 || b2 > 0xbf || b3 < 0x80 || b3 > 0xbf) break;
      if (b0 === 0xf0 && (b1 < 0x90 || b1 > 0xbf)) break;
      if (b0 === 0xf4 && (b1 < 0x80 || b1 > 0x8f)) break;
      if (b0 !== 0xf0 && b0 !== 0xf4 && (b1 < 0x80 || b1 > 0xbf)) break;
      i += 4;
      continue;
    }
    break;
  }
  return i;
}

function decodeUtf8PrefixSafe(raw: Buffer, maxBytes: number): string {
  const limit = Math.max(0, Math.min(raw.byteLength, maxBytes));
  const decoder = new TextDecoder("utf-8", { fatal: true });
  let end = limit;
  for (let backoff = 0; backoff < 4 && end > 0; backoff += 1) {
    try {
      const decoded = decoder.decode(raw.subarray(0, end));
      if (Buffer.byteLength(decoded, "utf8") <= maxBytes) {
        return decoded;
      }
    } catch {
      // Back off across a split trailing multi-byte sequence.
    }
    end -= 1;
  }
  const validEnd = longestValidUtf8PrefixEnd(raw, limit);
  if (validEnd === 0) {
    return "";
  }
  const prefixDecoded = decoder.decode(raw.subarray(0, validEnd));
  if (Buffer.byteLength(prefixDecoded, "utf8") > maxBytes) {
    return "";
  }
  return prefixDecoded;
}

export function buildBlobTruncationMeta(
  raw: Buffer,
  provider: "vercel_blob" | "local_cas_fallback"
): PrivateBlobMeta {
  const sha = createHash("sha256").update(raw).digest("hex");
  const size = raw.byteLength;
  const storageKey = `cas/${sha}`;
  if (size <= MAX_INLINE_BLOB_BYTES) {
    return {
      content_sha256: sha,
      byte_size: size,
      access: "private",
      storage_key: storageKey,
      body_omitted: false,
      is_truncated: false,
      head_excerpt: null,
      head_excerpt_bytes: 0,
      provider,
    };
  }
  const excerpt = decodeUtf8PrefixSafe(raw, HEAD_EXCERPT_BYTES);
  const excerptBytes = Buffer.byteLength(excerpt, "utf8");
  if (excerptBytes > HEAD_EXCERPT_BYTES) {
    throw new Error(`Invariant violation: head_excerpt_bytes (${excerptBytes}) exceeds ${HEAD_EXCERPT_BYTES}`);
  }
  return {
    content_sha256: sha,
    byte_size: size,
    access: "private",
    storage_key: storageKey,
    body_omitted: true,
    is_truncated: true,
    head_excerpt: excerpt,
    head_excerpt_bytes: excerptBytes,
    provider,
  };
}

function safeCasPath(rootDir: string, storageKey: string): string {
  const clean = storageKey.replace(/^\/+/, "");
  if (clean.includes("..")) {
    throw new Error(`Invalid storage key: ${storageKey}`);
  }
  const rootResolved = resolve(rootDir);
  const full = resolve(join(rootResolved, clean));
  if (!full.startsWith(rootResolved)) {
    throw new Error(`Path escapes CAS root: ${storageKey}`);
  }
  return full;
}

export async function putPrivateBlob(
  raw: Buffer | Uint8Array | string,
  contentType = "application/octet-stream",
  options: BlobAdapterOptions = {}
): Promise<PrivateBlobMeta> {
  const buf = typeof raw === "string" ? Buffer.from(raw, "utf8") : Buffer.from(raw);
  const token = (options.token ?? process.env.BLOB_READ_WRITE_TOKEN ?? "").trim();

  if (token || options.sdk) {
    const sdk = options.sdk ?? ((await import("@vercel/blob")) as unknown as BlobSdkLike);
    const meta = buildBlobTruncationMeta(buf, "vercel_blob");
    await sdk.put(meta.storage_key, buf, {
      access: "private",
      contentType,
      addRandomSuffix: false,
    });
    return meta;
  }

  const rootDir = options.fallbackDir ?? join(process.cwd(), ".local_cas");
  const meta = buildBlobTruncationMeta(buf, "local_cas_fallback");
  const targetPath = safeCasPath(rootDir, meta.storage_key);
  await mkdir(dirname(targetPath), { recursive: true });
  await writeFile(targetPath, buf);
  return meta;
}

export async function getPrivateBlob(
  storageKey: string,
  options: BlobAdapterOptions = {}
): Promise<PrivateBlobResult | null> {
  const token = (options.token ?? process.env.BLOB_READ_WRITE_TOKEN ?? "").trim();

  if (token || options.sdk) {
    const sdk = options.sdk ?? ((await import("@vercel/blob")) as unknown as BlobSdkLike);
    const res = await sdk.get(storageKey, { access: "private" });
    if (!res || res.statusCode === 404 || !res.stream) {
      return null;
    }
    const chunks: Uint8Array[] = [];
    const reader = res.stream.getReader();
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      if (value) chunks.push(value);
    }
    const buf = Buffer.concat(chunks);
    const meta = buildBlobTruncationMeta(buf, "vercel_blob");
    return { meta, data: meta.body_omitted ? null : buf };
  }

  const rootDir = options.fallbackDir ?? join(process.cwd(), ".local_cas");
  const targetPath = safeCasPath(rootDir, storageKey);
  try {
    const buf = await readFile(targetPath);
    const meta = buildBlobTruncationMeta(buf, "local_cas_fallback");
    return { meta, data: meta.body_omitted ? null : buf };
  } catch {
    return null;
  }
}
