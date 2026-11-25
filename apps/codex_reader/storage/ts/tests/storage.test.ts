import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { HEAD_EXCERPT_BYTES, MAX_INLINE_BLOB_BYTES, buildBlobTruncationMeta, getPrivateBlob, putPrivateBlob } from "../blob.ts";
import { getDb, resetDbCacheForTests } from "../db.ts";
import { getFeatureFlag } from "../globalConfig.ts";
import { cacheGet, cacheSet, checkRateLimit } from "../redis.ts";

test("db.ts uses lazy getDb() without DATABASE_URL at import time and avoids Proxy / deprecated packages", async () => {
  resetDbCacheForTests();
  await assert.rejects(
    () => getDb({ env: {} }),
    /DATABASE_URL is required/
  );

  const dbSource = readFileSync(new URL("../db.ts", import.meta.url), "utf8");
  const redisSource = readFileSync(new URL("../redis.ts", import.meta.url), "utf8");
  assert.equal(/\bnew\s+Proxy\b/.test(dbSource), false);
  assert.equal(/vercel\/postgres/.test(dbSource), false);
  assert.equal(/vercel\/kv/.test(redisSource), false);

  let calledUrl = "";
  const client = await getDb({
    env: { DATABASE_URL: "postgres://user:pass@ep-test.neon.tech/neondb" },
    loadNeon: async () => ({
      neon: (url: string) => {
        calledUrl = url;
        return {
          query: async (sqlText: string) => [{ sqlText }],
        };
      },
    }),
  });
  const res = await client.query("SELECT 1");
  assert.equal(calledUrl, "postgres://user:pass@ep-test.neon.tech/neondb");
  assert.equal(res.rows.length, 1);
  resetDbCacheForTests();
});

test("blob.ts enforces private access and >256 KB truncation with <=8 KB head excerpt", async () => {
  const base = fileURLToPath(new URL(".", import.meta.url));
  const dir = mkdtempSync(join(base, ".tmp_cas_"));
  try {
    let seenAccess = "";
    const mockSdk = {
      async put(pathname: string, _body: Buffer, opts: { access: "private" }) {
        seenAccess = opts.access;
        return { pathname };
      },
      async get() {
        return null;
      },
    };

    const smallMeta = await putPrivateBlob("hello private blob", "text/plain", { sdk: mockSdk });
    assert.equal(seenAccess, "private");
    assert.equal(smallMeta.access, "private");
    assert.equal(smallMeta.is_truncated, false);
    assert.equal(smallMeta.body_omitted, false);

    // Local fallback offline with >256 KB buffer
    const bigBuf = Buffer.alloc(MAX_INLINE_BLOB_BYTES + 1024, "X");
    const bigMeta = await putPrivateBlob(bigBuf, "text/plain", { fallbackDir: dir, token: "" });
    assert.equal(bigMeta.access, "private");
    assert.equal(bigMeta.is_truncated, true);
    assert.equal(bigMeta.body_omitted, true);
    assert.ok(bigMeta.head_excerpt !== null && bigMeta.head_excerpt_bytes <= 8_192);

    const fetched = await getPrivateBlob(bigMeta.storage_key, { fallbackDir: dir, token: "" });
    assert.ok(fetched !== null);
    assert.equal(fetched.data, null);
    assert.equal(fetched.meta.is_truncated, true);

    // Multi-byte UTF-8 sequence ('🚀', F0 9F 9A 80) straddling byte boundary 8190..8193
    const multiByteBuf = Buffer.concat([
      Buffer.alloc(8190, "x"),
      Buffer.from("🚀", "utf8"),
      Buffer.alloc(MAX_INLINE_BLOB_BYTES + 1 - 8194, "y"),
    ]);
    const mbMeta = await putPrivateBlob(multiByteBuf, "text/plain", { fallbackDir: dir, token: "" });
    assert.equal(mbMeta.is_truncated, true);
    assert.ok(mbMeta.head_excerpt !== null);
    assert.equal(mbMeta.head_excerpt.includes("\uFFFD"), false);
    assert.equal(mbMeta.head_excerpt_bytes, 8190);
    assert.ok(mbMeta.head_excerpt_bytes <= 8_192);

    // Pure non-UTF-8 binary payload [0xFF]*270000 -> head_excerpt_bytes === 0 <= 8192, zero U+FFFD
    const allInvalid = Buffer.alloc(270_000, 0xff);
    const invalidMeta = buildBlobTruncationMeta(allInvalid, "local_cas_fallback");
    assert.equal(invalidMeta.is_truncated, true);
    assert.equal(invalidMeta.body_omitted, true);
    assert.equal(invalidMeta.head_excerpt, "");
    assert.equal(invalidMeta.head_excerpt_bytes, 0);
    assert.ok(invalidMeta.head_excerpt_bytes <= HEAD_EXCERPT_BYTES);
    assert.equal(invalidMeta.head_excerpt.includes("\uFFFD"), false);

    // Valid UTF-8 prefix followed by non-UTF-8 bytes: 100*'a' + [0xFF]*270000 -> 100 bytes, zero U+FFFD
    const prefixInvalid = Buffer.concat([Buffer.alloc(100, "a"), Buffer.alloc(270_000, 0xff)]);
    const prefixMeta = buildBlobTruncationMeta(prefixInvalid, "local_cas_fallback");
    assert.equal(prefixMeta.is_truncated, true);
    assert.equal(prefixMeta.body_omitted, true);
    assert.equal(prefixMeta.head_excerpt, "a".repeat(100));
    assert.equal(prefixMeta.head_excerpt_bytes, 100);
    assert.ok(prefixMeta.head_excerpt_bytes <= HEAD_EXCERPT_BYTES);
    assert.equal(prefixMeta.head_excerpt.includes("\uFFFD"), false);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("redis.ts and globalConfig.ts provide clean offline fallbacks", async () => {
  await cacheSet("test:k", "v123", 30);
  const val = await cacheGet("test:k");
  assert.equal(val, "v123");

  const r1 = await checkRateLimit("actor:1", 2, 60);
  const r2 = await checkRateLimit("actor:1", 2, 60);
  const r3 = await checkRateLimit("actor:1", 2, 60);
  assert.equal(r1.allowed, true);
  assert.equal(r2.allowed, true);
  assert.equal(r3.allowed, false);
  assert.equal(r3.backend, "in_memory_fallback");

  const flagDefault = await getFeatureFlag<boolean>("dag_v2_enabled", false, { env: {} });
  assert.equal(flagDefault, true);
  const flagEnv = await getFeatureFlag<string>("custom_mode", "off", {
    env: { GLOBAL_CONFIG: JSON.stringify({ custom_mode: "strict" }) },
  });
  assert.equal(flagEnv, "strict");
});
