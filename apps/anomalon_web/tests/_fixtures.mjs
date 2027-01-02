// Pin checks for engine files copied into the web app (UX-07, EXP-01).
// A copy must match its manifest digest, and a copied source must still be
// byte-identical to the engine's file, so a fixture edited by hand fails.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { root } from "./_load.mjs";

export const repo = path.resolve(root, "../..");
export const sha256 = (bytes) => createHash("sha256").update(bytes).digest("hex");

// Returns the names of files whose bytes do not match their pin.
export function digestMismatches(dir, manifest, read = (p) => readFileSync(p)) {
  return manifest.files.filter((f) => sha256(read(path.join(dir, f.path))) !== f.sha256).map((f) => f.path);
}

export function checkPinned(dirRel) {
  const dir = path.join(root, dirRel);
  const manifest = JSON.parse(readFileSync(path.join(dir, "manifest.json"), "utf8"));
  assert.equal(manifest.authority_effect, "None");
  assert.deepEqual(digestMismatches(dir, manifest), [], `${dirRel}: a copy differs from its pinned digest; re-run node scripts/sync-engine-fixtures.mjs, never edit by hand`);
  for (const f of manifest.files) {
    if (f.source === "recorder") continue;
    const source = path.join(repo, f.source);
    // Vercel builds only the app folder; the source check runs in the monorepo.
    if (!existsSync(source)) continue;
    assert.equal(sha256(readFileSync(source)), f.sha256, `${dirRel}/${f.path} is stale against ${f.source}`);
  }
  return { dir, manifest };
}
