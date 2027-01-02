// The Vercel skip rule builds on any web or external build-dependency change,
// and on doubt. AuthorityEffect: None.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import test from "node:test";
import { changedSince, decide, WEB_ROOT } from "../scripts/vercel-ignore-build.mjs";

const manifest = JSON.parse(readFileSync(new URL("../web_dependencies.json", import.meta.url), "utf8"));

test("a web app change builds", () => {
  assert.equal(decide([`${WEB_ROOT}/app/page.tsx`], manifest).build, true);
});

test("every external build dependency builds", () => {
  assert.ok(manifest.build.length > 0);
  for (const dep of manifest.build) assert.equal(decide([dep], manifest).build, true, dep);
});

test("the imported provider code is a build dependency", () => {
  assert.ok(manifest.build.some((d) => d.endsWith("/openrouter_pricing.ts")));
});

test("an unrelated change skips", () => {
  assert.equal(decide(["docs/unrelated/not_a_web_input.rs", "README.md"], manifest).build, false);
});

test("an unreadable manifest builds", () => {
  assert.equal(decide(["README.md"], null).build, true);
  assert.equal(decide(["README.md"], { build: "x" }).build, true);
});

test("without a previous deployment SHA the build is not skipped", () => {
  assert.equal(changedSince(undefined, "."), null);
  assert.equal(changedSince("", "."), null);
  assert.equal(changedSince("not-a-sha", "."), null);
});

test("the diff runs from the last deployment, not HEAD^", () => {
  // Commit 1 changed a build dependency and its deployment did not complete;
  // commit 2 changes only docs. The comparison base is the last successful
  // deployment, so commit 1's change is still in the diff and the build runs.
  const calls = [];
  const fake = (args) => {
    calls.push(args.join(" "));
    if (args[0] === "rev-parse") return "/repo\n";
    if (args[0] === "diff") return `${manifest.build[0]}\0README.md\0`;
    return "";
  };
  const changed = changedSince("abc1234", "/repo/app", fake);
  assert.ok(calls.includes("diff --no-renames --name-only -z abc1234 HEAD"));
  assert.ok(!calls.some((c) => c.includes("HEAD^")));
  assert.equal(decide(changed, manifest).build, true);
});

test("renaming a tracked dependency away still builds (real git)", () => {
  // Default rename detection reports only the destination, which no manifest
  // names; the rule must see the removed source path too.
  const repo = mkdtempSync(path.join(tmpdir(), "vercel-ignore-"));
  const git = (...args) => execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@t", ...args],
    { cwd: repo, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] });
  try {
    mkdirSync(path.join(repo, "omega_shared"));
    mkdirSync(path.join(repo, "app"));
    writeFileSync(path.join(repo, "omega_shared", "a.ts"), Array.from({ length: 40 }, (_, i) => `export const v${i} = ${i};`).join("\n"));
    writeFileSync(path.join(repo, "omega_shared", "name with space.ts"), "export {};\n");
    git("init", "-q");
    git("add", ".");
    git("commit", "-qm", "base");
    const previous = git("rev-parse", "HEAD").trim();
    git("mv", "omega_shared/a.ts", "omega_shared/b.ts");
    git("commit", "-qm", "rename");
    const changed = changedSince(previous, path.join(repo, "app"));
    assert.deepEqual([...changed].sort(), ["omega_shared/a.ts", "omega_shared/b.ts"]);
    assert.equal(decide(changed, { build: ["omega_shared/a.ts"], tests: [] }).build, true);
  } finally {
    rmSync(repo, { recursive: true, force: true });
  }
});
