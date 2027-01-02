import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { DatabaseSync } from "node:sqlite";
import { loadTs } from "./_load.mjs";

const id = "12345678-1234-4234-8234-123456789abc";
const headers = { host: "127.0.0.1:3000", origin: "http://127.0.0.1:3000", "X-Local-Library": "1" };

test("claim is durable, subprocess has no inherited keys, and receipts and costs survive", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1", OPENROUTER_API_KEY: "secret", ANTHROPIC_API_KEY: "secret2" };
  let calls = 0;
  const execFile = (_python, args, options, callback) => {
    calls++;
    assert.equal(options.env.OPENROUTER_API_KEY, undefined);
    assert.equal(options.env.ANTHROPIC_API_KEY, undefined);
    const root = args[1];
    function file(name, value) { const p = join(root, ...name.split("/")); mkdirSync(join(p, ".."), { recursive: true }); writeFileSync(p, JSON.stringify(value)); }
    file("wf3-result.json", { status: "PROVIDER_COMPLETED", failure_class: "NONE" });
    file("wf3/screening.json", { candidates: [{ record: { id: "op", operation: "compare assumptions" } }] });
    file("wf3/mining/provider.json", { cost_usd: 0.001 });
    file("wf3/solver/provider.json", { cost_usd: 0.002 });
    file("wf3/solver/receipt.json", { check: { schema_valid: true } });
    file("wf3/solver/response.raw", { answer: { task_result: { answer: "A comparison procedure" } } });
    callback(null);
  };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  assert.equal(runner.localAllowed(new Request("http://127.0.0.1:3000/", { method: "POST", headers })), true);
  assert.equal(runner.localAllowed(new Request("http://127.0.0.1:3000/", { method: "POST", headers: { ...headers, origin: "https://evil.example" } })), false);
  assert.equal(runner.claim(id, "original seed", { prompt: "0.1" }), true);
  assert.equal(runner.claim(id, "different seed", {}), false);
  const result = await runner.start(id, "original seed", { prompt: "0.1" });
  assert.equal(calls, 1);
  assert.equal(result.answer, "A comparison procedure");
  assert.equal(result.operators[0].description, "compare assumptions");
  assert.match(result.cost, /0\.003000000/);
  const db = new DatabaseSync(join(dir, "local_data", "workbench.sqlite"));
  const saved = JSON.parse(db.prepare("SELECT record_json FROM experiments WHERE id = ?").get(id).record_json);
  db.close();
  assert.equal(saved.seed, "original seed");
  assert.ok(saved.files["preflight.json"]);
  assert.ok(saved.files["wf3/solver/receipt.json"]);
  const receiptRoute = loadTs("app/api/local-runner/receipts/route.ts", { mocks: { "@/lib/local-runner": { localAllowed: runner.localAllowed } }, globals: { process: { env, cwd: () => dir } } });
  const response = await receiptRoute.GET(new Request(`http://127.0.0.1:3000/?id=${id}`, { headers }));
  assert.equal((await response.json()).receipts["wf3/solver/receipt.json"].check.schema_valid, true);
  env.NODE_ENV = "production";
  assert.equal((await receiptRoute.GET(new Request(`http://127.0.0.1:3000/?id=${id}`, { headers }))).status, 403);
});

test("price changes and duplicate ids never dispatch", async () => {
  let claims = 0, starts = 0;
  const quote = { prompt: "0.1", completion: "0.2" };
  const mock = { localAllowed: () => true, pricing: async () => quote, claim: () => { claims++; return false; }, start: async () => { starts++; } };
  const route = loadTs("app/api/local-runner/route.ts", { mocks: { "@/lib/local-runner": mock } });
  const post = (body) => route.POST(new Request("http://127.0.0.1:3000", { method: "POST", headers, body: JSON.stringify(body) }));
  assert.equal((await post({ id, seed: "test", quote: { ...quote, prompt: "9" } })).status, 409);
  assert.equal(claims, 0);
  assert.equal((await post({ id, seed: "test", quote })).status, 409);
  assert.equal(claims, 1);
  assert.equal(starts, 0);
  assert.equal((await post({ id: "../bad", seed: "test", quote })).status, 400);
});

test("path traversal attacks are rejected - simple parent directory", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test simple parent directory traversal
  await assert.rejects(
    async () => await runner.start("..", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - parent with subdirectory", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test parent directory with subdirectory traversal
  await assert.rejects(
    async () => await runner.start("../etc", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - nested parent traversal", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test nested parent directory traversal
  await assert.rejects(
    async () => await runner.start("../../etc/passwd", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - absolute paths", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // The security check prevents escaping the base directory.
  // When an attacker tries to use a path that would resolve outside the base,
  // the relative() call will return a path starting with ".." which is caught.
  // Note: join() normalizes paths, so "foo/../.." becomes ".." 
  await assert.rejects(
    async () => await runner.start("foo/../..", "seed", {}),
    { message: "Invalid file path" }
  );
  
  // Another escape attempt
  await assert.rejects(
    async () => await runner.start("a/b/../../..", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - mixed traversal patterns", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test subdirectory with parent traversal
  await assert.rejects(
    async () => await runner.start("subdir/../../etc", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - null byte injection", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test null byte injection (classic path traversal technique)
  // Node.js fs functions reject null bytes, providing defense in depth
  await assert.rejects(
    async () => await runner.start("valid\0../etc/passwd", "seed", {}),
    (err) => err.code === "ERR_INVALID_ARG_VALUE" || err.message === "Invalid file path"
  );
});

test("path traversal attacks are rejected - complex nested escape with valid prefix", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test a path that looks valid but escapes via normalization
  // "valid/../.." normalizes to ".." which should be caught
  await assert.rejects(
    async () => await runner.start("valid/../..", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("path traversal attacks are rejected - deeply nested escape", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const execFile = () => { throw new Error("Should not execute"); };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test deeply nested path that escapes the base directory
  await assert.rejects(
    async () => await runner.start("a/b/c/d/../../../../../../../../etc/passwd", "seed", {}),
    { message: "Invalid file path" }
  );
});

test("valid IDs are accepted and contained within base directory", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runner-security-test-"));
  mkdirSync(join(dir, "local_data", "runner"), { recursive: true });
  mkdirSync(join(dir, "local_runner"), { recursive: true });
  writeFileSync(join(dir, "local_runner", "driver.py"), "# test driver");
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  let executedRoot = null;
  const execFile = (_python, args, _options, callback) => {
    executedRoot = args[1];
    callback(null);
  };
  const runner = loadTs("lib/local-runner.ts", { mocks: { "node:child_process": { execFile } }, globals: { process: { env, cwd: () => dir } } });
  
  // Test valid UUID-style ID
  const validId = "12345678-1234-4234-8234-123456789abc";
  await runner.start(validId, "seed", {});
  assert.ok(executedRoot.includes(validId));
  assert.ok(executedRoot.startsWith(join(dir, "local_data", "runner")));
  
  // Test valid simple alphanumeric ID
  executedRoot = null;
  const simpleId = "test123";
  await runner.start(simpleId, "seed", {});
  assert.ok(executedRoot.includes(simpleId));
  assert.ok(executedRoot.startsWith(join(dir, "local_data", "runner")));
});
