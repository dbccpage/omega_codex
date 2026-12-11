import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { DatabaseSync } from "node:sqlite";
import { loadTs } from "./_load.mjs";

const headers = { host: "127.0.0.1:3000", origin: "http://127.0.0.1:3000", "X-Local-Library": "1" };
function setup() {
  const dir = mkdtempSync(join(tmpdir(), "family-export-"));
  mkdirSync(join(dir, "local_data"));
  const db = new DatabaseSync(join(dir, "local_data", "workbench.sqlite"));
  db.exec("CREATE TABLE experiments (id TEXT PRIMARY KEY, record_json TEXT NOT NULL)");
  const record = { id: "run1", seed: "Compare papers", status: "PROVIDER_COMPLETED", answer: "Compare claims", operators: [{ name: "compare", description: "Compare claims" }], cost: "$0.001", files: { "wf3/mining/receipt.json": Buffer.from('{"binding":"seed"}').toString("base64"), "wf1/receipt.json": Buffer.from('{"checked":true}').toString("base64") } };
  for (const e of [record, { ...record, id: "run2" }, { ...record, id: "run3", seed: "Different task" }]) db.prepare("INSERT INTO experiments VALUES (?, ?)").run(e.id, JSON.stringify(e));
  db.close();
  const env = { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1" };
  const process = { env, cwd: () => dir };
  return { dir, env, process, record };
}
function post(url, body, h = headers) { return new Request(url, { method: "POST", headers: h, body: JSON.stringify(body) }); }

test("ZIP preserves the Workbench package, runner artifacts, and verifiable export manifest", async () => {
  const { process, record } = setup();
  const route = loadTs("app/api/local-runner/export/route.ts", { globals: { process } });
  const zip = loadTs("lib/workbench/zip.ts");
  const original = Buffer.from("original workbench zip bytes");
  const response = await route.POST(post("http://127.0.0.1:3000/api/local-runner/export", { id: "run1", seed: record.seed, workbench_base64: original.toString("base64") }));
  assert.equal(response.status, 200);
  const parsed = zip.readStoredZip(Buffer.from((await response.json()).zip_base64, "base64"));
  assert.equal(parsed.problems.length, 0);
  assert.ok(parsed.entries.every((e) => e.crcOk));
  const entries = new Map(parsed.entries.map((e) => [e.name, Buffer.from(e.bytes)]));
  assert.deepEqual(entries.get("workbench-package.zip"), original);
  const summary = JSON.parse(entries.get("runner-summary.json"));
  assert.equal(summary.seed, record.seed); assert.equal(summary.answer, record.answer); assert.equal(summary.cost, record.cost); assert.equal(summary.operators[0].name, "compare");
  assert.equal(entries.get("runner-wf3--mining--receipt.json").toString(), '{"binding":"seed"}');
  for (const f of JSON.parse(entries.get("export-manifest.json")).files) assert.equal(createHash("sha256").update(entries.get(f.name)).digest("hex"), f.sha256);
  assert.equal((await route.POST(post("http://127.0.0.1:3000", { id: "run1", seed: "wrong", workbench_base64: original.toString("base64") }))).status, 409);
  assert.equal((await route.POST(post("http://127.0.0.1:3000", { id: "run1" }, { ...headers, origin: "https://evil.example" }))).status, 403);
  const maker = loadTs("lib/local-zip.ts");
  assert.throws(() => maker.exportExperiment({ ...record, files: { "../evil": "QQ==" } }));
  assert.throws(() => maker.exportExperiment({ ...record, files: { "a/b": "QQ==", "a--b": "QQ==" } }));
});

test("exact seeds group together and named families survive reopening without merging other seeds", async () => {
  const { process, env } = setup();
  const route = loadTs("app/api/local-families/route.ts", { globals: { process } });
  const get = () => route.GET(new Request("http://127.0.0.1:3000/api/local-families", { headers }));
  let families = (await (await get()).json()).families;
  assert.equal(families.length, 2);
  assert.equal(families.find((f) => f.name.includes("Compare papers")).experiments.length, 2);
  assert.equal((await route.POST(post("http://127.0.0.1:3000", { experiment_id: "run1", name: "Research" }))).status, 200);
  assert.equal((await route.POST(post("http://127.0.0.1:3000", { experiment_id: "run3", name: "research" }))).status, 200);
  families = (await (await get()).json()).families;
  const named = families.find((f) => f.kind === "named");
  assert.deepEqual(named.experiments.map((e) => e.id).sort(), ["run1", "run3"]);
  assert.equal(named.experiments.find((e) => e.id === "run1").operators[0].description, "Compare claims");
  assert.equal((await route.POST(post("http://127.0.0.1:3000", { experiment_id: "missing", name: "Research" }))).status, 404);
  env.NODE_ENV = "production";
  assert.equal((await get()).status, 403);
});
