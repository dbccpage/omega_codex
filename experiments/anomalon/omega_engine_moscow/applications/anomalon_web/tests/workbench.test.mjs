import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import path from "node:path";
import * as crypto from "node:crypto";
import { loadTs, root } from "./_load.mjs";

// Objects built inside the vm context have another realm's prototypes, so compare as plain JSON.
const plain = (x) => JSON.parse(JSON.stringify(x === undefined ? null : x));
const eq = (a, b, m) => assert.deepStrictEqual(plain(a), plain(b), m);
const lib = (name, opts) => loadTs(`lib/workbench/${name}.ts`, opts);

// ---------- request validation and the proxy route ----------

const RUN = "run_0123456789abcdef";
const KEY = "wb-0123456789abcdef0123";

test("local offline route is restricted to loopback origin and never permits live calls", async () => {
  const forwarded = [];
  const handler = loadTs("app/api/workbench/[step]/route.ts", {
    mocks: {
      "@clerk/nextjs/server": { auth: async () => ({ userId: null }) },
      "@/lib/engine": {
        refusal: (status, code) => Response.json({ code }, { status }),
        forward: async (...args) => { forwarded.push(args); return Response.json({ ok: true }); },
      },
    },
    globals: { process: { env: { NODE_ENV: "development", WORKBENCH_LOCAL_OFFLINE: "1", PFP_ENGINE_URL: "http://127.0.0.1:18080" } } },
  });
  const post = (step, body, origin = "http://127.0.0.1:3000") => handler.POST(
    new Request(`http://127.0.0.1:3000/api/workbench/${step}`, { method: "POST", headers: { host: "127.0.0.1:3000", origin }, body: JSON.stringify(body) }),
    { params: Promise.resolve({ step }) },
  );
  assert.equal((await post("prepare", { seed: "test", mode: "offline" })).status, 200);
  assert.equal((await post("prepare", { seed: "test", mode: "live" })).status, 403);
  assert.equal((await post("call", { run_id: RUN, idempotency_key: KEY })).status, 403);
  assert.equal((await post("prepare", { seed: "test" }, "https://example.com")).status, 403);
  assert.equal(forwarded.length, 1);
  assert.equal(forwarded[0][2].withKey, false);
});

test("validate: only allow-listed fields pass; identity, quota, cost and granted mode never do", () => {
  const { validateStep } = lib("validate");
  for (const extra of ["user_id", "userId", "quota", "cost", "granted_mode", "x-anomalon-user", "openrouter_key", "authority_effect"]) {
    const r = validateStep("prepare", { seed: "Compare two quotes.", [extra]: "x" });
    assert.equal(r.ok, false, extra);
    assert.equal(r.code, "REQUEST_INVALID");
  }
  const ok = validateStep("prepare", { seed: "Compare two quotes.", family: "auto", mode: "live" });
  assert.equal(ok.ok, true);
  assert.equal(ok.withKey, true, "live prepare reads the saved key so the engine can decide");
  assert.equal(validateStep("prepare", { seed: "x" }).withKey, false);
  assert.equal(validateStep("prepare", { seed: "x" }).body.mode, "offline");
  assert.equal(validateStep("prepare", { seed: "x", mode: "premium" }).ok, false);
  assert.equal(validateStep("prepare", { seed: "x", family: "other" }).ok, false);
  assert.equal(validateStep("prepare", { seed: "x", apply_ops: ["../x"] }).ok, false);
  assert.equal(validateStep("prepare", { seed: "   " }).ok, false);
});

test("validate: size limits are bytes, not characters", () => {
  const { validateStep, MAX_SEED_BYTES, MAX_REPLY_BYTES } = lib("validate");
  assert.equal(validateStep("prepare", { seed: "a".repeat(MAX_SEED_BYTES) }).ok, true);
  const big = validateStep("prepare", { seed: "a".repeat(MAX_SEED_BYTES + 1) });
  assert.equal(big.status, 413);
  // 6000 three-byte characters are 18000 bytes: under the limit by length, over by bytes.
  assert.equal(validateStep("prepare", { seed: "€".repeat(6000) }).status, 413);
  assert.equal(validateStep("check", { run_id: RUN, raw_reply: "a".repeat(MAX_REPLY_BYTES + 1) }).status, 413);
});

test("validate: call needs an idempotency key and passes it through; check needs exactly one of reply or fixture", () => {
  const { validateStep } = lib("validate");
  assert.equal(validateStep("call", { run_id: RUN }).ok, false);
  assert.equal(validateStep("call", { run_id: RUN, idempotency_key: "short" }).ok, false);
  const c = validateStep("call", { run_id: RUN, idempotency_key: KEY });
  assert.equal(c.ok, true);
  eq(c.body, { run_id: RUN, idempotency_key: KEY });
  assert.equal(c.withKey, true);
  assert.equal(validateStep("check", { run_id: RUN }).ok, false);
  assert.equal(validateStep("check", { run_id: RUN, raw_reply: "{}", fixture: "recorded_correct" }).ok, false);
  assert.equal(validateStep("check", { run_id: RUN, fixture: "recorded_correct" }).ok, true);
  assert.equal(validateStep("check", { run_id: RUN, raw_reply: "{}" }).withKey, false);
  assert.equal(validateStep("package", { run_id: "x" }).ok, false);
  assert.equal(validateStep("cancel", { run_id: RUN }).ok, true);
  assert.equal(validateStep("cancel", []).ok, false);
});

function proxy({ userId = "user_2abcDEF" } = {}) {
  const calls = [];
  const keyReads = [];
  class VaultError extends Error {}
  const engine = loadTs("lib/engine.ts", {
    mocks: {
      "server-only": {},
      "@/lib/keyvault": { VaultError, async userKey(id) { keyReads.push(id); return "sk-or-saved"; } },
    },
    globals: {
      process: { env: { PFP_ENGINE_URL: "https://engine.invalid/", PFP_ENGINE_TOKEN: "tok" } },
      async fetch(url, init) {
        calls.push({ url, init });
        return Response.json({ status: "COMPLETE" });
      },
    },
  });
  const handler = loadTs("app/api/workbench/[step]/route.ts", {
    mocks: { "@clerk/nextjs/server": { auth: async () => ({ userId }) }, "@/lib/engine": engine },
  });
  const post = (step, body, headers = {}) =>
    handler.POST(new Request(`http://localhost/api/workbench/${step}`, { method: "POST", headers, body: typeof body === "string" ? body : JSON.stringify(body) }), { params: Promise.resolve({ step }) });
  return { post, calls, keyReads, engine };
}

test("proxy: signed-out requests get 401 and reach neither the key store nor the engine", async () => {
  const p = proxy({ userId: null });
  const r = await p.post("prepare", { seed: "x" });
  assert.equal(r.status, 401);
  assert.equal((await r.json()).refusal.code, "UNAUTHORIZED");
  assert.equal(p.calls.length, 0);
  assert.equal(p.keyReads.length, 0);
});

test("proxy: the engine sees the Clerk user id from the session, never one from the body or headers", async () => {
  const p = proxy({ userId: "user_2abcDEF" });
  const r = await p.post("prepare", { seed: "Compare two quotes." }, { "X-Anomalon-User": "attacker" });
  assert.equal(r.status, 200);
  assert.equal(p.calls.length, 1);
  assert.equal(p.calls[0].url, "https://engine.invalid/v1/workbench/prepare");
  assert.equal(p.calls[0].init.headers["X-Anomalon-User"], "user_2abcDEF");
  assert.equal(p.calls[0].init.headers.Authorization, "Bearer tok");
  assert.equal(p.calls[0].init.headers["X-OpenRouter-Key"], undefined, "offline prepare does not read the saved key");
  const smuggled = await p.post("prepare", { seed: "x", user_id: "attacker" });
  assert.equal(smuggled.status, 400);
  assert.equal(p.calls.length, 1, "a refused body is never forwarded");
});

test("proxy: call forwards the idempotency key and the saved key; the body is the engine's, not the browser's", async () => {
  const p = proxy();
  const r = await p.post("call", { run_id: RUN, idempotency_key: KEY });
  assert.equal(r.status, 200);
  eq(JSON.parse(p.calls[0].init.body), { run_id: RUN, idempotency_key: KEY });
  assert.equal(p.calls[0].init.headers["X-OpenRouter-Key"], "sk-or-saved");
  eq(p.keyReads, ["user_2abcDEF"]);
});

test("proxy: oversize and malformed bodies and unknown steps are refused before any forward", async () => {
  const p = proxy();
  assert.equal((await p.post("prepare", "{not json")).status, 400);
  assert.equal((await p.post("prepare", JSON.stringify({ seed: "a".repeat(70 * 1024) }))).status, 413);
  assert.equal((await p.post("prepare", "x", { "content-length": String(70 * 1024) })).status, 413);
  assert.equal((await p.post("steal", {})).status, 404);
  assert.equal(p.calls.length, 0);
});

test("engine.forward refuses a user id that is not a short ASCII token", async () => {
  const p = proxy({ userId: "bad\r\nX-Evil: 1" });
  const r = await p.post("cancel", { run_id: RUN });
  assert.equal(r.status, 500);
  assert.equal(p.calls.length, 0);
});

// ---------- middleware ----------

test("middleware protects app tools and leaves Audit and recorded Workbench public", async () => {
  const protectedPaths = [];
  const mod = loadTs("middleware.ts", {
    globals: { process: { env: { NEXT_PUBLIC_CLERK_PUBLISHABLE_KEY: "configured-test-key" } } },
    mocks: {
      "@clerk/nextjs/server": {
        createRouteMatcher: (patterns) => (req) => patterns.some((p) => new RegExp(`^${p}$`).test(new URL(req.url).pathname)),
        clerkMiddleware: (fn) => (req) => fn({ protect: async () => protectedPaths.push(req.nextUrl.pathname) }, req),
      },
    },
  });
  for (const p of ["/workbench", "/workbench/", "/pricing", "/app/workbench", "/app", "/app/review", "/app/settings", "/app/future-tool"]) {
    await mod.default({ url: `http://localhost${p}`, nextUrl: { pathname: p } }, {});
  }
  eq(protectedPaths, ["/app/workbench", "/app/review", "/app/settings", "/app/future-tool"]);
  // The recorded ZIP is a static file; the matcher skips any path with a dot.
  const re = new RegExp(`^${mod.config.matcher[0]}$`);
  assert.equal(re.test("/workbench/supplier-recorded.zip"), false);
  assert.equal(re.test("/workbench"), true);
});

// ---------- summary wording (test 4) ----------

const row = (id, verdict) => ({ check_id: id, verdict, evaluator_kind: "parser", predicate: "p" });

test("summary: 'All N host checks passed' only when every check is Accepted and none NotMeasured", () => {
  const { summarizeChecks, terminalView } = lib("summary");
  const all = summarizeChecks([row("a", "Accepted"), row("b", "Accepted")]);
  assert.equal(all.text, "All 2 host checks passed.");
  assert.equal(all.tone, "ok");
  for (const bad of ["Rejected", "NotMeasured", "Surprise"]) {
    const s = summarizeChecks([row("a", "Accepted"), row("b", bad)]);
    assert.doesNotMatch(s.text, /All \d+ host checks passed/, bad);
    assert.equal(s.allAccepted, false);
    assert.match(s.text, /b/);
  }
  assert.equal(summarizeChecks([row("a", "Accepted"), row("b", "Rejected")]).tone, "bad");
  assert.equal(summarizeChecks([row("a", "Accepted"), row("b", "NotMeasured")]).tone, "warn");
  assert.doesNotMatch(summarizeChecks([]).text, /passed/);
  assert.doesNotMatch(summarizeChecks(null).text, /passed/);
  // A claimed Verified with a failing list is not shown as verified.
  const v = terminalView("Verified", null, summarizeChecks([row("a", "Rejected")]));
  assert.equal(v.label, "Not verified");
  assert.notEqual(v.tone, "ok");
  assert.equal(terminalView("Verified", null, all).tone, "ok");
});

test("summary: terminal chips follow baseline 6.3", () => {
  const { terminalView, chipForVerdict } = lib("summary");
  const tone = (t, d) => terminalView(t, d).tone;
  assert.equal(tone("VerifiedWithResiduals"), "warn");
  assert.equal(tone("NeedsExternalOracle"), "warn");
  for (const t of ["OpenObstruction", "InfrastructureFailure", "BudgetExhausted", "BlockedByEvidence"]) assert.equal(tone(t), "bad", t);
  assert.equal(tone(null), "mute");
  assert.equal(tone("Verified", "RUN_CANCELLED"), "mute");
  assert.equal(tone("InfrastructureFailure", "PFP_OUTCOME_UNKNOWN"), "mute");
  assert.equal(chipForVerdict("Accepted").tone, "ok");
  assert.equal(chipForVerdict("Rejected").tone, "bad");
  assert.equal(chipForVerdict("NotMeasured").tone, "warn");
});

// ---------- zip ----------

function storedZip(files) {
  const parts = [];
  const central = [];
  let offset = 0;
  const crcOf = (b) => {
    const { crc32 } = lib("zip");
    return crc32(b);
  };
  for (const [name, content, badCrc] of files) {
    const nameB = Buffer.from(name);
    const data = Buffer.from(content);
    const crc = badCrc ? 1 : crcOf(data);
    const local = Buffer.alloc(30);
    local.writeUInt32LE(0x04034b50, 0);
    local.writeUInt16LE(20, 4);
    local.writeUInt32LE(crc, 14);
    local.writeUInt32LE(data.length, 18);
    local.writeUInt32LE(data.length, 22);
    local.writeUInt16LE(nameB.length, 26);
    parts.push(local, nameB, data);
    const c = Buffer.alloc(46);
    c.writeUInt32LE(0x02014b50, 0);
    c.writeUInt16LE(20, 4);
    c.writeUInt16LE(20, 6);
    c.writeUInt32LE(crc, 16);
    c.writeUInt32LE(data.length, 20);
    c.writeUInt32LE(data.length, 24);
    c.writeUInt16LE(nameB.length, 28);
    c.writeUInt32LE(offset, 42);
    central.push(c, nameB);
    offset += 30 + nameB.length + data.length;
  }
  const cd = Buffer.concat(central);
  const end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50, 0);
  end.writeUInt16LE(files.length, 8);
  end.writeUInt16LE(files.length, 10);
  end.writeUInt32LE(cd.length, 12);
  end.writeUInt32LE(offset, 16);
  return new Uint8Array(Buffer.concat([...parts, cd, end]));
}

test("zip: stored entries are read back, CRCs checked, unsafe names listed but never decoded", () => {
  const { readStoredZip, crc32, base64ToBytes } = lib("zip");
  assert.equal(crc32(new TextEncoder().encode("123456789")), 0xcbf43926);
  const z = storedZip([["manifest.json", "{}"], ["bad.txt", "abc", true], ["../evil.txt", "x"], ["dir/a.txt", "y"]]);
  const r = readStoredZip(z);
  const by = Object.fromEntries(r.entries.map((e) => [e.name, e]));
  assert.equal(by["manifest.json"].crcOk, true);
  assert.equal(by["bad.txt"].crcOk, false);
  assert.equal(by["../evil.txt"].safe, false);
  assert.equal(by["../evil.txt"].bytes, null);
  assert.equal(by["dir/a.txt"].bytes, null);
  eq(readStoredZip(new Uint8Array(10)).entries, []);
  assert.match(readStoredZip(new Uint8Array(10)).problems[0], /Not a ZIP/);
  eq([...base64ToBytes(Buffer.from("hello").toString("base64"))], [...Buffer.from("hello")]);
});

test("download (test 1): the committed recorded ZIP opens, every file's SHA-256 equals the manifest, and the bundle names these bytes", () => {
  const { readStoredZip } = lib("zip");
  const raw = readFileSync(path.join(root, "public/workbench/supplier-recorded.zip"));
  const bytes = new Uint8Array(raw);
  const r = readStoredZip(bytes);
  eq(r.problems, []);
  assert.ok(r.entries.length >= 10);
  assert.ok(r.entries.every((e) => e.safe && e.crcOk === true), "all entries safe with a good CRC");
  const manifestEntry = r.entries.find((e) => e.name === "manifest.json");
  const manifest = JSON.parse(Buffer.from(manifestEntry.bytes).toString("utf8"));
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  eq(bundle.package.manifest, manifest, "the bundle and the ZIP carry the same manifest");
  assert.equal(bundle.package.zip_sha256, crypto.createHash("sha256").update(raw).digest("hex"), "the bundle names these ZIP bytes");
  for (const f of manifest.files) {
    const entry = r.entries.find((e) => e.name === f.name);
    assert.ok(entry, `${f.name} is in the ZIP`);
    assert.equal(crypto.createHash("sha256").update(entry.bytes).digest("hex"), f.sha256, f.name);
  }
  assert.equal(manifest.files.length, r.entries.length - 1, "the manifest lists every file except itself");
  // No secret-shaped text in any file of the package.
  for (const e of r.entries) {
    const t = Buffer.from(e.bytes).toString("utf8");
    assert.doesNotMatch(t, /sk-or-|Bearer |PFP_ENGINE_TOKEN|X-Anomalon-User/i, e.name);
  }
});

test("recorded bundle is the record_demo output as it is: real engine data, no placeholder", () => {
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  assert.equal(bundle.placeholder, undefined);
  assert.equal(bundle.origin, "recorded_fixture");
  assert.match(bundle.recorded.engine_commit, /^[0-9a-f]{40}$/);
  assert.match(bundle.recorded.recorded_at, /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/);
  assert.equal(bundle.prepare.schema_version, "omega.pfp.workbench-run.v1");
  assert.equal(bundle.prepare.mode_granted, "offline");
  eq(bundle.prepare.usage, { provider_calls: 0, reserved_calls: 0, outcome_unknown_calls: 0 });
  assert.equal(bundle.prepare.terminal, null);
  eq(Object.keys(bundle.checks).sort(), ["recorded_correct", "recorded_self_approval", "recorded_wrong_deadline", "recorded_wrong_total"]);
  for (const c of Object.values(bundle.checks)) assert.equal(c.origin, "recorded_fixture");
  // Wire shapes the page reads (engine API as emitted): stage ids, manifest names, ignored fields as an object.
  assert.ok(bundle.prepare.stages.every((st) => typeof st.id === "string" && typeof st.status === "string"));
  assert.ok(bundle.package.manifest.files.every((f) => typeof f.name === "string" && /^[0-9a-f]{64}$/.test(f.sha256)));
  assert.equal(typeof bundle.checks.recorded_self_approval.ignored_fields, "object");
  assert.ok("authorized" in bundle.checks.recorded_self_approval.ignored_fields);
  for (const k of ["seed_density", "edit_displacement", "section_separation", "exact_purity", "exact_overlap"]) assert.equal(typeof bundle.prepare.quantum[k], "object", k);
});

// ---------- history, guard, client ----------

function memoryStore(opts = {}) {
  const m = new Map();
  return {
    getItem: (k) => { if (opts.throwOnGet) throw new Error("blocked"); return m.has(k) ? m.get(k) : null; },
    setItem: (k, v) => { if (opts.throwOnSet) throw new Error("quota"); if (opts.maxLen && v.length > opts.maxLen) throw new Error("quota"); m.set(k, v); },
    removeItem: (k) => m.delete(k),
  };
}
const entry = (id, parent) => ({ run_id: id, seed_text: "seed " + id, created_at: "2026-11-06", parent_run: parent ?? null, run: { run_id: id } });

test("history: round trip, newest 20, children, and every accessor failure is survived", () => {
  const h = lib("history");
  const s = memoryStore();
  let list = [];
  for (let i = 0; i < 25; i++) list = h.upsertEntry(list, entry("r" + i));
  assert.equal(h.writeHistory(list, s).length, 20);
  const back = h.readHistory(s);
  assert.equal(back.length, 20);
  assert.equal(back[0].run_id, "r5");
  eq(h.childrenOf([entry("a"), entry("b", "a")], "a").map((e) => e.run_id), ["b"]);
  eq(h.readHistory(memoryStore({ throwOnGet: true })), []);
  assert.equal(h.writeHistory([entry("a")], memoryStore({ throwOnSet: true })).length, 0, "nothing kept when storage always fails");
  const small = memoryStore({ maxLen: 600 });
  const kept = h.writeHistory([entry("a"), entry("b"), entry("c")], small);
  assert.ok(kept.length >= 1 && kept.length <= 3);
  const bad = memoryStore();
  bad.setItem(h.HISTORY_KEY, "{not json");
  eq(h.readHistory(bad), []);
  bad.setItem(h.HISTORY_KEY, JSON.stringify([{ run_id: "x" }, entry("ok")]));
  eq(h.readHistory(bad).map((e) => e.run_id), ["ok"]);
  h.clearHistory(s);
  eq(h.readHistory(s), []);
  assert.equal(h.readHistory(null).length, 0, "no window, no storage: empty, no throw");
});

test("guard: a double click gets the same key and is a duplicate; a definitive answer releases it; an unknown outcome keeps the key", () => {
  const { createSubmitGuard, randomKey } = lib("guard");
  let n = 0;
  const g = createSubmitGuard(() => `k${++n}`);
  const a = g.begin("call:r1");
  const b = g.begin("call:r1");
  eq(a, { key: "k1", duplicate: false });
  eq(b, { key: "k1", duplicate: true });
  assert.equal(g.inflight("call:r1"), true);
  g.finish("call:r1", false);
  assert.equal(g.inflight("call:r1"), false);
  eq(g.begin("call:r1"), { key: "k1", duplicate: false }, "retry after an unknown outcome reuses the key");
  g.finish("call:r1", true);
  eq(g.begin("call:r1"), { key: "k2", duplicate: false }, "a new logical submit gets a new key");
  assert.equal(g.begin("call:r2").key, "k3", "scopes are independent");
  const { validateStep } = lib("validate");
  assert.equal(validateStep("call", { run_id: RUN, idempotency_key: randomKey() }).ok, true, "real keys satisfy the proxy");
});

test("client.classify: unknown outcomes are not definitive", () => {
  const { classify, describeRefusal } = lib("client");
  eq([classify(0, null, true).kind, classify(0, null, true).definitive], ["network", false]);
  assert.equal(classify(502, { status: "REFUSED", refusal: { code: "ENGINE_UNREACHABLE" } }).definitive, false);
  assert.equal(classify(401, { status: "REFUSED", refusal: { code: "UNAUTHORIZED" } }).kind, "unauthorized");
  assert.equal(classify(404, { status: "REFUSED", refusal: { code: "RUN_NOT_FOUND" } }).kind, "gone");
  assert.equal(classify(409, { status: "REFUSED", refusal: { code: "IN_FLIGHT" } }).definitive, false);
  assert.equal(classify(200, { status: "COMPLETE" }).kind, "ok");
  assert.equal(classify(200, "oops").kind, "refused");
  assert.match(describeRefusal({ code: "REVIEW_DISABLED", message: "" }), /Paper review is not enabled on this site\./);
});

// ---------- quantum (test 21/22 side: no floor, only returned values) ----------

test("quantum: bar heights come from returned values only, with no minimum", () => {
  const { barHeights, formatDiagnostic, ratToDecimal, readingValues } = lib("quantum");
  eq(barHeights([0.5, 0.25, 0]), [100, 50, 0]);
  eq(barHeights([0, 0]), [0, 0]);
  eq(barHeights(null), []);
  const tiny = barHeights([1, 0.001]);
  assert.ok(tiny[1] < 4 && tiny[1] > 0, "a small value is drawn small, not raised to 4%");
  assert.equal(formatDiagnostic(1e-12), "0 within tolerance");
  assert.equal(formatDiagnostic(0.5), "0.5");
  assert.equal(formatDiagnostic(undefined), "—");
  assert.equal(ratToDecimal("13/24", 6), "0.541666");
  assert.equal(ratToDecimal("nonsense"), null);
  const vals = readingValues({ purity: "1/4", gap: 0.5 });
  assert.equal(vals.find((v) => v.name === "purity").decimal, "0.2500000000");
});

test("Analyzer has no 4% minimum bar height", () => {
  const src = readFileSync(path.join(root, "components/Analyzer.tsx"), "utf8");
  assert.doesNotMatch(src, /Math\.max\(\s*4\b/);
  assert.doesNotMatch(src, /\b4\s*%/);
});

test("Reviewer says 'Paper review is not enabled on this site.' for REVIEW_DISABLED", () => {
  const src = readFileSync(path.join(root, "components/Reviewer.tsx"), "utf8");
  assert.match(src, /REVIEW_DISABLED/);
  assert.match(src, /Paper review is not enabled on this site\./);
});

// ---------- inert rendering (test 18) ----------

const MALICIOUS = [
  "<script>window.__pwned=1</script>",
  '<img src=x onerror="window.__pwned=2">',
  "<svg onload=alert(1)>",
  "[click](javascript:alert(1)) **bold** `code`",
];

function renderRecorded(mutate) {
  const React = loadReal("react");
  const { renderToStaticMarkup } = loadReal("react-dom/server");
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  mutate(bundle);
  const mod = loadTs("components/workbench/RecordedDemo.tsx", {
    mocks: { "next/link": { __esModule: true, default: (p) => React.createElement("a", { href: p.href }, p.children) } },
  });
  return renderToStaticMarkup(React.createElement(mod.default, { bundle }));
}
import { createRequire } from "node:module";
const loadReal = createRequire(path.join(root, "package.json"));

test("recorded page: markup-looking text from seeds, prompts, facts and checks is escaped, never rendered", () => {
  const html = renderRecorded((b) => {
    b.seed_text = MALICIOUS.join("\n");
    b.default_fixture = "recorded_wrong_total";
    b.prepare.prompts.portable = MALICIOUS.join("\n");
    b.prepare.family.reason = MALICIOUS[2];
    b.prepare.family.facts = b.prepare.family.facts.map((f, i) => ({ ...f, value: MALICIOUS[i % MALICIOUS.length], text: MALICIOUS[0] }));
    for (const fx of Object.values(b.checks)) {
      for (const c of fx.checks) { c.detail = MALICIOUS[1]; c.observed = MALICIOUS[0]; if (c.verdict === "Rejected") c.check_id = MALICIOUS[0]; }
      fx.summary_text = MALICIOUS[2];
    }
  });
  assert.doesNotMatch(html, /<script/i, "no script element from data");
  assert.doesNotMatch(html, /<img[^>]*onerror/i);
  assert.doesNotMatch(html, /<svg[^>]*onload/i);
  assert.doesNotMatch(html, /href="javascript:/i);
  assert.match(html, /&lt;script&gt;window\.__pwned=1&lt;\/script&gt;/);
  assert.match(html, /&lt;svg onload=alert\(1\)&gt;/, "the family reason is text");
});

test("recorded page: banner says recorded and no model ran, with the commit and date from the bundle; nothing talks to the engine", () => {
  const html = renderRecorded((b) => {
    b.recorded.engine_commit = "abcdef0123456789";
    b.recorded.recorded_at = "2026-11-05T01:02:03Z";
  });
  assert.match(html, /Recorded example/);
  assert.match(html, /no model ran/);
  assert.match(html, /abcdef012/);
  assert.match(html, /2026-11-05T01:02:03Z/);
  assert.doesNotMatch(html, /placeholder/i);
  assert.doesNotMatch(html, /api\/workbench/);
  assert.match(html, /\/workbench\/supplier-recorded\.zip/);
});

test("quantum view: bars and numbers are the returned ones; a reading that does not apply says so", () => {
  const React = loadReal("react");
  const { renderToStaticMarkup } = loadReal("react-dom/server");
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  const mod = loadTs("components/workbench/QuantumView.tsx");
  const html = renderToStaticMarkup(React.createElement(mod.default, { quantum: bundle.prepare.quantum }));
  const spectrum = bundle.prepare.quantum.seed_density.data.spectrum;
  const bars = [...html.matchAll(/data-value="([^"]+)" data-height="([^"]+)"/g)];
  assert.equal(bars.length, spectrum.length);
  bars.forEach((m, i) => { assert.equal(Number(m[1]), spectrum[i]); assert.ok(Number(m[2]) >= 0 && Number(m[2]) <= 100); });
  assert.equal(Number(bars[0][2]), 100, "the largest value is full height, nothing is floored");
  assert.match(html, /not applicable to this run/, "no edit: the edit-displacement reading is not applicable");
  assert.match(html, /floating-point diagnostic \(f64\), not a certified value/);
  assert.match(html, /exact rational/);
  assert.match(html, /exactly \d+\/\d+/);
  assert.match(html, /What this is not/);
  assert.match(html, /R3/, "the not-computed reading is named");
  assert.doesNotMatch(html, /NaN|undefined|\[object/);
  const none = renderToStaticMarkup(React.createElement(mod.default, { quantum: null }));
  assert.match(none, /no quantum readings/);
});

test("client: stages merge by id; the engine's refusal codes have wording", () => {
  const { mergeStages, describeRefusal, classify } = lib("client");
  eq(mergeStages([{ id: "a", status: "not_run" }, { id: "b", status: "done" }], [{ id: "a", status: "done" }]).map((x) => [x.id, x.status]), [["a", "done"], ["b", "done"]]);
  for (const code of ["WORKBENCH_KEY_REQUIRED", "RUN_CANCELLED", "RUN_NOT_FOUND", "USER_REQUIRED", "USER_INVALID", "MODE_NOT_LIVE", "RUN_ALREADY_CALLED", "SCHEMA_VERSION_MISMATCH", "RUN_STORE_FULL", "REVIEW_DISABLED", "CALL_IN_FLIGHT", "IN_FLIGHT", "USER_DAILY_CAP", "SPONSOR_USER_CAP", "SPONSOR_GLOBAL_CAP"]) {
    const msg = describeRefusal({ code, message: "engine words" });
    assert.notEqual(msg, "engine words", `${code} has its own wording`);
  }
  assert.equal(classify(409, { status: "REFUSED", refusal: { code: "CALL_IN_FLIGHT" } }).kind, "in_flight");
  assert.equal(classify(200, { status: "CALLED" }).kind, "ok");
  assert.equal(classify(200, { status: "OUTCOME_UNKNOWN" }).kind, "ok");
});

test("format: an engine edit record reads as an insertion with its place in the original", () => {
  const { diffParts } = lib("format");
  const p = diffParts({ kind: "insert", op: "HP_PROMPT_001", anchor: "c1", at_original_byte: 133, inserted: "[note]" });
  assert.equal(p.after, "[note]");
  assert.match(p.where, /133/);
});

test("recorded fixtures: the wrong-total and self-approval replies are not summarised as passing", () => {
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  const { summarizeChecks } = lib("summary");
  assert.equal(summarizeChecks(bundle.checks.recorded_correct.checks).allAccepted, true);
  for (const k of ["recorded_wrong_total", "recorded_self_approval"]) {
    const s = summarizeChecks(bundle.checks[k].checks);
    assert.equal(s.allAccepted, false, k);
    assert.ok(s.rejected.length >= 1);
  }
  assert.ok(bundle.checks.recorded_self_approval.checks.some((c) => c.check_id === "no_self_authority" && c.verdict === "Rejected"));
});

// ---------- funding lanes ----------

const LANES_ALLOWED = {
  default: "offline",
  lanes: [
    { lane: "byok", provider: "openrouter", model: "openrouter/free", available: false, reason_code: "WORKBENCH_KEY_REQUIRED", reason: "no key of your own" },
    { lane: "sponsor_free", provider: "openrouter", model: "openrouter/free", available: false, reason_code: "SPONSOR_USER_CAP", reason: "used up" },
    { lane: "work_anthropic", provider: "anthropic", model: "claude-sonnet-5-5", available: true, reason_code: "WORK_AVAILABLE", reason: "open to this account" },
  ],
};

test("validate: call may name a funded lane; only the work lane skips the user's OpenRouter key", () => {
  const { validateStep } = lib("validate");
  const plainCall = validateStep("call", { run_id: RUN, idempotency_key: KEY });
  eq(plainCall.body, { run_id: RUN, idempotency_key: KEY });
  assert.equal(plainCall.withKey, true);
  const work = validateStep("call", { run_id: RUN, idempotency_key: KEY, provider: "anthropic" });
  assert.equal(work.ok, true);
  eq(work.body, { run_id: RUN, idempotency_key: KEY, provider: "anthropic" });
  assert.equal(work.withKey, false, "the user's own key is not read or forwarded for a host-funded Anthropic call");
  const or = validateStep("call", { run_id: RUN, idempotency_key: KEY, provider: "openrouter" });
  assert.equal(or.ok, true);
  assert.equal(or.withKey, true);
  for (const bad of ["openai", "", "Anthropic", 7, null, ["anthropic"]]) {
    const r = validateStep("call", { run_id: RUN, idempotency_key: KEY, provider: bad });
    assert.equal(r.ok, false, String(bad));
    assert.equal(r.code, "REQUEST_INVALID");
  }
  // The browser cannot name a model, a price or a cap.
  for (const extra of ["model", "max_tokens", "work_users", "cents"]) {
    assert.equal(validateStep("call", { run_id: RUN, idempotency_key: KEY, [extra]: "x" }).ok, false, extra);
  }
});

test("funding: the work lane is offered only when the engine's prepare response says so", () => {
  const f = lib("funding");
  eq(f.workLaneOffer({ funding_lanes: LANES_ALLOWED }), { model: "claude-sonnet-5-5" });
  const closed = { ...LANES_ALLOWED, lanes: LANES_ALLOWED.lanes.map((l) => (l.lane === "work_anthropic" ? { ...l, available: false, reason_code: "WORK_USER_NOT_ALLOWED" } : l)) };
  assert.equal(f.workLaneOffer({ funding_lanes: closed }), null);
  // No lane information (an older engine, a recorded example) is never read as available.
  assert.equal(f.workLaneOffer({}), null);
  assert.equal(f.workLaneOffer(null), null);
  assert.equal(f.workLaneOffer({ funding_lanes: { default: "byok", lanes: [{ lane: "work_anthropic", available: "yes" }] } }), null);
});

test("funding: the OpenRouter button follows the default lane, and an older engine keeps the old behaviour", () => {
  const f = lib("funding");
  assert.equal(f.openRouterCallable({ funding_lanes: { default: "byok" } }), true);
  assert.equal(f.openRouterCallable({ funding_lanes: { default: "sponsor_free" } }), true);
  assert.equal(f.openRouterCallable({ funding_lanes: LANES_ALLOWED }), false, "live granted only through the work lane");
  assert.equal(f.openRouterCallable({}), true);
});

test("funding: lanes and the receipt line are plain text from the engine's record", () => {
  const f = lib("funding");
  const rows = f.laneViews({ funding_lanes: LANES_ALLOWED });
  eq(rows.map((r) => [r.lane, r.available, r.isDefault]), [["byok", false, false], ["sponsor_free", false, false], ["work_anthropic", true, false]]);
  assert.match(f.defaultLaneSentence({ funding_lanes: LANES_ALLOWED }), /No lane can pay/);
  assert.match(f.defaultLaneSentence({ funding_lanes: { default: "sponsor_free" } }), /sponsored free models/);
  assert.match(f.defaultLaneSentence({}), /did not say/);
  eq(f.laneViews({}), []);
  assert.match(f.fundingLine({ lane: "work_anthropic", provider: "anthropic", requested_model: "claude-sonnet-5-5", served_by: "claude-sonnet-5-5" }), /Anthropic work lane; served by anthropic, claude-sonnet-5-5/);
  assert.match(f.fundingLine({ lane: "offline", provider: null }), /No model was called/);
  assert.match(f.fundingLine(undefined), /No funding record/);
  assert.equal(f.laneLabel("sponsor_free"), "the site's sponsored free models");
});

test("funding: money is shown from integer micro-USD without floating point", () => {
  const { microUsd } = lib("funding");
  assert.equal(microUsd(5400), "$0.005400");
  assert.equal(microUsd(2_500_000), "$2.500000");
  assert.equal(microUsd(0), "$0.000000");
  assert.equal(microUsd(null), "unknown");
  assert.equal(microUsd(-1), "unknown");
  assert.equal(microUsd(1.5), "unknown");
  const src = readFileSync(path.join(root, "lib/workbench/funding.ts"), "utf8");
  assert.ok(!/toFixed|parseFloat|Number\(|\d\.\d/.test(src.replace(/\/\/.*$/gm, "")), "no float arithmetic in the funding helpers");
});

test("client: the funding refusal codes have their own wording", () => {
  const { describeRefusal } = lib("client");
  for (const code of ["SPONSOR_FREE_ONLY", "WORK_MODE_OFF", "WORK_USER_NOT_ALLOWED", "WORK_KEY_MISSING", "WORK_MODEL_UNPRICED", "WORK_DAILY_CAP"]) {
    assert.notEqual(describeRefusal({ code, message: "engine words" }), "engine words", code);
  }
});

test("the workbench UI offers the work lane only through the engine's lane list, and never names a key or a price", () => {
  const ui = readFileSync(path.join(root, "components/workbench/Workbench.tsx"), "utf8");
  assert.match(ui, /workLaneOffer\(active\.run\)/);
  assert.match(ui, /runLive\(active, "anthropic"\)/);
  const view = readFileSync(path.join(root, "components/workbench/RunView.tsx"), "utf8");
  assert.ok(!/ANTHROPIC_API_KEY|sk-ant/.test(ui + view));
});

test("the recorded example is unchanged by the funding fields", () => {
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  const f = lib("funding");
  assert.equal(bundle.prepare.funding_lanes, undefined);
  assert.equal(f.workLaneOffer(bundle.prepare), null);
  eq(f.laneViews(bundle.prepare), []);
});

// ---------- purity trajectory: the gate vector decides, a purity is never alone ----------

function renderTrajectory(trajectory) {
  const React = loadReal("react");
  const { renderToStaticMarkup } = loadReal("react-dom/server");
  const mod = loadTs("components/workbench/TrajectoryView.tsx");
  return renderToStaticMarkup(React.createElement(mod.default, { trajectory }));
}

function recordedTrajectory() {
  const bundle = JSON.parse(readFileSync(path.join(root, "lib/workbench/recorded/supplier.bundle.json"), "utf8"));
  return bundle.prepare.trajectory;
}

test("trajectory: the recorded bundle carries it, with the exact values and the gate vector", () => {
  const t = recordedTrajectory();
  assert.equal(t.schema, "omega.pfp.workbench-trajectory.v1");
  assert.equal(t.points.length, 2);
  assert.equal(t.points[0].quantum_picture.purity_current.exact, "22441/215040");
  assert.equal(t.points[0].quantum_picture.purity_restart.exact, "18803/165888");
  assert.equal(t.points[1].quantum_picture.qjsd_previous.label, "float");
  for (const p of t.points) assert.deepEqual(p.gates.map((g) => g.id), ["G1", "G2", "G3", "G4", "G5", "G6"]);
  const { validateTrajectory } = lib("validate");
  assert.equal(validateTrajectory(t).ok, true);
});

test("trajectory: no purity cell renders without its gate vector, and none is coloured", () => {
  const html = renderTrajectory(recordedTrajectory());
  const points = html.split('<li class="wb-card"').slice(1);
  assert.equal(points.length, 2);
  let purityCells = 0;
  for (const p of points) {
    // Each point has the whole gate vector, before the picture.
    for (const g of ["G1", "G2", "G3", "G4", "G5", "G6"]) assert.match(p, new RegExp(`data-gate="${g}"`), g);
    assert.ok(p.indexOf('data-gates="true"') !== -1 && p.indexOf('data-gates="true"') < p.indexOf('data-picture="true"'));
    const cells = [...p.matchAll(/<div data-reading="(purity-current|purity-restart)">(.*?)<\/div>/g)];
    assert.equal(cells.length, 2, "both purity cells sit inside this point");
    purityCells += cells.length;
    // The cell is plain text: no chip, no tone class, no colour in or around it.
    for (const c of cells) assert.doesNotMatch(c[0], /an-chip|--ok|--bad|--warn|green|red|style=/);
    assert.match(p, /quantum picture \(how far this step moved the prompt\)/);
  }
  assert.equal(purityCells, 4);
  // Every purity reading in the page is inside a point that has gates: the count agrees.
  assert.equal([...html.matchAll(/data-reading="purity-/g)].length, purityCells);
  assert.equal([...html.matchAll(/data-gates="true"/g)].length, 2);
  assert.match(html, /22441\/215040/);
  assert.doesNotMatch(html, /NaN|undefined|\[object/);
});

test("trajectory: the QJSD cell says float; the template step is not called healthier", () => {
  const html = renderTrajectory(recordedTrajectory());
  assert.match(html, /QJSD to previous point \(float\)/);
  assert.match(html, /data-float="true"[^>]*>[^<]*0\.7924 bits <span[^>]*>float<\/span>/);
  assert.match(html, /not a repair step/);
  assert.doesNotMatch(html, /marked healthier by the gates/);
  assert.match(html, /exactly 18803\/165888/);
});

test("trajectory: a record whose point has no full gate vector is refused, not drawn", () => {
  const { validateTrajectory } = lib("validate");
  const t = recordedTrajectory();
  const broken = JSON.parse(JSON.stringify(t));
  broken.points[1].gates.pop();
  assert.equal(validateTrajectory(broken).ok, false);
  const html = renderTrajectory(broken);
  assert.match(html, /No purity trajectory is shown/);
  assert.doesNotMatch(html, /data-reading="purity-/);
  assert.doesNotMatch(html, /22441\/215040/);
  const noFloat = JSON.parse(JSON.stringify(t));
  noFloat.points[1].quantum_picture.qjsd_previous.label = "exact";
  assert.equal(validateTrajectory(noFloat).ok, false);
  const noHeading = JSON.parse(JSON.stringify(t));
  noHeading.points[0].quantum_picture.heading = "purity";
  assert.equal(validateTrajectory(noHeading).ok, false);
  assert.equal(validateTrajectory(null).ok, false);
  assert.equal(validateTrajectory({ schema: "x", points: [] }).ok, false);
});

test("trajectory: a repaired point marked healthier shows its gates and the verdict beside the purity", () => {
  const t = JSON.parse(JSON.stringify(recordedTrajectory()));
  t.points[1].kind = "repair";
  t.points[1].verdict = { status: "healthier", healthier: true, blocked_by: [], reason: "the residual fell and no gate failed" };
  const html = renderTrajectory(t);
  assert.match(html, /marked healthier by the gates/);
  // Still no lone purity: every purity cell sits after a gate vector in the same <li>.
  for (const li of html.split('<li class="wb-card"').slice(1)) {
    if (li.includes("data-reading=\"purity-")) assert.ok(li.indexOf('data-gates="true"') !== -1);
  }
});

test("trajectory: no source file renders a purity outside the trajectory component", () => {
  const files = ["components/workbench/QuantumView.tsx", "components/workbench/RunView.tsx", "components/workbench/RecordedDemo.tsx", "components/workbench/Workbench.tsx", "components/workbench/RawFiles.tsx"];
  const trajectorySource = readFileSync(path.join(root, "components/workbench/TrajectoryView.tsx"), "utf8");
  // The trajectory component never puts a purity inside a Chip or a toned element.
  assert.doesNotMatch(trajectorySource, /<Chip[^>]*>[^<]*purity/i);
  assert.doesNotMatch(trajectorySource, /tone=\{[^}]*purity/i);
  for (const f of files) {
    const src = readFileSync(path.join(root, f), "utf8");
    assert.doesNotMatch(src, /purity_current|purity_restart/, `${f} must not read a purity directly`);
  }
});

// ---------- clause-slot topology: plain readings, never a verdict ----------

function recordedTopology() {
  return JSON.parse(JSON.stringify(recordedTrajectory().points[0].topology));
}

test("topology: the recorded seed carries beta0 5, beta1 0 and a zero sign class", () => {
  const top = recordedTopology();
  assert.equal(top.schema, "omega.pfp.workbench-clause-topology.v1");
  assert.equal(top.status, "OBSERVED");
  assert.equal(top.betti.b0, 5);
  assert.equal(top.betti.b1, 0);
  assert.equal(top.signed.class, "zero");
  assert.equal(top.signed.evidence_status, "prompt_only");
  assert.deepEqual(top.components, [["c0"], ["c1"], ["c2"], ["c3"], ["c4"]]);
  const { validateTopology } = lib("validate");
  assert.equal(validateTopology(top).ok, true);
  assert.equal(validateTopology(top).status, "OBSERVED");
});

test("topology: drawn as plain readings inside the point, with the heuristic named and no verdict", () => {
  const html = renderTrajectory(recordedTrajectory());
  assert.equal([...html.matchAll(/data-topology="observed"/g)].length, 2);
  const p0 = html.split('<li class="wb-card"')[1];
  assert.match(p0, /Clause-slot topology: 5 groups of clauses, 0 independent loops, sign class zero/);
  assert.match(p0, /data-reading="topology-b0"/);
  assert.match(p0, /data-reading="topology-b1"/);
  assert.match(p0, /data-reading="topology-class"/);
  assert.match(p0, /word heuristic \(prompt_only\)/);
  assert.match(p0, /carry no verdict/);
  // After the gates, never coloured, no chip.
  assert.ok(p0.indexOf('data-gates="true"') < p0.indexOf('data-topology="observed"'));
  const block = p0.slice(p0.indexOf('data-topology="observed"'));
  assert.doesNotMatch(block.slice(0, block.indexOf("</details>")), /an-chip|--ok|--bad|--warn|green|red|style=/);
  assert.doesNotMatch(html, /NaN|undefined|\[object/);
  // The verdicts are the ones the gates gave.
  assert.match(html, /first point/);
  assert.match(html, /not a repair step/);
});

test("topology: a frustrated reading shows its loop; the verdict is untouched by it", () => {
  const t = JSON.parse(JSON.stringify(recordedTrajectory()));
  const top = t.points[0].topology;
  top.signed.class = "nonzero";
  top.signed.frustrated = true;
  top.signed.loop = ["c0", "c1", "c2"];
  const html = renderTrajectory(t);
  assert.match(html, /sign class nonzero/);
  assert.match(html, /A loop of clauses that cannot all be obeyed: c0 → c1 → c2/);
  const base = renderTrajectory(recordedTrajectory());
  const verdicts = (h) => [...h.matchAll(/marked healthier by the gates|not marked healthier|not a repair step|first point/g)].map((m) => m[0]);
  assert.deepEqual(verdicts(html), verdicts(base));
});

test("topology: a malformed block is refused, not drawn, and the rest of the point still is", () => {
  const { validateTopology } = lib("validate");
  const cases = [
    (t) => { t.betti.b0 = 4; }, // components no longer add up to beta0
    (t) => { t.betti.b1 = 1.5; },
    (t) => { t.betti.b1 = -1; },
    (t) => { delete t.betti; },
    (t) => { t.schema = "x"; },
    (t) => { t.status = "MAYBE"; },
    (t) => { t.verdict = "healthier"; },
    (t) => { t.healthier = true; },
    (t) => { t.signed.frustrated = true; }, // flag disagrees with class
    (t) => { t.signed.class = "nonzero"; t.signed.frustrated = true; t.signed.loop = null; },
    (t) => { t.signed.loop = ["c0", "c1", "c2"]; }, // a loop on a consistent reading
    (t) => { t.signed.evidence_status = "host_checked"; },
    (t) => { delete t.no_verdict; },
    (t) => { t.components = [["c0"], []]; },
  ];
  for (const [i, mutate] of cases.entries()) {
    const top = recordedTopology();
    mutate(top);
    assert.equal(validateTopology(top).ok, false, `case ${i}`);
    const traj = JSON.parse(JSON.stringify(recordedTrajectory()));
    traj.points[0].topology = top;
    const html = renderTrajectory(traj);
    assert.match(html, /No clause-slot topology is shown for this point/, `case ${i}`);
    assert.doesNotMatch(html.split('<li class="wb-card"')[1], /data-topology="observed"/, `case ${i}`);
    assert.match(html, /22441\/215040/, "the gate vector and picture are still drawn");
  }
  assert.equal(validateTopology(null).ok, false);
  assert.equal(validateTopology([]).ok, false);
  // A point from an older record with no topology draws none and no notice.
  const old = JSON.parse(JSON.stringify(recordedTrajectory()));
  for (const p of old.points) delete p.topology;
  const html = renderTrajectory(old);
  assert.doesNotMatch(html, /data-topology|No clause-slot topology/);
  // Not-read states carry no readings.
  const none = { schema: "omega.pfp.workbench-clause-topology.v1", status: "NO_CLAUSES", display: "no clauses", no_verdict: "x" };
  assert.equal(validateTopology(none).ok, true);
  assert.equal(validateTopology(none).status, "NO_CLAUSES");
  assert.equal(validateTopology({ ...none, betti: {} }).ok, false);
});
