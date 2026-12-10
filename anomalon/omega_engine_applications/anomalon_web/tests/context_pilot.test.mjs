// EXP-01: the observation-cost page over recorded fixtures. The recorded
// files come from the Rust recorder test; the evidence files are copies of
// the engine's own, pinned by digest. The page reads, never computes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { loadTs, root } from "./_load.mjs";
import { checkPinned } from "./_fixtures.mjs";

const plain = (x) => JSON.parse(JSON.stringify(x === undefined ? null : x));
const fx = (name) => JSON.parse(readFileSync(path.join(root, "lib/context/fixtures", name), "utf8"));
const { pilotView } = loadTs("lib/context/pilot.ts");

function evidence() {
  const pins = fx("manifest.json");
  return {
    manifest: fx("evidence_manifest.json"),
    codexPin: fx("codex_pin.json"),
    correspondence: fx("obl04_record.json"),
    manifestSha256: pins.files.find((f) => f.path === "evidence_manifest.json").sha256,
  };
}
const recorded = () => ({ solve: fx("recorded/solve_response.json"), verify: fx("recorded/verify_response.json"), report: fx("recorded/verifier_report.json") });
const section = (view, id) => view.sections.find((s) => s.id === id);
const row = (s, re) => s.rows.find((r) => re.test(r.label));

test("the fixtures are pinned: copies match the engine's files and the recorder's output", () => {
  const { manifest } = checkPinned("lib/context/fixtures");
  assert.deepEqual(manifest.files.map((f) => f.path).sort(), [
    "codex_pin.json", "evidence_manifest.json", "obl04_record.json",
    "recorded/seed.json", "recorded/solve_response.json", "recorded/verifier_report.json", "recorded/verify_response.json",
  ]);
  assert.match(manifest.recorder.test, /record_anomalon_web_pilot_fixtures$/);
});

test("the recorded run shows all six sections, plus chain and authority", () => {
  const view = plain(pilotView({ ...evidence(), ...recorded() }));
  assert.deepEqual(view.sections.map((s) => s.id), ["ran", "claims", "proved", "bounded", "assumed", "owed", "chain", "authority"]);
  for (const s of view.sections) assert.ok(s.rows.length > 0, `${s.id} is empty`);
  assert.deepEqual(view.warnings, []);

  const ran = section(view, "ran");
  assert.equal(row(ran, /^Solve: operation/).value, "observation-cost/solve");
  assert.equal(row(ran, /^Build evidence/).value, "BOUND");
  assert.match(row(ran, /^Execution record/).value, /^run-/);
  assert.equal(row(ran, /^Fixed-suite optimum/).value, "3/2", "prices render through the exact reader");
  assert.equal(row(ran, /^Adaptive optimum/).value, "3/2");
  assert.ok(ran.rows.some((r) => r.label === "Check code" && r.value === "VERIFIED"));

  assert.equal(row(section(view, "claims"), /^Claims/).value, "GEN-WDP-47");
  const proved = section(view, "proved");
  assert.equal(proved.rows.filter((r) => / Lean PASSED /.test(r.label)).length, 9);
  assert.match(proved.rows[0].value, /OmegaCodex\.PricedObservation\.cost_scale \[axioms: propext\]/);
  const bounded = section(view, "bounded");
  assert.equal(row(bounded, /^Family F:/).label, "Family F: 368464 of 368464 instances agree");
  assert.equal(row(bounded, /^Verifier replay/).value.split(":")[0], "AGREES");
  const assumed = section(view, "assumed");
  assert.deepEqual(assumed.rows.map((r) => r.label.split(" ")[0]), ["A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8"]);
  assert.equal(row(assumed, /^A7/).label, "A7 (not_checkable)");
  const owed = section(view, "owed");
  assert.ok(owed.rows.some((r) => r.value === "EXE-01 (execution record)"));
  assert.ok(owed.rows.some((r) => r.value === "NOT_IN_BUILD_MANIFEST"), "replay status is owed by the build manifest");
  const chain = section(view, "chain");
  assert.equal(row(chain, /^Chain against the retained pin/).value.split(":")[0], "COMPLETE");
  assert.equal(row(chain, /^This run: record_envelope/).value.split(":")[0], "VERIFIED");
  const authority = section(view, "authority");
  assert.ok(authority.rows.every((r) => r.tone !== "bad"));
  assert.match(row(authority, /^Ceiling/).value, /^TEST_ONLY/);
});

test("a live run without a verifier report says what is not verified", () => {
  const { solve, verify } = recorded();
  const view = plain(pilotView({ ...evidence(), solve, verify }));
  assert.match(row(section(view, "chain"), /^Chain against/).value, /^not verified/);
  assert.match(row(section(view, "bounded"), /^Replay of this run/).value, /^not verified offline/);
  assert.ok(section(view, "owed").rows.some((r) => /omega_context_verify/.test(r.value)));
});

test("missing record, unbound build, a different manifest and a non-None authority are shown, not hidden", () => {
  const solve = { ...recorded().solve, record_ref: null, evidence: { status: "UNBOUND", reason: "SIDECAR_MISSING" } };
  const view = plain(pilotView({ ...evidence(), solve }));
  assert.match(row(section(view, "ran"), /^Execution record/).value, /^none: /);
  assert.ok(section(view, "owed").rows.some((r) => r.label === "Build"));

  const other = { ...recorded().solve, evidence: { ...recorded().solve.evidence, manifest_sha256: "sha256:00" } };
  const v2 = plain(pilotView({ ...evidence(), solve: other }));
  assert.equal(v2.warnings.length, 1);
  assert.match(v2.warnings[0], /not the copy this page shows/);

  const claim = { ...recorded().solve, authority_effect: "Authorized" };
  assert.equal(row(section(plain(pilotView({ ...evidence(), solve: claim })), "authority"), /^Engine response/).tone, "bad");

  const floaty = { ...recorded().solve, outcome: { kind: "residual", residual: { cause: "compute", scope_refused: [], scope_not_refused: [], price: { unit: "microusd", value: 1.5 }, replay_ref: null, would_change: [] } } };
  assert.match(row(section(plain(pilotView({ ...evidence(), solve: floaty })), "ran"), /^Outcome/).value, /^refused to read: BAD_PRICE/);
});

test("the proxy forwards the exact bytes with the session user and refuses server-owned fields", async () => {
  const sent = [];
  const handler = loadTs("app/api/context/observation-cost/[op]/route.ts", {
    mocks: {
      "@clerk/nextjs/server": { auth: async () => ({ userId: "user_abc" }) },
      "@/lib/engine": {
        refusal: (status, code) => Response.json({ code }, { status }),
        forwardBytes: async (...args) => { sent.push(args); return Response.json({ ok: true }); },
      },
    },
  });
  const post = (op, body) => handler.POST(new Request(`http://x/api/context/observation-cost/${op}`, { method: "POST", body }), { params: Promise.resolve({ op }) });
  const raw = '{"instance": {"states": ["1"], "visible": ["v"], "query": ["a"], "instruments": [], "x": 1.0}}';
  assert.equal((await post("solve", raw)).status, 200);
  assert.equal(sent[0][0], "/v1/context/observation-cost/solve");
  assert.equal(sent[0][1], raw, "the body goes out byte for byte, so the engine's admission sees the float");
  assert.equal(sent[0][2].userId, "user_abc");
  assert.equal(sent[0][2].withKey, false);
  assert.equal((await post("solve", '{"instance": {}, "operator": "bob"}')).status, 400);
  assert.equal((await post("verify", '{"instance": {}, "authority_effect": "x"}')).status, 400);
  assert.equal((await post("delete", "{}")).status, 404);
  assert.equal(sent.length, 1);

  const anon = loadTs("app/api/context/observation-cost/[op]/route.ts", {
    mocks: { "@clerk/nextjs/server": { auth: async () => ({ userId: null }) }, "@/lib/engine": { refusal: (s, c) => Response.json({ c }, { status: s }), forwardBytes: async () => assert.fail("forwarded without a user") } },
  });
  assert.equal((await anon.POST(new Request("http://x", { method: "POST", body: raw }), { params: Promise.resolve({ op: "solve" }) })).status, 401);
});
