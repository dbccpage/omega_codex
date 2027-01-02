// The observation-cost pilot page as a pure reading (EXP-01). For one seed
// it answers the six destination questions (foundation_design.md): what ran,
// which mathematical claims it used, what was proved, what was checked only
// within a finite bound, what was assumed, and what is still owed. It adds
// chain and head-pin verification and the authority chain (C41).
//
// Every row is copied from a source: the engine's response, the offline
// verifier's report, and the pilot's evidence manifest, Codex pin and OBL-04
// correspondence record (copied byte for byte into lib/context/fixtures).
// Nothing is recomputed: digests are compared as recorded text, numbers go
// through the exact reader, and a missing source is shown as missing, never
// filled in. The page adds no evidence. AuthorityEffect: None.

import { exactText } from "@/lib/exact";
import { readOutcome } from "@/lib/solve/residual";

export type Row = { label: string; value: string; tone?: "ok" | "warn" | "bad" | "mute" };
export type Section = { id: string; title: string; source: string; rows: Row[] };
export type PilotView = { sections: Section[]; warnings: string[] };

type Obj = Record<string, unknown>;
const obj = (v: unknown): Obj => (v !== null && typeof v === "object" && !Array.isArray(v) ? (v as Obj) : {});
const arr = (v: unknown): unknown[] => (Array.isArray(v) ? v : []);
const str = (v: unknown, missing = "not reported"): string => (typeof v === "string" && v !== "" ? v : missing);

export type PilotInputs = {
  solve: unknown;
  verify?: unknown;
  report?: unknown;
  manifest: unknown;
  codexPin: unknown;
  correspondence: unknown;
  // The SHA-256 of the evidence manifest copy this page shows, from
  // lib/context/fixtures/manifest.json (computed when it was copied).
  manifestSha256: string;
};

const OK_STATUSES = new Set(["PASSED", "RESOLVED", "VERIFIED", "COMPLETE", "PRESENT", "MATCH", "RETAINED", "AGREES", "COPIED", "BOUND"]);
const tone = (status: string): Row["tone"] => (OK_STATUSES.has(status) ? "ok" : status === "not reported" ? "mute" : "warn");

function outcomeRows(response: Obj): Row[] {
  const viewed = readOutcome(response.outcome);
  if (!viewed.ok) return [{ label: "Outcome", value: `refused to read: ${viewed.code} ${viewed.detail}`, tone: "bad" }];
  const v = viewed.view;
  const rows: Row[] = [{ label: "Outcome", value: v.headline, tone: v.kind === "resolved" ? "ok" : "warn" }];
  if (v.kind === "resolved") {
    const r = obj(v.result);
    rows.push({ label: "Result status", value: str(r.status) });
    if (r.fixed_value !== undefined) rows.push({ label: "Fixed-suite optimum", value: exactText(r.fixed_value) });
    if (r.adaptive_value !== undefined) rows.push({ label: "Adaptive optimum", value: exactText(r.adaptive_value) });
    if (r.witness_pair !== undefined) rows.push({ label: "Witness pair (no instrument separates)", value: arr(r.witness_pair).map((x) => str(x)).join(", ") });
    if (r.code !== undefined) rows.push({ label: "Check code", value: str(r.code) });
    if (r.detail !== undefined) rows.push({ label: "Check detail", value: str(r.detail) });
  }
  if (v.kind === "refused") rows.push({ label: "Refused scope", value: v.scope });
  if (v.kind === "residual") {
    rows.push({ label: "Cause", value: v.causeLabel }, { label: "Price", value: v.price.text }, { label: "Would change the answer", value: v.wouldChange.join("; ") || "none named" });
  }
  return rows;
}

function ranSection(name: string, response: Obj): Row[] {
  const limits = obj(obj(response.accepted_limits).work_units);
  const evidence = obj(response.evidence);
  const record = obj(response.record_ref);
  const log = obj(record.log);
  const rows: Row[] = [
    { label: `${name}: operation`, value: str(response.operation) },
    { label: "Operator (host-derived digest)", value: str(response.operator) },
    { label: "Input bytes sha256", value: str(response.input_sha256) },
    { label: "Instance sha256", value: `${str(response.instance_sha256)} (${str(response.instance_canon)})` },
    { label: "Declared work units", value: `${exactText(limits.declared)}; cap ${limits.max === null ? "none set by the caller" : exactText(limits.max)}` },
    { label: "Build evidence", value: str(evidence.status), tone: tone(str(evidence.status)) },
  ];
  if (evidence.status === "BOUND") {
    rows.push(
      { label: "Executable sha256", value: str(evidence.executable_sha256) },
      { label: "Attestation sha256", value: str(evidence.attestation_sha256) },
    );
  } else if (evidence.reason !== undefined) {
    rows.push({ label: "Unbound reason", value: str(evidence.reason), tone: "warn" });
  }
  rows.push(
    response.record_ref === null || response.record_ref === undefined
      ? { label: "Execution record", value: "none: this engine is not keeping records, so the run cannot be replayed", tone: "warn" }
      : { label: "Execution record", value: `${str(record.run_id)}, custody ${str(record.record_custody)}, log ${str(log.run)} segment ${exactText(log.segment)} length ${exactText(log.len)}` },
  );
  return [...rows, ...outcomeRows(response)];
}

function recordReport(report: Obj, runId: unknown): Obj | null {
  if (typeof runId !== "string") return null;
  const r = arr(report.records).find((x) => obj(x).run_id === runId);
  return r === undefined ? null : obj(r);
}

export function pilotView(inputs: PilotInputs): PilotView {
  const solve = obj(inputs.solve);
  const verify = inputs.verify === undefined ? null : obj(inputs.verify);
  const report = inputs.report === undefined ? null : obj(inputs.report);
  const manifest = obj(inputs.manifest);
  const pin = obj(inputs.codexPin);
  const corr = obj(inputs.correspondence);
  const obligations = arr(manifest.obligations).map(obj);
  const warnings: string[] = [];

  // 1. What ran.
  const ran = ranSection("Solve", solve);
  if (verify) ran.push(...ranSection("Verify", verify));

  // 2. Which mathematical claims it used.
  const codex = obj(pin.codex);
  const claims: Row[] = [
    { label: "Claims", value: arr(codex.claims).map((c) => str(c)).join(", ") || "none named" },
    { label: "Codex repository and commit", value: `${str(codex.repository)} at ${str(codex.commit)}` },
    { label: "Classification", value: str(codex.classification) },
    { label: "Scope", value: str(pin.scope) },
    ...arr(obj(manifest.codex).files).map(obj).map((f) => ({ label: `Pinned file ${str(f.path)}`, value: `${str(f.role, "")} (git blob ${str(f.git_blob)})` })),
  ];

  // 3. What was proved.
  const proved: Row[] = obligations.map((o) => {
    const lean = obj(o.lean);
    const theorems = arr(lean.theorems).map(obj).map((t) => `${str(t.theorem)} [axioms: ${arr(t.axioms).map((a) => str(a)).join(", ") || "none"}]`);
    const status = str(lean.status);
    return { label: `${str(o.id)}: Lean ${status} (module ${str(lean.module)})`, value: theorems.join("; ") || "no theorem named", tone: tone(status) };
  });
  proved.push({ label: "What this means", value: "each theorem elaborates with the named statement digest and axioms in the manifest; it proves the Lean model, and the Rust code is tied to that model only through the bounded correspondence below", tone: "mute" });

  // 4. What was checked only within a finite bound.
  const declared = obj(corr.families_declared);
  const bounded: Row[] = arr(corr.families).map(obj).map((f) => ({
    label: `Family ${str(f.family)}: ${exactText(f.agree)} of ${exactText(f.instances)} instances agree`,
    value: str(declared[str(f.family)]),
    tone: f.agree === f.instances ? "ok" : "bad",
  }));
  bounded.push(
    { label: "Correspondence result", value: `${str(corr.result)}; disagreeing instances ${exactText(corr.disagreeing_instances)}`, tone: tone(str(corr.result)) },
    { label: "Claim limits", value: str(corr.claim_limits), tone: "mute" },
  );
  const solveRecord = report ? recordReport(report, obj(solve.record_ref).run_id) : null;
  if (!report) {
    bounded.push({ label: "Replay of this run", value: "not verified offline: no verifier report for this run", tone: "warn" });
  } else if (!solveRecord) {
    bounded.push({ label: "Replay of this run", value: "the verifier report does not contain this run", tone: "bad" });
  } else {
    const axes = obj(solveRecord.axes);
    for (const name of ["replay", "answer_validation", "replay_material"]) {
      const a = obj(axes[name]);
      bounded.push({ label: `Verifier ${name} (${str(report.mode)})`, value: `${str(a.status)}: ${str(a.scope, "")}`, tone: tone(str(a.status)) });
    }
  }

  // 5. What was assumed.
  const assumed: Row[] = arr(pin.assumptions).map(obj).map((a) => ({
    label: `${str(a.id)} (${str(a.status)})`,
    value: `${str(a.statement)}${typeof a.test === "string" ? `; checked by ${a.test}` : ""}${typeof a.note === "string" ? `; ${a.note}` : ""}`,
    tone: a.status === "checked" ? "ok" : "warn",
  }));

  // 6. What remains owed.
  const owed: Row[] = [];
  for (const o of obligations) {
    for (const item of arr(o.owed)) owed.push({ label: `${str(o.id)} owes`, value: str(item), tone: "warn" });
    for (const [axis, status] of Object.entries(obj(o.statuses))) {
      if (!OK_STATUSES.has(str(status))) owed.push({ label: `${str(o.id)} ${axis}`, value: str(status), tone: "warn" });
    }
  }
  const evidence = obj(solve.evidence);
  if (evidence.status !== "BOUND") owed.push({ label: "Build", value: "the engine binary is not bound to an attestation", tone: "warn" });
  else if (evidence.manifest_sha256 !== `sha256:${inputs.manifestSha256}`) {
    const w = `the engine was built against evidence manifest ${str(evidence.manifest_sha256)}, not the copy this page shows (sha256:${inputs.manifestSha256})`;
    owed.push({ label: "Manifest", value: w, tone: "bad" });
    warnings.push(w);
  }
  if (solve.record_ref === null || solve.record_ref === undefined) owed.push({ label: "Record", value: "no execution record, so no replay", tone: "warn" });
  if (!report) owed.push({ label: "Offline verification", value: "run omega_context_verify over the record bundle with the retained head pin", tone: "warn" });
  if (owed.length === 0) owed.push({ label: "Owed", value: "nothing is listed as owed by these sources; that is not a proof that nothing is owed", tone: "mute" });

  // Chain and head pin.
  const chain: Row[] = [];
  const log = obj(obj(solve.record_ref).log);
  chain.push({ label: "Head the engine returned (second holder)", value: str(log.head) });
  if (!report) {
    chain.push({ label: "Chain against the retained pin", value: "not verified: no verifier report", tone: "warn" });
  } else {
    const c = obj(report.chain);
    chain.push({ label: "Chain against the retained pin", value: `${str(c.status)}: ${str(c.scope, "")}`, tone: tone(str(c.status)) });
    if (solveRecord) {
      for (const name of ["chain_membership", "record_envelope", "attestation", "manifest"]) {
        const a = obj(obj(solveRecord.axes)[name]);
        chain.push({ label: `This run: ${name}`, value: `${str(a.status)}: ${str(a.scope, "")}`, tone: tone(str(a.status)) });
      }
    }
    chain.push({ label: "Report tally", value: `${exactText(report.failed)} failed, ${exactText(report.incomplete)} incomplete` , tone: report.failed === 0 && report.incomplete === 0 ? "ok" : "warn" });
  }

  // Authority chain.
  const certificate = obj(obj(obj(solve.outcome).result).certificate);
  const verifier = report ? obj(report.verifier) : null;
  const authority: Row[] = [
    { label: "Engine response", value: `AuthorityEffect ${str(solve.authority_effect)}` },
    ...(certificate.authority_effect !== undefined ? [{ label: "Certificate", value: `AuthorityEffect ${str(certificate.authority_effect)}` }] : []),
    ...(verify ? [{ label: "Verify response", value: `AuthorityEffect ${str(verify.authority_effect)}` }] : []),
    { label: "Evidence manifest", value: `AuthorityEffect ${str(manifest.authority_effect)}` },
    { label: "Codex pin", value: `AuthorityEffect ${str(pin.authority_effect)}` },
    { label: "Correspondence record", value: `AuthorityEffect ${str(corr.authority_effect)}` },
    ...(report ? [{ label: "Verifier report", value: `AuthorityEffect ${str(report.authority_effect)}; by ${str(verifier?.name)} ${str(verifier?.version)} (${str(verifier?.executable_sha256)})` }] : []),
    { label: "Ceiling", value: "TEST_ONLY: machine results never exceed it (D7)", tone: "mute" },
    { label: "Authorization", value: "the owner's merge, outside this site; an answer here is not a permit", tone: "mute" },
  ];
  for (const r of authority) if (/AuthorityEffect (?!None$)/.test(r.value.split(";")[0])) r.tone = "bad";

  return {
    warnings,
    sections: [
      { id: "ran", title: "What ran", source: "engine response (execution record reference and build evidence)", rows: ran },
      { id: "claims", title: "Which mathematical claims it used", source: "Codex pin (OBL-01) and evidence manifest", rows: claims },
      { id: "proved", title: "What was proved", source: "evidence manifest, Lean status per obligation (OBL-03, EC-16b, EC-16c)", rows: proved },
      { id: "bounded", title: "What was checked only within a finite bound", source: "OBL-04 correspondence record and the verifier's replay verdicts (RPL-01)", rows: bounded },
      { id: "assumed", title: "What was assumed", source: "Codex pin assumptions A1 to A8 (OBL-01)", rows: assumed },
      { id: "owed", title: "What is still owed", source: "evidence manifest owed items and non-passing statuses, plus missing record or report", rows: owed },
      { id: "chain", title: "Chain and head-pin verification", source: "verifier report (RPL-01) against the head pin kept outside the bundle", rows: chain },
      { id: "authority", title: "Authority chain", source: "authority_effect of every source, the D7 ceiling and who authorizes", rows: authority },
    ],
  };
}
