import type { CheckRow } from "./types";

// Status chips use the design system's an-chip--ok/warn/bad/mute (gate_a_baseline §6.3).
export type Tone = "ok" | "warn" | "bad" | "mute";

export type Summary = {
  text: string;
  tone: Tone;
  allAccepted: boolean;
  counts: { total: number; accepted: number; rejected: number; notMeasured: number; other: number };
  rejected: string[];
  notMeasured: string[];
  other: string[];
};

// One sentence about the host checks. "All N host checks passed" appears only
// when N > 0 and every check is Accepted; one Rejected, NotMeasured or
// unrecognised verdict means the sentence names those checks instead.
export function summarizeChecks(checks: CheckRow[] | null | undefined): Summary {
  const rows = Array.isArray(checks) ? checks : [];
  const rejected: string[] = [];
  const notMeasured: string[] = [];
  const other: string[] = [];
  let accepted = 0;
  for (const c of rows) {
    const id = typeof c?.check_id === "string" && c.check_id !== "" ? c.check_id : "unnamed check";
    if (c?.verdict === "Accepted") accepted++;
    else if (c?.verdict === "Rejected") rejected.push(id);
    else if (c?.verdict === "NotMeasured") notMeasured.push(id);
    else other.push(id);
  }
  const total = rows.length;
  const counts = { total, accepted, rejected: rejected.length, notMeasured: notMeasured.length, other: other.length };
  if (total === 0) {
    return { text: "No host checks have run.", tone: "mute", allAccepted: false, counts, rejected, notMeasured, other };
  }
  if (accepted === total) {
    return { text: `All ${total} host checks passed.`, tone: "ok", allAccepted: true, counts, rejected, notMeasured, other };
  }
  const parts: string[] = [];
  if (rejected.length) parts.push(`${rejected.length} of ${total} host ${rejected.length === 1 ? "check" : "checks"} failed (${rejected.join(", ")})`);
  if (notMeasured.length) parts.push(`${notMeasured.length} not run (${notMeasured.join(", ")})`);
  if (other.length) parts.push(`${other.length} with an unrecognised verdict (${other.join(", ")})`);
  parts.push(`${accepted} accepted`);
  const tone: Tone = rejected.length ? "bad" : "warn";
  return { text: `${parts.join("; ")}.`, tone, allAccepted: false, counts, rejected, notMeasured, other };
}

export function chipForVerdict(verdict: string): { tone: Tone; label: string } {
  if (verdict === "Accepted") return { tone: "ok", label: "Accepted" };
  if (verdict === "Rejected") return { tone: "bad", label: "Rejected" };
  if (verdict === "NotMeasured") return { tone: "warn", label: "Not run" };
  return { tone: "mute", label: verdict || "Unknown" };
}

export function chipForEvaluator(kind: string | undefined): { tone: Tone; label: string } {
  switch (kind) {
    case "executable":
      return { tone: "ok", label: "host executable check" };
    case "parser":
      return { tone: "ok", label: "host parser" };
    case "schema":
      return { tone: "ok", label: "host schema check" };
    case "model":
      return { tone: "warn", label: "model (a proposal, not proof)" };
    case "human":
      return { tone: "warn", label: "human" };
    case "unavailable":
      return { tone: "mute", label: "no checker available" };
    default:
      return { tone: "mute", label: kind || "unknown evaluator" };
  }
}

export type TerminalView = { tone: Tone; label: string; explanation: string };

const TERMINAL_TEXT: Record<string, string> = {
  Verified: "Every host check listed below accepted the reply. That covers only those checks, not whether the answer is right in general.",
  VerifiedWithResiduals: "The host checks that ran accepted the reply, and some items remain unresolved or unchecked.",
  NeedsExternalOracle: "The reply needs information the host cannot supply.",
  OpenObstruction: "At least one host check rejected the reply.",
  BlockedByEvidence: "The reply could not be tied to this run, or the evidence was not usable.",
  InfrastructureFailure: "The provider or the engine failed before a usable reply.",
  BudgetExhausted: "The call budget for this run or this account is used up.",
};

const DETAIL_TEXT: Record<string, string> = {
  PFP_OUTCOME_UNKNOWN: "Outcome unknown: the request had already been sent when the connection failed, so it may have been served and counted. It is not retried automatically.",
  PFP_REPLY_BINDING_MISMATCH: "The reply carries a different task id or input digest than this run, so it is not accepted even if the prose looks right.",
  PFP_REPLY_INVALID: "The reply did not parse or did not match the response contract.",
  VerifierDisabled: "A checker this task needs was not available, so its checks were not run.",
  RUN_CANCELLED: "This run was cancelled. Usage already incurred stays recorded.",
};

// Chip for a terminal. A claimed Verified is downgraded when the check list
// itself is not all Accepted: the list is what the host actually computed.
export function terminalView(
  terminal: string | null | undefined,
  detailCode: string | null | undefined,
  summary?: Summary,
  cancelled = false,
): TerminalView {
  if (cancelled || detailCode === "RUN_CANCELLED") {
    return { tone: "mute", label: "Cancelled", explanation: DETAIL_TEXT.RUN_CANCELLED };
  }
  if (detailCode === "PFP_OUTCOME_UNKNOWN") {
    return { tone: "mute", label: "Outcome unknown", explanation: DETAIL_TEXT.PFP_OUTCOME_UNKNOWN };
  }
  if (!terminal) {
    return { tone: "mute", label: "Not checked yet", explanation: "No reply has been checked for this run." };
  }
  if (terminal === "Verified" && summary && !summary.allAccepted) {
    return {
      tone: summary.tone === "bad" ? "bad" : "warn",
      label: "Not verified",
      explanation: "The engine named this run Verified, but its own check list is not all Accepted, so the list is shown as the result.",
    };
  }
  const extra = detailCode && DETAIL_TEXT[detailCode] ? ` ${DETAIL_TEXT[detailCode]}` : "";
  const base = TERMINAL_TEXT[terminal] ?? "Terminal outcome reported by the engine.";
  switch (terminal) {
    case "Verified":
      return { tone: "ok", label: "Host checks accepted", explanation: base + extra };
    case "VerifiedWithResiduals":
    case "NeedsExternalOracle":
      return { tone: "warn", label: terminal === "NeedsExternalOracle" ? "Needs information" : "Accepted with residuals", explanation: base + extra };
    case "OpenObstruction":
      return { tone: "bad", label: "Failed a check", explanation: base + extra };
    case "BlockedByEvidence":
      return { tone: "bad", label: "Blocked by evidence", explanation: base + extra };
    case "InfrastructureFailure":
      return { tone: "bad", label: "Provider or engine failure", explanation: base + extra };
    case "BudgetExhausted":
      return { tone: "bad", label: "Budget used up", explanation: base + extra };
    default:
      return { tone: "mute", label: terminal, explanation: base + extra };
  }
}

export function chipForStage(status: string): { tone: Tone; label: string } {
  const s = (status || "").toLowerCase();
  if (["done", "ok", "complete", "completed", "passed", "prepared", "checked", "packaged"].includes(s)) return { tone: "ok", label: s === "ok" ? "done" : s };
  if (["failed", "refused", "error", "rejected"].includes(s)) return { tone: "bad", label: s };
  if (["running", "in_progress", "pending"].includes(s)) return { tone: "warn", label: s.replace("_", " ") };
  return { tone: "mute", label: s || "unknown" };
}

// Stages that were not run are omitted (build_spec §6).
export function runStages<T extends { id: string; status: string }>(stages: T[] | null | undefined): T[] {
  return (stages ?? []).filter((s) => !["skipped", "not_run", "not run", "omitted"].includes((s.status || "").toLowerCase()));
}

export function checkSummaryScope(checks: CheckRow[] | null | undefined): string {
  const ids = (checks ?? []).map((c) => c.check_id).filter(Boolean);
  return ids.length ? `Checked: ${ids.join(", ")}.` : "";
}
