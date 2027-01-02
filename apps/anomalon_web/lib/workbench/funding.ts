// Which lane would fund a live call, and what the receipt says paid for it.
// Pure reading of what the engine returned on prepare (run.funding_lanes) and
// in the receipt (funding); nothing here decides anything. The engine decides
// who may use which lane, and a run without these fields (an older engine, a
// recorded example) reads as "unknown", never as available.

import { microUsd as exactMicroUsd } from "@/lib/exact";
import type { FundingLane, FundingRecord, Run } from "./types";

export const LANE_LABELS: Record<string, string> = {
  byok: "your own OpenRouter key",
  sponsor_free: "the site's sponsored free models",
  work_anthropic: "the site's Anthropic work lane",
  offline: "no model was called",
};

export function laneLabel(lane: string | null | undefined): string {
  if (!lane) return "unknown";
  return LANE_LABELS[lane] ?? lane;
}

export function findLane(run: Pick<Run, "funding_lanes"> | null | undefined, lane: string): FundingLane | null {
  const rows = run?.funding_lanes?.lanes;
  if (!Array.isArray(rows)) return null;
  return rows.find((l) => l && l.lane === lane) ?? null;
}

// The work lane is offered only when the engine's prepare response says this
// account may use it right now.
export function workLaneOffer(run: Pick<Run, "funding_lanes"> | null | undefined): { model: string | null } | null {
  const l = findLane(run, "work_anthropic");
  return l && l.available === true ? { model: typeof l.model === "string" ? l.model : null } : null;
}

// Whether the default (OpenRouter) call can be made: the engine named a default
// lane other than offline. With no lane information (an older engine), the
// engine's own granted mode is the whole answer, as before.
export function openRouterCallable(run: Pick<Run, "funding_lanes"> | null | undefined): boolean {
  const d = run?.funding_lanes?.default;
  if (typeof d !== "string") return true;
  return d === "byok" || d === "sponsor_free";
}

export type LaneView = { lane: string; label: string; available: boolean; why: string; isDefault: boolean };

// One row per lane for display. The reason text is the engine's own.
export function laneViews(run: Pick<Run, "funding_lanes"> | null | undefined): LaneView[] {
  const fl = run?.funding_lanes;
  if (!fl || !Array.isArray(fl.lanes)) return [];
  return fl.lanes
    .filter((l): l is FundingLane => !!l && typeof l.lane === "string")
    .map((l) => ({
      lane: l.lane,
      label: laneLabel(l.lane),
      available: l.available === true,
      why: typeof l.reason === "string" ? l.reason : typeof l.reason_code === "string" ? l.reason_code : "",
      isDefault: fl.default === l.lane,
    }));
}

export function defaultLaneSentence(run: Pick<Run, "funding_lanes"> | null | undefined): string {
  const d = run?.funding_lanes?.default;
  if (typeof d !== "string") return "The engine did not say which lane would pay for a live call.";
  if (d === "offline") return "No lane can pay for a live call on this account right now; offline preparation still works.";
  return `A live call would be paid by ${laneLabel(d)}.`;
}

// One line for the receipt: the lane that paid and who served the call.
export function fundingLine(f: FundingRecord | null | undefined): string {
  if (!f || !f.lane) return "No funding record.";
  if (f.lane === "offline" || !f.provider) return "No model was called, so nothing was funded.";
  const served = f.served_by ?? f.requested_model ?? "an unnamed model";
  return `Paid by ${laneLabel(f.lane)}; served by ${f.provider}, ${served}.`;
}

// Integer micro-USD as dollars to six places, with no floating point. Integer
// text of any length renders exactly; a missing or non-integer value is
// "unknown", never $0 (UX-01, lib/exact.ts).
export function microUsd(n: number | string | null | undefined): string {
  return exactMicroUsd(n);
}
