// Pure view model over ContextOutcome JSON (UX-07). It reads, it does not
// decide: every field shown comes from the engine's outcome, prices go
// through the UX-01 exact parser, and anything the Rust type would refuse
// (an unknown field, a JSON number for a price, a non-canonical p/q) is
// refused here too, by name. Unknown is never shown as 0.
// AuthorityEffect: None.

import { formatRational, microUsd, parseNatural, parseRational, readCount } from "@/lib/exact";
import causeMap from "./cause_map.json";
import type { CensusWire, ContextOutcomeWire, OutcomeView, PriceView, ResidualCause, ViewRefusal, Viewed } from "./types";

const CAUSES = causeMap.causes as Record<ResidualCause, string>;

function refuse(code: string, detail: string): ViewRefusal {
  return { ok: false, code, detail };
}

function isObject(v: unknown): v is Record<string, unknown> {
  return v !== null && typeof v === "object" && !Array.isArray(v);
}

// serde deny_unknown_fields: exactly these keys.
function exactKeys(o: Record<string, unknown>, keys: string[], where: string): ViewRefusal | null {
  for (const k of Object.keys(o)) if (!keys.includes(k)) return refuse("UNKNOWN_FIELD", `${where}.${k}`);
  for (const k of keys) if (!(k in o)) return refuse("MISSING_FIELD", `${where}.${k}`);
  return null;
}

function strings(v: unknown, where: string): string[] | ViewRefusal {
  if (!Array.isArray(v) || !v.every((x) => typeof x === "string")) return refuse("WRONG_TYPE", `${where} must be a list of text`);
  return v as string[];
}

export function readPrice(v: unknown): Viewed<PriceView> {
  if (v === "unknown") return { ok: true, view: { known: false, text: "unknown" } };
  if (!isObject(v)) return refuse("BAD_PRICE", "a price is \"unknown\" or {unit, value}");
  const bad = exactKeys(v, ["unit", "value"], "price");
  if (bad) return bad;
  const { unit, value } = v;
  if (unit === "microusd") {
    const n = parseNatural(value);
    return n.ok ? { ok: true, view: { known: true, unit, text: microUsd(value as string) } } : refuse("BAD_PRICE", `microusd ${n.code}`);
  }
  if (unit === "work_units") {
    const n = parseNatural(value);
    return n.ok ? { ok: true, view: { known: true, unit, text: `${n.value} work units` } } : refuse("BAD_PRICE", `work_units ${n.code}`);
  }
  if (unit === "instrument_cost") {
    const r = parseRational(value);
    return r.ok ? { ok: true, view: { known: true, unit, text: `${formatRational(r.value)} (instrument cost scale)` } } : refuse("BAD_PRICE", `instrument_cost ${r.code}`);
  }
  return refuse("BAD_PRICE", `unknown unit ${String(unit).slice(0, 40)}`);
}

export function readOutcome(raw: unknown): Viewed<OutcomeView> {
  if (!isObject(raw)) return refuse("WRONG_TYPE", "an outcome is a JSON object");
  const o = raw as Record<string, unknown>;
  switch (o.kind) {
    case "resolved": {
      const bad = exactKeys(o, ["kind", "result"], "outcome");
      if (bad) return bad;
      return { ok: true, view: { kind: "resolved", headline: "Resolved: a definite answer", result: o.result } };
    }
    case "refused": {
      const bad = exactKeys(o, ["kind", "code", "scope"], "outcome");
      if (bad) return bad;
      if (typeof o.code !== "string" || typeof o.scope !== "string") return refuse("WRONG_TYPE", "refused code and scope are text");
      return { ok: true, view: { kind: "refused", headline: `Refused: ${o.code}`, code: o.code, scope: o.scope } };
    }
    case "stopped": {
      const bad = exactKeys(o, ["kind", "by", "at_step"], "outcome");
      if (bad) return bad;
      const step = readCount(o.at_step);
      if (typeof o.by !== "string" || !step.ok || step.value < BigInt(0)) return refuse("WRONG_TYPE", "stopped by is text and at_step an exact natural");
      return { ok: true, view: { kind: "stopped", headline: `Stopped by ${o.by}`, by: o.by, atStep: step.value.toString() } };
    }
    case "residual": {
      const bad = exactKeys(o, ["kind", "residual"], "outcome");
      if (bad) return bad;
      if (!isObject(o.residual)) return refuse("WRONG_TYPE", "outcome.residual");
      const r = o.residual;
      const badR = exactKeys(r, ["cause", "scope_refused", "scope_not_refused", "price", "replay_ref", "would_change"], "residual");
      if (badR) return badR;
      if (typeof r.cause !== "string" || !(r.cause in CAUSES)) return refuse("UNKNOWN_CAUSE", `residual.cause ${String(r.cause).slice(0, 40)}`);
      const cause = r.cause as ResidualCause;
      const declined = strings(r.scope_refused, "residual.scope_refused");
      const established = strings(r.scope_not_refused, "residual.scope_not_refused");
      const wouldChange = strings(r.would_change, "residual.would_change");
      for (const x of [declined, established, wouldChange]) if (!Array.isArray(x)) return x;
      const price = readPrice(r.price);
      if (!price.ok) return price;
      if (r.replay_ref !== null && typeof r.replay_ref !== "string") return refuse("WRONG_TYPE", "residual.replay_ref is text or null");
      return {
        ok: true,
        view: {
          kind: "residual",
          headline: `No definite answer: ${CAUSES[cause]}`,
          cause,
          causeLabel: CAUSES[cause],
          established: established as string[],
          declined: declined as string[],
          price: price.view,
          replay: r.replay_ref === null ? "no execution record yet" : (r.replay_ref as string),
          wouldChange: wouldChange as string[],
        },
      };
    }
    default:
      return refuse("UNKNOWN_KIND", `outcome.kind ${String(o.kind).slice(0, 40)}`);
  }
}

// BS-06's balance identity, verbatim: open = eligible - selected - pruned.
// Every count is an exact natural; an unbalanced census is refused, never
// repaired, and a negative remainder is refused before comparison.
export function checkCensus(raw: unknown): Viewed<{ eligible: string; selected: string; pruned: string; open: string }> {
  if (!isObject(raw)) return refuse("WRONG_TYPE", "a census is a JSON object");
  const bad = exactKeys(raw, ["eligible", "selected", "pruned", "open"], "census");
  if (bad) return bad;
  const c = raw as CensusWire;
  const n: Record<string, bigint> = {};
  for (const k of ["eligible", "selected", "pruned", "open"] as const) {
    const v = readCount(c[k]);
    if (!v.ok || v.value < BigInt(0)) return refuse("CENSUS_NOT_EXACT", `census.${k} is not an exact natural`);
    n[k] = v.value;
  }
  const remainder = n.eligible - n.selected - n.pruned;
  if (remainder < BigInt(0)) return refuse("CENSUS_UNBALANCED", `selected + pruned exceeds eligible (${n.selected} + ${n.pruned} > ${n.eligible})`);
  if (remainder !== n.open) return refuse("CENSUS_UNBALANCED", `open = eligible - selected - pruned fails: ${n.open} != ${n.eligible} - ${n.selected} - ${n.pruned}`);
  return { ok: true, view: { eligible: n.eligible.toString(), selected: n.selected.toString(), pruned: n.pruned.toString(), open: n.open.toString() } };
}

export type { ContextOutcomeWire };
