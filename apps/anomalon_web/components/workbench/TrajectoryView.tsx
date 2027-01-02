"use client";

import type { ReactNode } from "react";
import { Chip, Note } from "./ui";
import { text } from "@/lib/workbench/format";
import { asRec, exactParts } from "@/lib/workbench/quantum";
import type { Rec } from "@/lib/workbench/quantum";
import type { Tone } from "@/lib/workbench/summary";
import { TRAJECTORY_HEADING, validateTopology, validateTrajectory } from "@/lib/workbench/validate";

// The purity trajectory: seed, template and each repair, with the gate vector
// G1 to G6 that decides "healthier". The quantum picture (purity, overlap,
// HS squared, QJSD) is drawn only inside the same point as its gate vector,
// under its own heading, and never coloured: a purity is not good or bad. The
// QJSD cell is a floating-point diagnostic and says "float".

const GATE_TONE: Record<string, Tone> = { PASS: "ok", FAIL: "bad", NOT_MEASURED: "mute", BASELINE: "mute" };
const VERDICT_TONE: Record<string, Tone> = { healthier: "ok", not_healthier: "warn", not_a_repair: "mute", start: "mute" };
const VERDICT_TEXT: Record<string, string> = {
  healthier: "marked healthier by the gates",
  not_healthier: "not marked healthier",
  not_a_repair: "not a repair step",
  start: "first point",
};

function GateVector({ gates }: { gates: Rec[] }) {
  return (
    <div data-gates="true" role="group" aria-label="Gate vector G1 to G6, which decides whether the step is healthier">
      <ul className="wb-list">
        {gates.map((g) => (
          <li key={text(g.id)} data-gate={text(g.id)} data-status={text(g.status)}>
            <strong>{text(g.id)} {text(g.name)}</strong> <Chip tone={GATE_TONE[text(g.status)] ?? "mute"}>{text(g.status).replace("_", " ").toLowerCase()}</Chip>{" "}
            <span>{text(g.measure)}</span>
            {g.detail ? <span className="an-muted wb-small"> ({text(g.detail)})</span> : null}
          </li>
        ))}
      </ul>
    </div>
  );
}

// A plain cell: no tone, no colour, no verdict.
function Cell({ kind, name, children }: { kind: string; name: string; children: ReactNode }) {
  return (
    <div data-reading={kind}>
      <small>{name}</small>
      <strong>{children}</strong>
    </div>
  );
}

function ExactCell({ v }: { v: unknown }) {
  const o = asRec(v);
  if (o && typeof o.display === "string") return <span>{o.display}</span>;
  const e = exactParts(v);
  if (!e) return <span>—</span>;
  return (
    <span>
      {e.decimal ? `≈ ${e.decimal}` : e.exact} <span className="an-muted an-mono wb-small wb-wrap">exactly {e.exact}</span>
    </span>
  );
}

function Picture({ q }: { q: Rec }) {
  const qjsd = asRec(q.qjsd_previous);
  return (
    <section aria-label={TRAJECTORY_HEADING} data-picture="true">
      <h5>{TRAJECTORY_HEADING}</h5>
      <dl className="an-kv wb-values">
        <Cell kind="purity-current" name="purity, current carrier"><ExactCell v={q.purity_current} /></Cell>
        <Cell kind="purity-restart" name="purity, clause-restart carrier"><ExactCell v={q.purity_restart} /></Cell>
        <Cell kind="distinct-content" name="distinct content (1 / purity, restart carrier)"><ExactCell v={q.distinct_content} /></Cell>
        {q.overlap_previous ? <Cell kind="overlap" name="overlap with previous point"><ExactCell v={q.overlap_previous} /></Cell> : null}
        {q.hs_distance_squared_previous ? <Cell kind="hs2" name="HS² to previous point"><ExactCell v={q.hs_distance_squared_previous} /></Cell> : null}
        {qjsd ? (
          <Cell kind="qjsd" name="QJSD to previous point (float)">
            <span data-float="true">
              {text(qjsd.text ?? "—")} bits <Chip tone="mute" title="floating-point diagnostic (f64), not a certified value">float</Chip>
            </span>
          </Cell>
        ) : null}
      </dl>
      <p className="an-muted wb-small">{text(q.no_verdict)}</p>
    </section>
  );
}

function Clauses({ c }: { c: Rec }) {
  const dup = asRec(c.duplicates);
  const table = asRec(c.table);
  if (c.status === "NO_CLAUSES") return <p className="an-muted wb-small">{text(c.display)}</p>;
  const pairs = Array.isArray(table?.pairs) ? table.pairs : [];
  return (
    <details>
      <summary>
        Clauses ({text(c.clause_count)}, from {text(c.clause_source).replace("_", " ")}), duplicate-clause pairs {text(dup?.pairs)}
      </summary>
      {dup ? <p className="an-muted wb-small">{text(dup.witness)}</p> : null}
      {table?.status === "WITHHELD" ? (
        <p className="an-muted wb-small">{text(table.reason)}</p>
      ) : (
        <div className="wb-scroll">
        <table className="wb-table" aria-label="Per-clause overlap with the other clauses (exact)">
          <thead>
            <tr>
              <th>clause a</th>
              <th>clause b</th>
              <th>overlap</th>
              <th>HS²</th>
            </tr>
          </thead>
          <tbody>
            {pairs.map((p, i) => {
              const r = asRec(p);
              return (
                <tr key={i}>
                  <td>{text(r?.a)}</td>
                  <td>{text(r?.b)}</td>
                  <td>{exactParts(r?.overlap)?.decimal ?? "—"}</td>
                  <td>{exactParts(r?.hs_distance_squared)?.decimal ?? "—"}</td>
                </tr>
              );
            })}
          </tbody>
        </table>
        </div>
      )}
    </details>
  );
}

// The clause-slot topology: plain readings (components, loops, the sign class),
// never coloured and never a verdict. Polarity is a word heuristic and says so.
function Topology({ topology }: { topology: unknown }) {
  if (topology === undefined) return null;
  const checked = validateTopology(topology);
  if (!checked.ok) {
    return <p className="an-muted wb-small" data-topology="refused">No clause-slot topology is shown for this point ({checked.reason}).</p>;
  }
  const t = topology as Rec;
  if (checked.status !== "OBSERVED") {
    return (
      <p className="an-muted wb-small" data-topology={checked.status.toLowerCase()}>
        Clause-slot topology: {text(t.display ?? t.reason)}
      </p>
    );
  }
  const betti = asRec(t.betti) ?? {};
  const signed = asRec(t.signed) ?? {};
  const comps = Array.isArray(t.components) ? (t.components as unknown[]) : [];
  const loop = Array.isArray(signed.loop) ? (signed.loop as unknown[]).map((c) => text(c)).join(" → ") : "";
  return (
    <details data-topology="observed">
      <summary>
        Clause-slot topology: {text(betti.b0)} group{betti.b0 === 1 ? "" : "s"} of clauses, {text(betti.b1)} independent loop{betti.b1 === 1 ? "" : "s"}, sign class {text(signed.class)}
      </summary>
      <dl className="an-kv wb-values">
        <Cell kind="topology-b0" name="β₀ (groups of clauses that never mention a common slot)">{text(betti.b0)}</Cell>
        <Cell kind="topology-b1" name="β₁ (independent loops of cross-reference)">{text(betti.b1)}</Cell>
        <Cell kind="topology-class" name="sign class (do clauses that share a slot agree about it?)">{text(signed.class)}</Cell>
      </dl>
      <ul className="wb-list" aria-label="Groups of clauses">
        {comps.map((c, i) => (
          <li key={i} data-component={i}>
            {(Array.isArray(c) ? c : []).map((x) => text(x)).join(", ")}
          </li>
        ))}
      </ul>
      {loop ? <p data-loop="true">A loop of clauses that cannot all be obeyed: {loop} → back to the first.</p> : null}
      <p className="an-muted wb-small">
        Exact integer arithmetic through omega_homology. Which clause negates a slot is read from a few words before it: a word heuristic ({text(signed.evidence_status)}); the loop arithmetic on those signs is host-checked. {text(t.no_verdict)}
      </p>
    </details>
  );
}

export default function TrajectoryView({ trajectory }: { trajectory: unknown }) {
  const checked = validateTrajectory(trajectory);
  if (!checked.ok) {
    return (
      <Note tone="warn">
        No purity trajectory is shown for this run ({checked.reason}). A purity is never shown without the gate vector that says whether a step made the prompt healthier.
      </Note>
    );
  }
  const t = trajectory as Rec;
  return (
    <section aria-label="Purity trajectory" className="wb-stack" data-trajectory="true">
      <h3>Trajectory: did each step make the prompt healthier?</h3>
      <p>The gates decide. The quantum picture says how far a step moved the prompt, on a hashed word representation; on this carrier a healthier prompt is usually less pure, because it says more distinct things.</p>
      <ol className="wb-stack" aria-label="Trajectory points">
        {checked.points.map((p) => {
          const gates = (p.gates as unknown[]).map((g) => asRec(g) ?? {});
          const v = asRec(p.verdict) ?? {};
          const blocked = Array.isArray(v.blocked_by) ? (v.blocked_by as unknown[]).map((b) => text(b)).join(", ") : "";
          return (
            <li key={text(p.id)} className="wb-card" data-point={text(p.id)} aria-label={`${text(p.id)} ${text(p.label)}`}>
              <div className="wb-card__head">
                <h4>
                  {text(p.id)} {text(p.label)}
                </h4>
                <span className="an-mono wb-id">{text(p.tokens)} tokens</span>
                <Chip tone={VERDICT_TONE[text(v.status)] ?? "mute"}>{VERDICT_TEXT[text(v.status)] ?? text(v.status)}</Chip>
              </div>
              <p className="an-muted wb-small">
                {text(v.reason)}
                {blocked ? ` Held back by: ${blocked}.` : ""}
              </p>
              <GateVector gates={gates} />
              <Picture q={asRec(p.quantum_picture) ?? {}} />
              {asRec(p.clauses) ? <Clauses c={asRec(p.clauses) as Rec} /> : null}
              <Topology topology={p.topology} />
            </li>
          );
        })}
      </ol>
      <p className="an-muted wb-small">{text(t.reading)}</p>
    </section>
  );
}
