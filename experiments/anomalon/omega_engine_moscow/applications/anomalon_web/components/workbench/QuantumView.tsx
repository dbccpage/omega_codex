"use client";

import type { ReactNode } from "react";
import { Chip, CodeBlock, Note } from "./ui";
import TrajectoryView from "./TrajectoryView";
import { text } from "@/lib/workbench/format";
import { asNums, asRec, barHeights, exactParts, floatText, formatDiagnostic, NOT_OFFERED, str, WHAT_THIS_IS_NOT } from "@/lib/workbench/quantum";
import type { Rec } from "@/lib/workbench/quantum";
import type { Quantum, QuantumReading } from "@/lib/workbench/types";

// Quantum-information readings of the prompt, drawn only from the values the
// engine returned (omega.pfp.workbench-quantum.v1). Each reading carries its
// carrier, its label, its tolerance and what it is not. Bars are proportional to
// the returned numbers; there is no minimum height, and nothing is animated.

function Spectrum({ values }: { values: number[] }) {
  const heights = barHeights(values);
  const summary = values.map((v, i) => `λ${i + 1} = ${formatDiagnostic(v)}`).join(", ");
  return (
    <div>
      <div className="wb-bars" role="img" aria-label={`Eigenvalue spectrum. ${summary}`}>
        {values.map((v, i) => (
          <div key={i} className="wb-bar" style={{ height: `${heights[i]}%` }} title={`λ${i + 1} = ${formatDiagnostic(v)}`} data-value={String(v)} data-height={String(heights[i])} />
        ))}
      </div>
      <p className="an-muted wb-small">Bars are proportional to the returned eigenvalues (largest = full height); a zero eigenvalue has no bar. Eigenvalues sum to 1.</p>
      <ol className="wb-eigs an-mono">
        {values.map((v, i) => (
          <li key={i}>
            λ{i + 1} = {formatDiagnostic(v)}
          </li>
        ))}
      </ol>
    </div>
  );
}

function Exact({ v }: { v: unknown }) {
  const e = exactParts(v);
  if (!e) return <span>—</span>;
  return (
    <span>
      <strong>{e.decimal ? `≈ ${e.decimal}` : e.exact}</strong>{" "}
      <span className="an-muted an-mono wb-small wb-wrap">exactly {e.exact}</span>
    </span>
  );
}

function Fact({ name, children }: { name: string; children: ReactNode }) {
  return (
    <div>
      <small>{name}</small>
      <strong>{children}</strong>
    </div>
  );
}

function Density({ d }: { d: Rec }) {
  const spectrum = asNums(d.spectrum);
  return (
    <>
      <dl className="an-kv wb-values">
        <Fact name="entropy (bits)">{floatText(d.entropy_bits, d.entropy_bits_text)}</Fact>
        <Fact name="purity Tr ρ²">{floatText(d.purity, d.purity_text)}</Fact>
        <Fact name="effective rank">{floatText(d.effective_rank, d.effective_rank_text)}</Fact>
        <Fact name="numerical rank">{text(d.numerical_rank)}</Fact>
        <Fact name="bytes read">{text(d.source_bytes)}</Fact>
      </dl>
      {spectrum && spectrum.length > 0 && <Spectrum values={spectrum} />}
    </>
  );
}

function Displacement({ d }: { d: Rec }) {
  const c = asRec(d.comparison);
  return (
    <dl className="an-kv wb-values">
      <Fact name="QJSD (bits)">{c ? floatText(c.quantum_jensen_shannon_bits, c.qjsd_bits_text) : "—"}</Fact>
      <Fact name="zero within tolerance">{c ? (c.zero_within_tolerance === true ? "yes" : "no") : "—"}</Fact>
      <Fact name="same bytes">{d.same_bytes === true ? "yes" : "no"}</Fact>
    </dl>
  );
}

function Sections({ d }: { d: Rec }) {
  const c = asRec(d.comparison);
  const sections = Array.isArray(d.sections) ? d.sections : [];
  const weights = Array.isArray(d.section_weights) ? d.section_weights : [];
  return (
    <>
      <dl className="an-kv wb-values">
        <Fact name="Holevo χ (bits)">{floatText(d.holevo_chi_bits, d.holevo_chi_bits_text)}</Fact>
        <Fact name="QJSD of the two sections (bits)">{c ? floatText(c.quantum_jensen_shannon_bits, c.qjsd_bits_text) : "—"}</Fact>
        <Fact name="section weights">{weights.length ? weights.map((w) => text(w)).join(" and ") : "—"}</Fact>
      </dl>
      <ul className="wb-list">
        {sections.map((s, i) => {
          const r = asRec(s);
          const reading = asRec(r?.reading);
          return (
            <li key={i}>
              <strong>{text(r?.name)}</strong>: {reading ? `entropy ${floatText(reading.entropy_bits, reading.entropy_bits_text)} bits, purity ${floatText(reading.purity, reading.purity_text)}, ${text(reading.source_bytes)} bytes` : "no reading"}
            </li>
          );
        })}
      </ul>
    </>
  );
}

function ExactPurity({ d }: { d: Rec }) {
  const texts = Array.isArray(d.texts) ? d.texts : [];
  return (
    <ul className="wb-list">
      {texts.map((t, i) => {
        const r = asRec(t);
        if (!r) return null;
        const iv = asRec(r.renyi2_bits_interval);
        const lo = exactParts(iv?.lower);
        const hi = exactParts(iv?.upper);
        const f = asRec(r.f64_check);
        return (
          <li key={i}>
            <strong>{text(r.name)}</strong>: purity <Exact v={r.purity} /> {r.is_pure === true ? <Chip tone="mute">pure</Chip> : <Chip tone="mute">mixed</Chip>}
            {lo && hi && (
              <div className="an-muted wb-small">
                Rényi-2 entropy between {lo.decimal || lo.exact} and {hi.decimal || hi.exact} bits{iv?.certified === true ? " (certified interval)" : ""}.
                {f ? ` The floating-point value agrees to within 1e-12: ${f.agrees_within_1e_12 === true || f["agrees_within_1e-12"] === true ? "yes" : "no"}.` : ""}
              </div>
            )}
          </li>
        );
      })}
    </ul>
  );
}

function ExactOverlap({ d }: { d: Rec }) {
  const pairs = Array.isArray(d.pairs) ? d.pairs : [];
  return (
    <ul className="wb-list">
      {pairs.map((p, i) => {
        const r = asRec(p);
        if (!r) return null;
        const names = Array.isArray(r.pair) ? r.pair.map((x) => text(x)).join(" and ") : "pair";
        return (
          <li key={i}>
            <strong>{names}</strong>
            <div>
              overlap Tr(ρσ): <Exact v={r.hs_overlap} />
            </div>
            <div>
              squared distance: <Exact v={r.hs_distance_squared} />
            </div>
            <div className="an-muted wb-small">
              {r.equal_operators === true ? "The two density operators are equal." : "The two density operators are not equal."} {str(r.fidelity_note) ?? ""}
            </div>
          </li>
        );
      })}
    </ul>
  );
}

function Body({ r }: { r: QuantumReading }) {
  const d = asRec(r.data);
  if (!d) return null;
  switch (r.id) {
    case "R1":
      return <Density d={d} />;
    case "R2":
      return <Displacement d={d} />;
    case "R4":
      return <Sections d={d} />;
    case "R5a":
      return <ExactPurity d={d} />;
    case "R5b":
      return <ExactOverlap d={d} />;
    default:
      return (
        <details>
          <summary>Raw values</summary>
          <CodeBlock value={text(d)} copyLabel="raw values" />
        </details>
      );
  }
}

function Reading({ r }: { r: QuantumReading }) {
  const exact = typeof r.numeric_kind === "string" && r.numeric_kind.startsWith("exact");
  const observed = r.status === "OBSERVED";
  return (
    <article className="wb-card" aria-label={text(r.title ?? r.id)}>
      <div className="wb-card__head">
        <h3>{text(r.title ?? r.id)}</h3>
        {r.id && <span className="an-mono wb-id">{r.id}</span>}
        <Chip tone={exact ? "ok" : "mute"}>{exact ? "exact rational" : "floating-point diagnostic (f64), not a certified value"}</Chip>
      </div>
      {!observed && (
        <p>
          <Chip tone="warn">{r.status === "NOT_APPLICABLE" ? "not applicable to this run" : text(r.status) || "no status"}</Chip> {text(r.reason)}
        </p>
      )}
      {r.label && <p>{text(r.label)}</p>}
      {observed && <Body r={r} />}
      <dl className="an-dl wb-dl">
        <div className="wb-dl__row">
          <dt>Carrier</dt>
          <dd>{r.carrier ? text(r.carrier) : "not stated"}</dd>
        </div>
        <div className="wb-dl__row">
          <dt>Tolerance</dt>
          <dd>{r.tolerance_note ? text(r.tolerance_note) : "not stated"}</dd>
        </div>
      </dl>
      {r.what_this_is_not && (
        <p className="wb-not">
          <strong>What this is not.</strong> {text(r.what_this_is_not)}
        </p>
      )}
    </article>
  );
}

export default function QuantumView({ quantum, trajectory }: { quantum: Quantum | null | undefined; trajectory?: unknown }) {
  const readings = quantum
    ? [quantum.seed_density, quantum.edit_displacement, quantum.section_separation, quantum.exact_purity, quantum.exact_overlap].filter((r): r is QuantumReading => !!r && typeof r === "object")
    : [];
  return (
    <div className="wb-stack">
      {trajectory !== undefined && <TrajectoryView trajectory={trajectory} />}
      <p className="an-muted">A view of how your text looks as a mathematical object, not of what it means. {quantum?.scope ? text(quantum.scope) : ""}</p>
      {readings.length === 0 ? <Note tone="warn">The engine returned no quantum readings for this run.</Note> : readings.map((r, i) => <Reading key={r.id ?? i} r={r} />)}
      {quantum?.not_computed && quantum.not_computed.length > 0 && (
        <section aria-label="Readings not computed" className="wb-stack">
          <h3>Not computed</h3>
          <ul className="wb-list">
            {quantum.not_computed.map((n, i) => (
              <li key={i}>{text(n)}</li>
            ))}
          </ul>
        </section>
      )}
      <section aria-label="What this is not" className="wb-stack">
        <h3>What this is not</h3>
        <p>{WHAT_THIS_IS_NOT}</p>
        <p className="an-muted">{quantum?.not_offered ? text(quantum.not_offered) : NOT_OFFERED}</p>
      </section>
    </div>
  );
}
