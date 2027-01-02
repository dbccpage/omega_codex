"use client";

import { useState } from "react";
import { AuthorityChip, Chip, Note } from "@/components/workbench/ui";
import { pilotView, type PilotInputs, type Section } from "@/lib/context/pilot";
import { text } from "@/lib/workbench/format";

// The observation-cost pilot page (EXP-01). It shows a recorded run by
// default and can run the same seed, or an edited one, through the thin
// /api/context/observation-cost proxy. Every row comes from pilotView(),
// which reads the engine's answer and the pinned evidence; the page computes
// nothing and renders every value as a text node.

type Evidence = Omit<PilotInputs, "solve" | "verify" | "report">;
type Recorded = { seed: unknown; solve: unknown; verify: unknown; report: unknown };

function SectionTable({ s }: { s: Section }) {
  return (
    <section aria-labelledby={`pilot-${s.id}`} className="wb-stack">
      <h2 className="wb-h2" id={`pilot-${s.id}`}>
        {s.title}
      </h2>
      <p className="an-muted wb-small">From: {s.source}</p>
      <div className="an-scroll">
        <table className="an-table">
          <tbody>
            {s.rows.map((r, i) => (
              <tr key={i}>
                <th scope="row" className="wb-small">
                  {r.tone && r.tone !== "mute" ? <Chip tone={r.tone}>{r.tone === "ok" ? "holds" : r.tone === "bad" ? "fails" : "open"}</Chip> : null} {r.label}
                </th>
                <td className="an-mono wb-small wb-wrap">{r.value}</td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
    </section>
  );
}

async function post(op: "solve" | "verify", body: string): Promise<{ status: number; json: unknown }> {
  const res = await fetch(`/api/context/observation-cost/${op}`, { method: "POST", headers: { "Content-Type": "application/json" }, body, cache: "no-store" });
  let json: unknown = null;
  try {
    json = await res.json();
  } catch {
    json = null;
  }
  return { status: res.status, json };
}

export default function PilotView({ evidence, recorded }: { evidence: Evidence; recorded: Recorded }) {
  const [seedText, setSeedText] = useState(() => JSON.stringify(recorded.seed, null, 2));
  const [live, setLive] = useState<{ solve: unknown; verify?: unknown } | null>(null);
  const [notice, setNotice] = useState<string | null>(null);
  const [busy, setBusy] = useState(false);

  async function run() {
    setBusy(true);
    setNotice(null);
    try {
      const solved = await post("solve", seedText);
      const outcome = (solved.json as { outcome?: { kind?: string; result?: { certificate?: unknown } } } | null)?.outcome;
      if (solved.status !== 200 || outcome?.kind !== "resolved") {
        setLive(solved.json ? { solve: solved.json } : null);
        setNotice(`The engine answered ${solved.status}; the outcome below is what it sent.`);
        return;
      }
      let verified: unknown;
      if (outcome.result?.certificate !== undefined) {
        // The certificate is the engine's own, returned unchanged for its checker.
        const instance = (JSON.parse(seedText) as { instance: unknown }).instance;
        verified = (await post("verify", JSON.stringify({ instance, certificate: outcome.result.certificate }))).json;
      }
      setLive({ solve: solved.json, verify: verified });
    } catch {
      setNotice("The request did not complete.");
    } finally {
      setBusy(false);
    }
  }

  const view = live
    ? pilotView({ ...evidence, solve: live.solve, verify: live.verify })
    : pilotView({ ...evidence, solve: recorded.solve, verify: recorded.verify, report: recorded.report });
  const shown = live ? live.solve : recorded.solve;

  return (
    <div className="an-page an-page--tool wb-page">
      <div className="an-toolbar">
        <h1>Observation cost: what this answer rests on</h1>
      </div>
      <p className="an-muted wb-lede">
        One seed through the engine&apos;s priced-observation operation (Codex GEN-WDP-47). The page reads the engine&apos;s answer, the offline verifier&apos;s report and the pinned
        evidence; it computes nothing and adds no evidence.
      </p>
      <AuthorityChip effect={(shown as { authority_effect?: unknown } | null)?.authority_effect} />
      <Note tone={live ? "accent" : "warn"}>
        {live
          ? "Live run: the verifier runs offline, so chain and replay sections say what has not been verified for this run."
          : "Recorded run: a debug build attested by the test rig, signed with a test-only key, replayed by omega_context_verify in HISTORICAL mode. It shows the shape of the evidence, not a production run."}
      </Note>
      {view.warnings.map((w, i) => (
        <Note key={i} tone="bad">
          {w}
        </Note>
      ))}

      <section className="wb-stack" aria-labelledby="pilot-seed">
        <h2 className="wb-h2" id="pilot-seed">
          Seed
        </h2>
        <label className="wb-small" htmlFor="pilot-seed-text">
          Request body: an instance with states, visible, query and instruments; prices are exact text such as &quot;3/2&quot;.
        </label>
        <textarea id="pilot-seed-text" className="an-textarea" rows={12} value={seedText} onChange={(e) => setSeedText(e.target.value)} spellCheck={false} />
        <div className="wb-actions">
          <button type="button" className="an-btn an-btn--primary" onClick={run} disabled={busy}>
            {busy ? "Running…" : "Run solve, then verify"}
          </button>
          {live && (
            <button type="button" className="an-btn" onClick={() => setLive(null)}>
              Show the recorded run
            </button>
          )}
        </div>
        <div aria-live="polite">{notice && <Note tone="warn">{notice}</Note>}</div>
      </section>

      {view.sections.map((s) => (
        <SectionTable key={s.id} s={s} />
      ))}
      <details>
        <summary className="wb-small">Engine response as received</summary>
        <pre className="an-mono wb-small wb-wrap">{text(shown)}</pre>
      </details>
    </div>
  );
}
