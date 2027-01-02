"use client";

import Link from "next/link";
import { useMemo, useState } from "react";

// Shapes of omega.pfp.review-run.v1 (omega_engine_pfp/engine_rs/src/review.rs).
type Refusal = { code: string; message: string };
type Unit = { id: string; title: string; start_byte: number; end_byte: number; sha256: string };
type Finding = {
  id: string;
  kind: string;
  severity: string;
  status: string;
  source: string;
  unit: string | null;
  start_byte: number | null;
  end_byte: number | null;
  anchoring: string;
  quote: string;
  problem: string;
  suggestion: string;
  operation: string;
  critic: { verdict: string; reason: string } | null;
};
type Plan = {
  status: string;
  refusal?: Refusal;
  paper: { sha256: string; bytes: number };
  units: Unit[];
  budget: { units_in_budget: string[]; units_over_budget: string[]; max_model_calls: number };
  host_findings: Finding[];
};
type Section = { status: string; refusal?: Refusal; unit?: Unit; producer?: { status: string; served_by?: string | null; refusal?: Refusal | null }; preview?: { proposed: number; anchored: number } };
type Assembly = {
  status: string;
  refusal?: Refusal;
  units: { id: string; title: string; status: string; note: string | null; model_findings: number }[];
  report: { findings: Finding[]; counts: { by_status: Record<string, number>; by_kind: Record<string, number> } };
  suggested_upgrades: { finding: string; scope: string; operation: string; suggestion: string }[];
  annotated_markdown: string;
  // Older engines named the step log "ddc_tape"; it never carried DDC letters, so it is shown as an action log.
  retained: { candidate_antibodies: unknown[]; operations_used: Record<string, number>; action_log_sha256?: string; ddc_tape_sha256?: string };
  action_log?: unknown[];
  ddc_tape?: unknown[];
  receipt: { model_calls_made: number; max_model_calls: number; served_by: Record<string, number>; action_log_sha256?: string; ddc_tape_sha256?: string };
  labels: Record<string, string>;
};

const MAX_BYTES = 256 * 1024;

const STATUS_STYLE: Record<string, string> = {
  CHECKED: "bg-emerald-100 text-emerald-900",
  PROPOSED: "bg-sky-100 text-sky-900",
  CONTESTED: "bg-amber-100 text-amber-900",
  UNREVIEWED: "bg-slate-100 text-slate-900",
  UNANCHORED: "bg-red-100 text-red-900",
};

const STATUS_HELP: Record<string, string> = {
  CHECKED: "found by a deterministic host check",
  PROPOSED: "a model finding the critic kept",
  CONTESTED: "the critic rejected it",
  UNREVIEWED: "no critic verdict",
  UNANCHORED: "the model quoted text that is not in your paper",
};

async function post<T>(step: string, body: unknown): Promise<T> {
  try {
    const res = await fetch(`/api/review/${step}`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(body),
    });
    return (await res.json()) as T;
  } catch {
    return { status: "REFUSED", refusal: { code: "NETWORK", message: "Could not reach the server." } } as T;
  }
}

function download(name: string, text: string, type: string) {
  const url = URL.createObjectURL(new Blob([text], { type }));
  const a = document.createElement("a");
  a.href = url;
  a.download = name;
  a.click();
  URL.revokeObjectURL(url);
}

export default function Reviewer() {
  const [paper, setPaper] = useState("");
  const [maxUnits, setMaxUnits] = useState(8);
  const [offline, setOffline] = useState(false);
  const [busy, setBusy] = useState(false);
  const [plan, setPlan] = useState<Plan | null>(null);
  const [progress, setProgress] = useState<Record<string, string>>({});
  const [result, setResult] = useState<Assembly | null>(null);
  const [error, setError] = useState<Refusal | null>(null);
  const [filter, setFilter] = useState<string>("ALL");
  const [view, setView] = useState<"report" | "annotated">("report");

  const bytes = useMemo(() => new TextEncoder().encode(paper).length, [paper]);

  async function loadFile(file: File) {
    if (file.size > MAX_BYTES) {
      setError({ code: "PAPER_TOO_LARGE", message: "The file is over 256 KiB." });
      return;
    }
    setPaper(await file.text());
  }

  async function review() {
    setBusy(true);
    setError(null);
    setPlan(null);
    setResult(null);
    setProgress({});
    const p = await post<Plan>("plan", { paper, max_units: maxUnits });
    if (p.status === "REFUSED") {
      setError(p.refusal ?? null);
      setBusy(false);
      return;
    }
    setPlan(p);
    const sections: Section[] = [];
    for (const id of p.budget.units_in_budget) {
      setProgress((x) => ({ ...x, [id]: offline ? "checks only" : "reviewing…" }));
      const s = await post<Section>("section", { paper, unit: id, offline });
      if (s.status === "REFUSED") {
        setProgress((x) => ({ ...x, [id]: s.refusal?.code === "REVIEW_DISABLED" ? "Paper review is not enabled on this site." : `refused: ${s.refusal?.message ?? ""}` }));
        continue;
      }
      sections.push(s);
      const prod = s.producer?.status ?? "";
      setProgress((x) => ({
        ...x,
        [id]: prod === "CHECKED" ? `${s.preview?.anchored ?? 0} of ${s.preview?.proposed ?? 0} findings anchored` : prod.toLowerCase().replaceAll("_", " "),
      }));
    }
    const a = await post<Assembly>("assemble", { paper, sections, max_units: maxUnits });
    if (a.status === "REFUSED") setError(a.refusal ?? null);
    else setResult(a);
    setBusy(false);
  }

  const findings = result?.report.findings ?? [];
  const shown = filter === "ALL" ? findings : findings.filter((f) => f.status === filter);

  return (
    <>
      <h1 className="text-2xl font-semibold">Paper review</h1>
      <p className="mt-2 text-sm text-muted">
        Paste a paper (Markdown, LaTeX or plain text, up to 256 KiB) or load a file. The host runs exact checks on every
        paragraph; then, section by section, a producer call proposes findings and a critic call keeps or rejects each.
        Every model finding is a proposal. Calls use <Link href="/app/settings" className="underline">your own OpenRouter key</Link> and free models only.
        The app stores no paper or review. Model review sends the selected sections to OpenRouter.
      </p>

      <textarea
        rows={14}
        value={paper}
        onChange={(e) => setPaper(e.target.value)}
        placeholder="# Title&#10;&#10;Paste the paper here…"
        aria-label="Paper text"
        className="mt-6 w-full rounded-md border border-line bg-white p-3 font-mono text-sm focus:outline-none focus:ring-2 focus:ring-accent"
      />
      <div className="mt-4 flex flex-wrap items-center gap-4 text-sm">
        <button
          type="button"
          onClick={review}
          disabled={busy || paper.trim() === "" || bytes > MAX_BYTES}
          className="rounded-md bg-accent px-6 py-2 font-medium text-white disabled:cursor-not-allowed disabled:opacity-50"
        >
          {busy ? "Reviewing…" : "Review"}
        </button>
        <label className="flex items-center gap-2">
          <span className="text-muted">Load file</span>
          <input type="file" accept=".md,.markdown,.tex,.txt,text/plain,text/markdown" onChange={(e) => e.target.files?.[0] && loadFile(e.target.files[0])} />
        </label>
        <label className="flex items-center gap-2 text-muted">
          Sections with a model
          <input type="number" min={1} max={24} value={maxUnits} onChange={(e) => setMaxUnits(Math.max(1, Math.min(24, Number(e.target.value) || 1)))} className="w-16 rounded border border-line p-1" />
        </label>
        <label className="flex items-center gap-2 text-muted">
          <input type="checkbox" checked={offline} onChange={(e) => setOffline(e.target.checked)} />
          Host checks only (no model call)
        </label>
        <span className="text-xs text-muted">{(bytes / 1024).toFixed(1)} KiB</span>
      </div>

      {error && (
        <p className="mt-6 rounded-md border border-red-200 bg-red-50 p-3 text-sm text-red-900">
          {error.code === "REVIEW_DISABLED" ? "Paper review is not enabled on this site." : error.message}{" "}
          <span className="font-mono text-xs">({error.code})</span>
        </p>
      )}

      {plan && (
        <section className="mt-8 rounded-lg border border-line bg-white p-5 text-sm">
          <h2 className="text-lg font-semibold">Sections</h2>
          <p className="mt-1 text-xs text-muted">
            {plan.units.length} sections · {plan.host_findings.length} host findings · at most {plan.budget.max_model_calls} model calls · paper sha256 <span className="font-mono">{plan.paper.sha256.slice(0, 16)}…</span>
          </p>
          <ol className="mt-3 space-y-1">
            {plan.units.map((u) => {
              const row = result?.units.find((r) => r.id === u.id);
              return (
                <li key={u.id} className="flex gap-3">
                  <span className="w-10 shrink-0 font-mono text-xs text-muted">{u.id}</span>
                  <span className="flex-1">{u.title}</span>
                  <span className="text-xs text-muted">{row ? row.status.toLowerCase().replaceAll("_", " ") : progress[u.id] ?? (plan.budget.units_over_budget.includes(u.id) ? "over budget" : "waiting")}</span>
                </li>
              );
            })}
          </ol>
        </section>
      )}

      {result && (
        <div className="mt-8 space-y-6">
          <section className="rounded-lg border border-line bg-white p-5 text-sm">
            <h2 className="text-lg font-semibold">Summary</h2>
            <p className="mt-1 text-xs text-muted">{result.labels.report}</p>
            <div className="mt-3 flex flex-wrap gap-2">
              {["ALL", ...Object.keys(STATUS_STYLE)].map((s) => (
                <button
                  key={s}
                  type="button"
                  onClick={() => setFilter(s)}
                  title={STATUS_HELP[s]}
                  className={`rounded px-2 py-1 font-mono text-xs ${filter === s ? "ring-2 ring-accent" : ""} ${STATUS_STYLE[s] ?? "bg-white border border-line"}`}
                >
                  {s} {s === "ALL" ? findings.length : result.report.counts.by_status[s] ?? 0}
                </button>
              ))}
            </div>
            <p className="mt-3 text-xs text-muted">
              Model calls {result.receipt.model_calls_made} of at most {result.receipt.max_model_calls}
              {Object.keys(result.receipt.served_by).length > 0 && ` · served by ${Object.entries(result.receipt.served_by).map(([m, n]) => `${m} (${n})`).join(", ")}`}
              {" "}· action log <span className="font-mono">{(result.receipt.action_log_sha256 ?? result.receipt.ddc_tape_sha256 ?? "").slice(0, 16)}…</span>
            </p>
            <div className="mt-4 flex flex-wrap gap-3">
              <button type="button" className="rounded-md border border-line px-3 py-1.5" onClick={() => setView(view === "report" ? "annotated" : "report")}>
                {view === "report" ? "Show annotated paper" : "Show findings"}
              </button>
              <button type="button" className="rounded-md border border-line px-3 py-1.5" onClick={() => download("annotated.md", result.annotated_markdown, "text/markdown")}>
                Download annotated paper
              </button>
              <button type="button" className="rounded-md border border-line px-3 py-1.5" onClick={() => download("review.json", JSON.stringify(result, null, 2), "application/json")}>
                Download full review (JSON)
              </button>
            </div>
          </section>

          {view === "report" ? (
            <section className="rounded-lg border border-line bg-white p-5 text-sm">
              <h2 className="text-lg font-semibold">Findings</h2>
              {shown.length === 0 ? (
                <p className="mt-3 text-muted">No findings with this status. That does not make the paper sound.</p>
              ) : (
                <ul className="mt-3 space-y-3">
                  {shown.map((f) => (
                    <li key={f.id} className="rounded-md border border-line p-3">
                      <p className="flex flex-wrap items-center gap-2">
                        <span className="font-mono text-xs text-muted">{f.id}</span>
                        <span className={`rounded px-2 py-0.5 font-mono text-xs ${STATUS_STYLE[f.status] ?? ""}`}>{f.status}</span>
                        <span className="font-medium">{f.kind.replaceAll("_", " ").toLowerCase()}</span>
                        <span className="text-xs text-muted">{f.severity.toLowerCase()} · {f.unit ?? "whole paper"} · {f.source}</span>
                      </p>
                      {f.quote && <blockquote className="mt-2 border-l-2 border-line pl-3 font-mono text-xs whitespace-pre-wrap">{f.quote}</blockquote>}
                      <p className="mt-2">{f.problem}</p>
                      <p className="mt-1 text-muted"><span className="font-medium text-foreground">Suggested:</span> {f.suggestion}</p>
                      {f.critic && <p className="mt-1 text-xs text-muted">Critic: {f.critic.verdict} — {f.critic.reason}</p>}
                    </li>
                  ))}
                </ul>
              )}
            </section>
          ) : (
            <section className="rounded-lg border border-line bg-white p-5 text-sm">
              <h2 className="text-lg font-semibold">Annotated paper</h2>
              <p className="mt-1 text-xs text-muted">{result.labels.annotated_markdown}</p>
              <pre className="mt-3 max-h-[70vh] overflow-auto whitespace-pre-wrap font-mono text-xs">{result.annotated_markdown}</pre>
            </section>
          )}

          <section className="rounded-lg border border-line bg-white p-5 text-sm">
            <h2 className="text-lg font-semibold">What the run learned</h2>
            <p className="mt-1 text-xs text-muted">{result.labels.retained}</p>
            <p className="mt-3">
              {result.retained.candidate_antibodies.length} candidate antibodies, {Object.keys(result.retained.operations_used).length} operations used, {(result.action_log ?? result.ddc_tape ?? []).length} steps in the action log.
            </p>
            <button type="button" className="mt-3 rounded-md border border-line px-3 py-1.5" onClick={() => download("retained.json", JSON.stringify({ retained: result.retained, action_log: result.action_log ?? result.ddc_tape ?? [] }, null, 2), "application/json")}>
              Download retained record
            </button>
          </section>
        </div>
      )}
    </>
  );
}
