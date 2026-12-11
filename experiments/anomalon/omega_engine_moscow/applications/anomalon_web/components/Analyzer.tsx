"use client";

import Link from "next/link";
import { useState } from "react";
import {
  SAMPLE_PROMPT,
  MAX_PROMPT_BYTES,
  type AuditFinding,
  type AuditPass,
  type AuditResult,
} from "@/lib/audit";

type Segment = {
  start: number;
  end: number;
  text: string;
  ruleIds: string[];
};

function buildHighlightedSegments(text: string, findings: AuditFinding[]): Segment[] {
  if (!text) return [];
  const cuts = new Set<number>([0, text.length]);
  for (const f of findings) {
    for (const sp of f.spans) {
      const s = Math.max(0, Math.min(text.length, sp.start));
      const e = Math.max(0, Math.min(text.length, sp.end));
      if (e > s) {
        cuts.add(s);
        cuts.add(e);
      }
    }
  }
  const sorted = Array.from(cuts).sort((a, b) => a - b);
  const segments: Segment[] = [];
  for (let i = 0; i < sorted.length - 1; i++) {
    const start = sorted[i];
    const end = sorted[i + 1];
    if (end <= start) continue;
    const ruleIds: string[] = [];
    for (const f of findings) {
      if (f.spans.some((sp) => sp.start <= start && sp.end >= end)) {
        if (!ruleIds.includes(f.ruleId)) ruleIds.push(f.ruleId);
      }
    }
    segments.push({
      start,
      end,
      text: text.slice(start, end),
      ruleIds,
    });
  }
  return segments;
}

export default function Analyzer({ isSignedIn = false }: { isSignedIn?: boolean }) {
  const [seed, setSeed] = useState(SAMPLE_PROMPT);
  const [auditedText, setAuditedText] = useState("");
  const [offline, setOffline] = useState(true);
  const [busy, setBusy] = useState(false);
  const [run, setRun] = useState<AuditResult | null>(null);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);
  const [copied, setCopied] = useState(false);

  async function runAudit(promptToCheck: string) {
    setErrorMsg(null);
    setCopied(false);

    if (promptToCheck.trim() === "") {
      setErrorMsg("Enter a prompt to check before running Audit.");
      return;
    }
    const byteLen = new TextEncoder().encode(promptToCheck).length;
    if (byteLen > MAX_PROMPT_BYTES) {
      setErrorMsg("The prompt is over the 16 KB limit; shorten it and try again.");
      return;
    }

    setBusy(true);
    try {
      const res = await fetch("/api/analyze", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ seed: promptToCheck, offline }),
      });
      let data: Partial<AuditResult> | null = null;
      try {
        data = (await res.json()) as Partial<AuditResult>;
      } catch {
        data = null;
      }

      if (!res.ok || !data || data.status === "REFUSED") {
        const plain =
          data?.refusal?.message ||
          "The audit service could not complete that check right now; please try again.";
        setErrorMsg(plain);
        return;
      }

      const validFindings = (data.findings ?? []).filter(
        (f): f is AuditFinding =>
          Boolean(
            f &&
              f.ruleId &&
              f.ruleName &&
              Array.isArray(f.spans) &&
              f.spans.length > 0 &&
              f.spans.every((s) => s.end > s.start && s.quote.length > 0)
          )
      );
      const validPasses: AuditPass[] = Array.isArray(data.passes) ? data.passes : [];

      setAuditedText(promptToCheck);
      setRun({
        schema_version: data.schema_version ?? "omega.pfp.beta-run.v1",
        status: "COMPLETE",
        inputSha256: data.inputSha256 ?? "",
        inputBytes: data.inputBytes ?? byteLen,
        rulesVersion: data.rulesVersion ?? "prompt-audit-rules.v1",
        evaluatedAt: data.evaluatedAt ?? new Date().toISOString(),
        overallState: data.overallState ?? `${validFindings.length} findings flagged`,
        totalWeight: data.totalWeight ?? validFindings.reduce((s, f) => s + f.weight, 0),
        clauses: data.clauses ?? [],
        findings: validFindings,
        passes: validPasses,
        recordText: data.recordText ?? "",
        operads: data.operads,
        proposal: data.proposal,
      });
    } catch {
      setErrorMsg("Could not reach the audit server; your previous result is still shown below.");
    } finally {
      setBusy(false);
    }
  }

  function handleTryExample() {
    setSeed(SAMPLE_PROMPT);
    void runAudit(SAMPLE_PROMPT);
  }

  async function handleCopyRecord() {
    if (!run?.recordText) return;
    try {
      await navigator.clipboard.writeText(run.recordText);
      setCopied(true);
      setTimeout(() => setCopied(false), 2000);
    } catch {
      setCopied(false);
    }
  }

  const segments = run ? buildHighlightedSegments(auditedText, run.findings) : [];

  return (
    <div className="audit-root">
      <style>{`
        .an-footer { margin-top: 8px !important; }
        .an-footer__in { padding-block: 10px !important; }
        .audit-nav { display: flex; flex-wrap: wrap; gap: 6px; }
        .audit-root { display: grid; gap: 10px; }
        .audit-header-card {
          background: var(--an-surface, #ffffff);
          border: 1px solid var(--an-line, #e2e4e1);
          border-radius: var(--an-radius, 6px);
          padding: 8px 12px;
        }
        .audit-header-top {
          display: flex;
          flex-wrap: wrap;
          align-items: baseline;
          justify-content: space-between;
          gap: 6px;
        }
        .audit-title {
          font-size: 16px !important;
          font-weight: 600;
          margin: 0;
        }
        .audit-meta {
          font-family: var(--an-mono, monospace);
          font-size: 11.5px;
          color: var(--an-ink-3, #66717d);
        }
        .audit-def {
          margin-top: 4px !important;
          font-size: 12.5px;
          line-height: 1.4;
          color: var(--an-ink-2, #4b5664);
        }
        .audit-alert {
          background: var(--an-bad-soft, #f8e1de);
          border: 1px solid var(--an-bad, #b3261e);
          color: var(--an-bad, #b3261e);
          border-radius: var(--an-radius, 6px);
          padding: 6px 10px;
          font-size: 12.5px;
        }
        .audit-grid {
          display: grid;
          grid-template-columns: minmax(0, 5fr) minmax(0, 7fr);
          gap: 10px;
          align-items: start;
        }
        .audit-col-left {
          display: grid;
          gap: 10px;
          min-width: 0;
        }
        .audit-card {
          background: var(--an-surface, #ffffff);
          border: 1px solid var(--an-line, #e2e4e1);
          border-radius: var(--an-radius, 6px);
          padding: 10px 12px;
          min-width: 0;
        }
        .audit-card-head {
          display: flex;
          flex-wrap: wrap;
          align-items: baseline;
          justify-content: space-between;
          gap: 6px;
          margin-bottom: 6px;
        }
        .audit-card-title {
          font-size: 13px !important;
          font-weight: 600;
          margin: 0;
        }
        .audit-btn-row {
          display: flex;
          flex-wrap: wrap;
          align-items: center;
          gap: 8px;
          margin-top: 8px;
        }
        .audit-btn-row .an-btn {
          min-height: 32px;
          padding: 0 12px;
          font-size: 12.5px;
        }
        .audit-check-label {
          display: inline-flex;
          align-items: center;
          gap: 5px;
          font-size: 12px;
          color: var(--an-ink-2, #4b5664);
        }
        .audit-note {
          margin-top: 6px !important;
          font-size: 11.5px;
          color: var(--an-ink-2, #4b5664);
        }
        .audit-highlight-box {
          max-height: 205px;
          overflow-y: auto;
          font-family: var(--an-mono, monospace);
          font-size: 12px;
          line-height: 1.55;
          overflow-wrap: anywhere;
        }
        .audit-mark {
          background: var(--an-warn-soft, #f7ecd2);
          color: var(--an-ink, #15202c);
          padding: 1px 4px;
          border-radius: 3px;
          border-bottom: 1px solid var(--an-warn, #8a5a00);
        }
        .audit-mark sup {
          font-family: var(--an-sans, sans-serif);
          font-size: 10px;
          font-weight: 600;
          color: var(--an-accent, #12706c);
          margin-left: 2px;
        }
        .audit-right-pane {
          max-height: 515px;
          overflow-y: auto;
          display: grid;
          gap: 10px;
        }
        .audit-summary-bar {
          display: flex;
          flex-wrap: wrap;
          align-items: center;
          justify-content: space-between;
          gap: 8px;
          padding-bottom: 8px;
          border-bottom: 1px solid var(--an-line, #e2e4e1);
        }
        .audit-findings-list {
          list-style: none;
          margin: 6px 0 0;
          padding: 0;
          display: grid;
          gap: 6px;
        }
        .audit-finding-item {
          border: 1px solid var(--an-line, #e2e4e1);
          background: var(--an-bg, #fbfbf9);
          border-radius: 5px;
          padding: 7px 9px;
          font-size: 12px;
          line-height: 1.4;
          min-width: 0;
        }
        .audit-finding-span {
          font-family: var(--an-mono, monospace);
          font-size: 11.5px;
          color: var(--an-warn, #8a5a00);
          margin-top: 3px !important;
          overflow-wrap: anywhere;
        }
        .audit-passes-list {
          list-style: none;
          margin: 6px 0 0;
          padding: 0;
          display: grid;
          grid-template-columns: repeat(2, minmax(0, 1fr));
          gap: 6px;
        }
        .audit-pass-item {
          border: 1px solid var(--an-line, #e2e4e1);
          background: var(--an-surface, #ffffff);
          border-radius: 4px;
          padding: 5px 8px;
          font-size: 11.5px;
          line-height: 1.35;
          min-width: 0;
        }
        .audit-record-pre {
          margin: 6px 0 0;
          max-height: 96px;
          overflow-y: auto;
          overflow-x: auto;
          background: var(--an-bg, #fbfbf9);
          border: 1px solid var(--an-line, #e2e4e1);
          border-radius: 4px;
          padding: 6px 8px;
          font-family: var(--an-mono, monospace);
          font-size: 11px;
          line-height: 1.4;
          white-space: pre-wrap;
          overflow-wrap: anywhere;
        }
        @media (max-width: 860px) {
          .audit-grid {
            grid-template-columns: minmax(0, 1fr);
          }
          .audit-passes-list {
            grid-template-columns: minmax(0, 1fr);
          }
          .audit-highlight-box {
            max-height: 150px;
          }
          .audit-right-pane {
            max-height: 560px;
          }
        }
      `}</style>

      <div className="audit-header-card">
        <div className="audit-header-top">
          <h1 className="audit-title">Audit: Check a prompt before you send it</h1>
          <span className="audit-meta">
            9 prompt rules &middot; 16 KB limit &middot; demo only, not a benchmark
          </span>
        </div>
        <p className="audit-def">
          <strong>Obstruction state:</strong> whether your prompt contains conflicting instructions,
          a forbidden-then-required assumption, an open-ended loop, or a missing refusal rule that
          prevents a single consistent reply.
        </p>
      </div>

      {errorMsg && (
        <div role="alert" data-testid="audit-error" className="audit-alert">
          {errorMsg}
        </div>
      )}

      <div className="audit-grid">
        {/* Left column: input + controls + highlighted text */}
        <div className="audit-col-left">
          <div className="audit-card">
            <div className="audit-card-head">
              <label htmlFor="text" className="audit-card-title">
                Prompt input
              </label>
              <span className="audit-meta">
                {new TextEncoder().encode(seed).length} / {MAX_PROMPT_BYTES} bytes
              </span>
            </div>
            <textarea
              id="text"
              rows={4}
              value={seed}
              onChange={(e) => setSeed(e.target.value)}
              placeholder={SAMPLE_PROMPT}
              className="an-textarea"
              style={{ minHeight: "82px", fontSize: "12px", lineHeight: 1.45, padding: "6px 8px" }}
            />
            <div className="audit-btn-row">
              <button
                type="button"
                id="try-example-btn"
                onClick={handleTryExample}
                disabled={busy}
                className="an-btn an-btn--primary"
              >
                {busy ? "Checking…" : "Try the example"}
              </button>
              <button
                type="button"
                id="check-prompt-btn"
                onClick={() => void runAudit(seed)}
                disabled={busy}
                className="an-btn"
              >
                Check prompt
              </button>
              <label className="audit-check-label">
                <input
                  type="checkbox"
                  checked={offline}
                  onChange={(e) => setOffline(e.target.checked)}
                />
                Rules only (no model call)
              </label>
            </div>
            {!isSignedIn && (
              <p className="audit-note">
                The prefilled example runs immediately. <Link href="/sign-in">Sign in</Link> or add{" "}
                <Link href="/app/settings">your API key</Link> to check custom prompts.
              </p>
            )}
          </div>

          {run && (
            <div className="audit-card">
              <div className="audit-card-head">
                <h2 className="audit-card-title">Highlighted spans in input</h2>
                <span className="audit-meta">Source: UTF-8 character offsets [start..end]</span>
              </div>
              <p data-testid="highlighted-input" className="audit-highlight-box">
                {segments.map((seg, idx) =>
                  seg.ruleIds.length > 0 ? (
                    <mark
                      key={`${seg.start}-${seg.end}-${idx}`}
                      className="audit-mark"
                      title={`Flagged by ${seg.ruleIds.join(", ")} [${seg.start}..${seg.end}]`}
                    >
                      {seg.text}
                      <sup>[{seg.ruleIds.join(",")}]</sup>
                    </mark>
                  ) : (
                    <span key={`${seg.start}-${seg.end}-${idx}`}>{seg.text}</span>
                  )
                )}
              </p>
            </div>
          )}
        </div>

        {/* Right column: findings, passed rules, and deterministic record */}
        <div className="audit-card audit-right-pane">
          {!run ? (
            <p className="an-muted" style={{ fontSize: "12.5px" }}>
              Click <strong>Try the example</strong> to run all 9 prompt rules on the sample input
              and see the flagged spans, passed checks, and copyable record in one click.
            </p>
          ) : (
            <>
              <div className="audit-summary-bar">
                <div>
                  <span
                    className={`an-chip ${
                      run.findings.length > 0 ? "an-chip--warn" : "an-chip--ok"
                    }`}
                  >
                    {run.findings.length > 0 ? "OBSTRUCTED" : "CLEAR"}
                  </span>{" "}
                  <strong style={{ fontSize: "12.5px" }}>{run.overallState}</strong>
                  <p className="audit-meta" style={{ marginTop: "3px" }}>
                    Source: catalog/prompt_operads.v1.json ({run.rulesVersion}) &middot; SHA-256{" "}
                    {run.inputSha256.slice(0, 12)}&hellip;
                  </p>
                </div>
                <button
                  type="button"
                  id="copy-record-btn"
                  onClick={() => void handleCopyRecord()}
                  className="an-btn"
                  style={{ minHeight: "28px", padding: "0 10px", fontSize: "12px" }}
                >
                  {copied ? "Copied record" : "Copy record"}
                </button>
              </div>

              <div>
                <h2 className="audit-card-title">
                  Flagged findings ({run.findings.length}) &mdash; exact span, rule, why it matters,
                  and fix
                </h2>
                {run.findings.length === 0 ? (
                  <p className="an-muted" style={{ fontSize: "12px", marginTop: "4px" }}>
                    None of the 9 prompt rules fired on this input.
                  </p>
                ) : (
                  <ul className="audit-findings-list" data-testid="findings-list">
                    {run.findings.map((f) => (
                      <li
                        key={f.ruleId}
                        data-testid={`finding-${f.ruleId}`}
                        className="audit-finding-item"
                      >
                        <div className="audit-header-top">
                          <strong>{f.ruleName}</strong>
                          <span className="audit-meta">
                            Rule {f.ruleId} &middot; weight {f.weight} (source: rule weight table)
                          </span>
                        </div>
                        <p className="audit-finding-span">
                          Span:{" "}
                          {f.spans
                            .map((s) => `[${s.start}..${s.end}] "${s.quote}" (${s.clauseId})`)
                            .join(" + ")}
                        </p>
                        <p className="an-muted" style={{ marginTop: "3px" }}>
                          <strong>Why it matters:</strong> {f.whyItMatters}
                        </p>
                        <p style={{ marginTop: "2px" }}>
                          <strong>Fix ({f.healthyId}):</strong> {f.fix}
                        </p>
                      </li>
                    ))}
                  </ul>
                )}
              </div>

              <div style={{ borderTop: "1px solid var(--an-line, #e2e4e1)", paddingTop: "8px" }}>
                <h2 className="audit-card-title">Passed checks ({run.passes.length})</h2>
                <ul className="audit-passes-list" data-testid="passes-list">
                  {run.passes.map((p) => (
                    <li key={p.ruleId} className="audit-pass-item">
                      <span className="audit-meta" style={{ color: "var(--an-accent)" }}>
                        {p.ruleId}
                      </span>{" "}
                      <strong>{p.ruleName}:</strong>{" "}
                      <span className="an-muted">{p.summary}</span>
                    </li>
                  ))}
                </ul>
              </div>

              <div style={{ borderTop: "1px solid var(--an-line, #e2e4e1)", paddingTop: "8px" }}>
                <h2 className="audit-card-title">
                  Audit record (deterministic for same input + rules version)
                </h2>
                <pre data-testid="audit-record" className="audit-record-pre">
                  {run.recordText}
                </pre>
              </div>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
