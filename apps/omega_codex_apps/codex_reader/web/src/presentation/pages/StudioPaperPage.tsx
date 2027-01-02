import { useState } from "react";
import { useLocation } from "react-router-dom";
import { FileText, Lock, Play } from "lucide-react";
import type { PaperCompileResultV2 } from "../../domain/v2Models";
import { isReadOnlyQueryParam } from "../../domain/v2Policies";
import { useReader } from "../context/ReaderContext";

export function StudioPaperPage() {
  const { useCases } = useReader();
  const location = useLocation();
  const isReadOnly = isReadOnlyQueryParam(location.search);
  const [dagIdsInput, setDagIdsInput] = useState("OWE-01, DER-52, DER-102");
  const [allowConditional, setAllowConditional] = useState(false);
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);
  const [result, setResult] = useState<PaperCompileResultV2 | null>(null);

  async function handleCompile(e: React.FormEvent) {
    e.preventDefault();
    if (isReadOnly) return;
    const dagIds = dagIdsInput
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    if (dagIds.length === 0) return;

    setLoading(true);
    setErrorMsg(null);
    const res = await useCases.dagV2.compilePaper({
      dag_ids: dagIds,
      allow_conditional: allowConditional,
    });
    setLoading(false);
    if (!res.ok) {
      setErrorMsg(res.error.message);
      return;
    }
    setResult(res.value);
  }

  return (
    <div className="space-y-6">
      <div>
        <div className="flex flex-wrap items-center gap-2">
          <h1 className="font-display text-3xl font-semibold">Paper-from-DAG Compiler Studio</h1>
          {isReadOnly && (
            <span
              data-testid="readonly-badge"
              className="inline-flex items-center gap-1 rounded-md px-2.5 py-0.5 font-mono-code text-xs font-semibold"
              style={{ backgroundColor: "var(--status-owed-bg)", color: "var(--status-owed)" }}
            >
              <Lock className="h-3.5 w-3.5" />
              Read-Only Mode
            </span>
          )}
        </div>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Compile a curated subgraph of DAG v2 IDs into a 6-section manuscript, 5-field claim cards, claim ledger, Lean totality census, and 52-point Zenodo deposit bundle.
        </p>
      </div>

      <form onSubmit={handleCompile} className="codex-card space-y-4 p-5 text-xs">
        <div>
          <label htmlFor="paper-dag-ids" className="mb-1 block font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
            Subgraph DAG IDs (comma-separated)
          </label>
          <input
            id="paper-dag-ids"
            type="text"
            value={dagIdsInput}
            onChange={(e) => setDagIdsInput(e.target.value)}
            className="codex-input w-full font-mono-code"
          />
        </div>

        <label className="flex items-center gap-2">
          <input
            type="checkbox"
            checked={allowConditional}
            onChange={(e) => setAllowConditional(e.target.checked)}
            className="accent-[var(--accent)]"
          />
          <span>
            Allow conditional compilation when an <code className="font-mono-code">OWED</code> dependency is present (blocks <code className="font-mono-code">ESTABLISHED</code> strength)
          </span>
        </label>

        <button
          type="submit"
          disabled={loading || isReadOnly}
          className="codex-btn-primary inline-flex items-center gap-1.5 text-xs"
        >
          <Play className="h-3.5 w-3.5" />
          {loading ? "Compiling Paper..." : "Compile Paper Subgraph"}
        </button>
      </form>

      {errorMsg && (
        <div
          className="rounded-lg border p-4 text-xs"
          style={{
            borderColor: "var(--status-owed)",
            backgroundColor: "var(--status-owed-bg)",
            color: "var(--status-owed)",
          }}
        >
          {errorMsg}
        </div>
      )}

      {result && (
        <div className="codex-card space-y-4 p-5 text-xs">
          <div className="flex flex-wrap items-center justify-between gap-2">
            <div className="flex items-center gap-2 font-mono-code font-semibold">
              <FileText className="h-4 w-4" style={{ color: "var(--accent)" }} />
              <span>Paper ID: {result.paper_id}</span>
            </div>
            {result.lean_census && (
              <span className="font-mono-code" style={{ color: "var(--muted)" }}>
                Lean Census: {result.lean_census.theorems_checked} theorems · {result.lean_census.sorry_count} sorry
              </span>
            )}
          </div>

          <div className="space-y-2">
            <h2 className="font-display text-lg font-semibold">Compiled Sections ({result.sections.length})</h2>
            {result.sections.map((sec, idx) => (
              <div
                key={idx}
                className="rounded-lg border p-3"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <div className="font-semibold">{sec.title}</div>
                <p className="mt-1 whitespace-pre-wrap" style={{ color: "var(--muted)" }}>
                  {sec.markdown ?? sec.content ?? ""}
                </p>
              </div>
            ))}
          </div>

          <div className="space-y-2">
            <h2 className="font-display text-lg font-semibold">5-Field Claim Cards ({result.claim_cards.length})</h2>
            <div className="grid grid-cols-1 gap-2 md:grid-cols-2">
              {result.claim_cards.map((card) => (
                <div
                  key={card.claim_id}
                  className="rounded-lg border p-3"
                  style={{ borderColor: "var(--border)" }}
                >
                  <div className="flex items-center justify-between font-mono-code font-semibold">
                    <span style={{ color: "var(--accent)" }}>{card.claim_id}</span>
                    <span>{card.claim_strength}</span>
                  </div>
                  <div className="mt-1" style={{ color: "var(--muted)" }}>
                    holds_on: {card.holds_on.join(", ") || "none"}
                  </div>
                  <div className="mt-1" style={{ color: "var(--muted)" }}>
                    countermodel: {card.countermodel}
                  </div>
                </div>
              ))}
            </div>
          </div>
        </div>
      )}
    </div>
  );
}
