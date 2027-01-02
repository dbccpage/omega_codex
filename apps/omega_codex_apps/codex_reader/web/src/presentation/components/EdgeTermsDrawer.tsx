import { useEffect, useState } from "react";
import { AlertTriangle, CheckCircle2, FileCheck2, X } from "lucide-react";
import type { EdgeDetailV2 } from "../../domain/v2Models";
import { useReader } from "../context/ReaderContext";
import { LocatorHealthPanel } from "./LocatorHealthPanel";

export function EdgeTermsDrawer({
  edgeId,
  onClose,
  onNavigateNode,
}: {
  readonly edgeId: string | null;
  readonly onClose: () => void;
  readonly onNavigateNode?: (nodeId: string) => void;
}) {
  const { useCases } = useReader();
  const [detail, setDetail] = useState<EdgeDetailV2 | null>(null);
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    if (!edgeId) {
      setDetail(null);
      setErrorMsg(null);
      return;
    }
    const controller = new AbortController();
    setDetail(null);
    setErrorMsg(null);
    setLoading(true);
    useCases.dagV2.getEdge(edgeId, controller.signal).then((res) => {
      if (controller.signal.aborted) return;
      setLoading(false);
      if (!res.ok) {
        setDetail(null);
        if (res.error.code !== "ABORTED") {
          setErrorMsg(res.error.message);
        }
        return;
      }
      setDetail(res.value);
    });
    return () => {
      controller.abort();
    };
  }, [edgeId, useCases.dagV2]);

  if (!edgeId) return null;

  const edge = detail?.edge;
  const docs = detail?.edge_terms_docs ?? [];
  const diagnostics = detail?.gap_diagnostics ?? [];

  return (
    <aside
      data-testid="edge-terms-drawer"
      aria-label="Edge Terms and Evidence Inspector"
      className="fixed right-0 top-0 z-40 flex h-full w-full max-w-xl flex-col border-l shadow-2xl"
      style={{ backgroundColor: "var(--panel)", borderColor: "var(--border)" }}
    >
      <div
        className="flex items-center justify-between border-b px-5 py-3.5"
        style={{ borderColor: "var(--border)" }}
      >
        <div className="min-w-0">
          <div className="flex items-center gap-2">
            <FileCheck2 className="h-4 w-4 shrink-0" style={{ color: "var(--accent)" }} />
            <h2 className="font-display text-lg font-semibold">Edge-Terms-Evidence Inspector</h2>
          </div>
          <p className="truncate font-mono-code text-xs" style={{ color: "var(--muted)" }}>
            {edgeId}
          </p>
        </div>
        <button
          type="button"
          onClick={onClose}
          className="codex-btn-ghost p-1.5"
          aria-label="Close edge inspector"
        >
          <X className="h-4 w-4" />
        </button>
      </div>

      <div className="flex-1 space-y-4 overflow-y-auto p-5">
        {loading && (
          <p className="text-xs" style={{ color: "var(--muted)" }}>
            Loading edge transition and edge_terms_docs...
          </p>
        )}

        {errorMsg && (
          <div
            className="rounded-lg border p-3 text-xs"
            style={{
              borderColor: "var(--status-open)",
              backgroundColor: "var(--status-open-bg)",
              color: "var(--status-open)",
            }}
          >
            {errorMsg}
          </div>
        )}

        {detail && edge && (
          <>
            {/* Doubly-linked transition summary */}
            <div
              className="rounded-lg border p-3.5 text-xs"
              style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
            >
              <div className="flex flex-wrap items-center justify-between gap-2">
                <div className="flex flex-wrap items-center gap-2 font-mono-code font-semibold">
                  <button
                    type="button"
                    onClick={() => onNavigateNode?.(edge.from_id)}
                    className="hover:underline"
                    style={{ color: "var(--accent)" }}
                  >
                    {edge.from_id}
                  </button>
                  <span style={{ color: "var(--muted)" }}>↔ [Docs] ↔</span>
                  <button
                    type="button"
                    onClick={() => onNavigateNode?.(edge.to_id)}
                    className="hover:underline"
                    style={{ color: "var(--accent)" }}
                  >
                    {edge.to_id}
                  </button>
                </div>
                <span
                  className="rounded px-2 py-0.5 font-mono-code text-[11px] font-semibold"
                  style={{
                    backgroundColor:
                      detail.gate_status === "APPROVED"
                        ? "var(--status-derived-bg)"
                        : "var(--status-open-bg)",
                    color:
                      detail.gate_status === "APPROVED"
                        ? "var(--status-derived)"
                        : "var(--status-open)",
                  }}
                >
                  {detail.gate_status}
                </span>
              </div>

              <div className="mt-2 flex flex-wrap gap-2 font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
                <span>kind: {edge.kind}</span>
                <span>·</span>
                <span>{edge.is_deductive ? "deductive" : "non-deductive bridge"}</span>
                {edge.gate_receipt_sha256 && (
                  <>
                    <span>·</span>
                    <span>receipt: {edge.gate_receipt_sha256.slice(0, 12)}</span>
                  </>
                )}
              </div>

              {edge.note && (
                <p className="mt-2 leading-relaxed" style={{ color: "var(--ink)" }}>
                  {edge.note}
                </p>
              )}

              <div className="mt-2.5">
                <span className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                  terms_applied:
                </span>
                <div className="mt-1 flex flex-wrap gap-1">
                  {edge.terms_applied.length === 0 ? (
                    <span className="text-[11px]" style={{ color: "var(--muted)" }}>
                      None recorded
                    </span>
                  ) : (
                    edge.terms_applied.map((t) => (
                      <span
                        key={t}
                        className="rounded border px-1.5 py-0.5 font-mono-code text-[11px]"
                        style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)" }}
                      >
                        {t}
                      </span>
                    ))
                  )}
                </div>
              </div>
            </div>

            {/* Gap Diagnostics */}
            {diagnostics.length > 0 && (
              <div
                className="rounded-lg border p-3 text-xs"
                style={{
                  borderColor: "var(--status-open)",
                  backgroundColor: "var(--status-open-bg)",
                  color: "var(--status-open)",
                }}
              >
                <div className="flex items-center gap-1.5 font-semibold">
                  <AlertTriangle className="h-4 w-4" />
                  Edge Gap Diagnostics ({diagnostics.length})
                </div>
                <ul className="mt-1.5 list-disc space-y-1 pl-4">
                  {diagnostics.map((d, i) => (
                    <li key={i}>
                      <span className="font-mono-code font-semibold">{d.gap_kind}</span>: {d.detail}
                    </li>
                  ))}
                </ul>
              </div>
            )}

            {/* EdgeTermsDoc[] */}
            <div className="space-y-3">
              <h3 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                edge_terms_docs ({docs.length})
              </h3>
              {docs.length === 0 ? (
                <p className="text-xs" style={{ color: "var(--status-open)" }}>
                  No edge_terms_docs attached. Deductive transition cannot pass 100% approval without signed evidence documents.
                </p>
              ) : (
                docs.map((doc) => (
                  <div
                    key={doc.doc_id}
                    className="space-y-2.5 rounded-lg border p-3.5 text-xs"
                    style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)" }}
                  >
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <div>
                        <span className="font-mono-code font-semibold" style={{ color: "var(--accent)" }}>
                          {doc.doc_id}
                        </span>
                        <div className="mt-0.5 font-medium">{doc.title}</div>
                      </div>
                      <span
                        className="inline-flex items-center gap-1 rounded px-2 py-0.5 font-mono-code text-[11px] font-semibold"
                        style={{
                          backgroundColor:
                            doc.approval_status === "APPROVED"
                              ? "var(--status-derived-bg)"
                              : "var(--status-owed-bg)",
                          color:
                            doc.approval_status === "APPROVED"
                              ? "var(--status-derived)"
                              : "var(--status-owed)",
                        }}
                      >
                        {doc.approval_status === "APPROVED" && <CheckCircle2 className="h-3 w-3" />}
                        {doc.approval_status}
                      </span>
                    </div>

                    <div className="grid grid-cols-1 gap-2 sm:grid-cols-2">
                      <div>
                        <span className="text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
                          rule_ids
                        </span>
                        <div className="mt-1 flex flex-wrap gap-1">
                          {doc.rule_ids.map((r) => (
                            <span
                              key={r}
                              className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                              style={{ backgroundColor: "var(--panel-subtle)" }}
                            >
                              {r}
                            </span>
                          ))}
                        </div>
                      </div>
                      <div>
                        <span className="text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
                          terms_applied
                        </span>
                        <div className="mt-1 flex flex-wrap gap-1">
                          {doc.terms_applied.map((t) => (
                            <span
                              key={t}
                              className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                              style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
                            >
                              {t}
                            </span>
                          ))}
                        </div>
                      </div>
                    </div>

                    <div>
                      <span className="text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
                        rationale
                      </span>
                      <p className="mt-1 leading-relaxed">{doc.rationale}</p>
                    </div>

                    <div>
                      <span className="text-[11px] font-semibold uppercase" style={{ color: "var(--muted)" }}>
                        countermodels_and_excluded_scope
                      </span>
                      <ul className="mt-1 list-disc space-y-0.5 pl-4" style={{ color: "var(--muted)" }}>
                        {doc.countermodels_and_excluded_scope.map((c, idx) => (
                          <li key={idx}>{c}</li>
                        ))}
                      </ul>
                    </div>

                    <LocatorHealthPanel
                      locators={doc.witness_locators}
                      title="witness_locators"
                    />

                    <div className="font-mono-code text-[10px]" style={{ color: "var(--muted)" }}>
                      doc_sha256: {doc.doc_sha256}
                      {doc.reviewer_ref ? ` · reviewer: ${doc.reviewer_ref}` : ""}
                    </div>
                  </div>
                ))
              )}
            </div>

            {/* GateReceipt */}
            {detail.gate_receipt && (
              <div
                className="rounded-lg border p-3 text-xs"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <div className="flex items-center justify-between font-mono-code font-semibold">
                  <span>GateReceipt ({detail.gate_receipt.status})</span>
                  <span>{detail.gate_receipt.receipt_sha256.slice(0, 12)}</span>
                </div>
                <ul className="mt-2 space-y-1">
                  {detail.gate_receipt.checks.map((c) => (
                    <li key={c.name} className="flex items-center justify-between gap-2 font-mono-code text-[11px]">
                      <span>{c.name}</span>
                      <span
                        style={{
                          color:
                            c.status === "PASS" ? "var(--status-derived)" : "var(--status-open)",
                        }}
                      >
                        {c.status}
                      </span>
                    </li>
                  ))}
                </ul>
              </div>
            )}
          </>
        )}
      </div>
    </aside>
  );
}
