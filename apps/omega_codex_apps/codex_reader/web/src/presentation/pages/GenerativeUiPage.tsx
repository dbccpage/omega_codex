import { useEffect, useState } from "react";
import { useSearchParams } from "react-router-dom";
import type { NodeDetailV2 } from "../../domain/v2Models";
import { useReader } from "../context/ReaderContext";
import { MathText } from "../components/MathText";

export function GenerativeUiPage() {
  const { useCases } = useReader();
  const [searchParams] = useSearchParams();
  const claimId = searchParams.get("claim_id") ?? "DER-52";

  const [detail, setDetail] = useState<NodeDetailV2 | null>(null);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    const controller = new AbortController();
    useCases.dagV2.getNode(claimId, controller.signal).then((res) => {
      if (controller.signal.aborted) return;
      if (!res.ok) {
        if (res.error.code !== "ABORTED") setErrorMsg(res.error.message);
        return;
      }
      setDetail(res.value);
    });
    return () => controller.abort();
  }, [claimId, useCases.dagV2]);

  useEffect(() => {
    const onThemeChange = () => {
      // Semantic CSS vars respond automatically via document.documentElement[data-theme]
    };
    window.addEventListener("themechange", onThemeChange);
    return () => window.removeEventListener("themechange", onThemeChange);
  }, []);

  const node = detail?.node;

  return (
    <div className="max-h-[450px] max-w-2xl overflow-y-auto bg-transparent p-0 m-0 text-[var(--foreground)] antialiased">
      <div className="space-y-2.5 py-2 text-xs">
        <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[var(--card-border)] pb-2">
          <div className="flex items-center gap-2 font-mono-code">
            <span className="font-semibold text-[var(--primary)]">{claimId}</span>
            {node && (
              <span className="rounded bg-[var(--card)] px-1.5 py-0.5 text-[11px] text-[var(--muted-foreground)] border border-[var(--card-border)]">
                {node.bucket} · {node.gate_status}
              </span>
            )}
          </div>
          <span className="font-mono-code text-[11px] text-[var(--muted-foreground)]">
            Terms Widget
          </span>
        </div>

        {errorMsg && (
          <p className="text-xs" style={{ color: "var(--status-open, var(--error, #b91c1c))" }}>
            {errorMsg}
          </p>
        )}

        {node && (
          <>
            <div className="font-semibold text-sm text-[var(--foreground)]">{node.title}</div>
            <div className="border-b border-[var(--card-border)] pb-2 leading-relaxed text-[var(--foreground)]">
              <MathText text={node.statement} fallbackFormula={`\\text{${node.id}}`} />
            </div>

            <div className="flex flex-wrap items-center gap-1.5">
              <span className="text-[11px] font-semibold uppercase text-[var(--muted-foreground)]">
                holds_on:
              </span>
              {node.holds_on.length === 0 ? (
                <span className="text-[var(--muted-foreground)]">none</span>
              ) : (
                node.holds_on.map((t) => (
                  <span
                    key={t}
                    className="rounded border border-[var(--card-border)] px-1.5 py-0.5 font-mono-code text-[11px]"
                  >
                    {t}
                  </span>
                ))
              )}
            </div>

            {detail && (
              <div className="text-[11px] text-[var(--muted-foreground)]">
                Edges: {detail.incoming_edges.length} incoming · {detail.outgoing_edges.length} outgoing ·{" "}
                {node.artifacts.length} federated locators
              </div>
            )}
          </>
        )}
      </div>
    </div>
  );
}
