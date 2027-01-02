import { Sparkles } from "lucide-react";
import type { PrerequisiteChainV2 } from "../../domain/v2Models";

export function PrerequisiteChainPanel({
  activeNodeId,
  chain,
  includeNonDeductive,
  onToggleNonDeductive,
  onSelectNode,
  onAskAi,
}: {
  readonly activeNodeId: string;
  readonly chain: PrerequisiteChainV2 | null;
  readonly includeNonDeductive: boolean;
  readonly onToggleNonDeductive: (next: boolean) => void;
  readonly onSelectNode: (nodeId: string) => void;
  readonly onAskAi: () => void;
}) {
  const orderedChain = chain?.prerequisiteChain ?? [activeNodeId];
  const requires = chain?.requires ?? [];
  const enables = chain?.enables ?? [];

  return (
    <div
      className="space-y-3 rounded-lg border p-3"
      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
    >
      <div className="flex flex-wrap items-center justify-between gap-2">
        <div>
          <h3 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
            Ordered Prerequisite Chain
          </h3>
          <p className="mt-0.5 font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
            Requires ({requires.length}) · Enables ({enables.length})
          </p>
        </div>

        <div className="flex items-center gap-2">
          <label className="flex items-center gap-1.5 text-[11px]" style={{ color: "var(--muted)" }}>
            <input
              type="checkbox"
              checked={includeNonDeductive}
              onChange={(e) => onToggleNonDeductive(e.target.checked)}
              className="accent-[var(--accent)]"
            />
            Include bridges
          </label>
          <button
            type="button"
            data-testid="ai-quick-launcher"
            onClick={onAskAi}
            className="codex-btn-primary flex items-center gap-1 px-2.5 py-1 text-xs"
          >
            <Sparkles className="h-3.5 w-3.5" />
            Ask AI
          </button>
        </div>
      </div>

      <ol
        data-testid="prerequisite-chain"
        aria-label="Ordered prerequisite chain"
        className="flex flex-wrap items-center gap-1.5"
      >
        {orderedChain.map((nodeId, idx) => {
          const isCurrent = nodeId === activeNodeId;
          return (
            <li key={nodeId} className="flex items-center gap-1.5">
              {idx > 0 && (
                <span className="text-xs" style={{ color: "var(--muted)" }} aria-hidden="true">
                  →
                </span>
              )}
              <button
                type="button"
                onClick={() => onSelectNode(nodeId)}
                aria-current={isCurrent ? "location" : undefined}
                className="rounded-md border px-2 py-0.5 font-mono-code text-xs transition-colors"
                style={{
                  borderColor: isCurrent ? "var(--accent)" : "var(--border)",
                  backgroundColor: isCurrent ? "var(--accent-soft)" : "var(--panel)",
                  color: isCurrent ? "var(--accent)" : "var(--ink)",
                  fontWeight: isCurrent ? 600 : 400,
                }}
              >
                {nodeId}
              </button>
            </li>
          );
        })}
      </ol>

      <div className="grid grid-cols-1 gap-2 sm:grid-cols-2">
        <div>
          <div className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
            Requires ({requires.length})
          </div>
          {requires.length === 0 ? (
            <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
              No direct upstream prerequisites.
            </p>
          ) : (
            <div className="mt-1 flex flex-wrap gap-1">
              {requires.map((reqId) => (
                <button
                  key={reqId}
                  type="button"
                  onClick={() => onSelectNode(reqId)}
                  className="rounded border px-1.5 py-0.5 font-mono-code text-[11px] hover:underline"
                  style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)", color: "var(--accent)" }}
                >
                  {reqId}
                </button>
              ))}
            </div>
          )}
        </div>

        <div>
          <div className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
            Enables ({enables.length})
          </div>
          {enables.length === 0 ? (
            <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
              No direct downstream dependents.
            </p>
          ) : (
            <div className="mt-1 flex flex-wrap gap-1">
              {enables.map((enId) => (
                <button
                  key={enId}
                  type="button"
                  onClick={() => onSelectNode(enId)}
                  className="rounded border px-1.5 py-0.5 font-mono-code text-[11px] hover:underline"
                  style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)", color: "var(--accent)" }}
                >
                  {enId}
                </button>
              ))}
            </div>
          )}
        </div>
      </div>
    </div>
  );
}
