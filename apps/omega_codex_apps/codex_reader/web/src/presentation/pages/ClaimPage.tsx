import { useEffect, useState } from "react";
import { Link, useNavigate, useParams } from "react-router-dom";
import { AlertTriangle, ArrowLeft, ArrowRight, FileCode2, ShieldAlert, Sparkles } from "lucide-react";
import type { ClaimCardDetail, EvidenceRecord } from "../../domain/models";
import type { NodeDetailV2, PrerequisiteChainV2 } from "../../domain/v2Models";
import { groupEvidenceRoles } from "../../domain/policies";
import { useReader } from "../context/ReaderContext";
import { EdgeTermsDrawer } from "../components/EdgeTermsDrawer";
import { EditableSvgViewer } from "../components/EditableSvgViewer";
import { LocatorHealthPanel } from "../components/LocatorHealthPanel";
import { MathText } from "../components/MathText";
import { PrerequisiteChainPanel } from "../components/PrerequisiteChainPanel";
import { StatusBadge } from "../components/StatusBadge";

export function ClaimPage() {
  const { id = "" } = useParams();
  const navigate = useNavigate();
  const { useCases, setActiveClaimId, setChatOpen } = useReader();

  const [v2Detail, setV2Detail] = useState<NodeDetailV2 | null>(null);
  const [chain, setChain] = useState<PrerequisiteChainV2 | null>(null);
  const [includeBridges, setIncludeBridges] = useState(false);
  const [v1Detail, setV1Detail] = useState<ClaimCardDetail | null>(null);
  const [selectedEdgeId, setSelectedEdgeId] = useState<string | null>(null);
  const [loading, setLoading] = useState(true);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    setActiveClaimId(id);
    const controller = new AbortController();
    setLoading(true);
    setErrorMsg(null);
    setV2Detail(null);
    setV1Detail(null);
    setChain(null);

    useCases.dagV2.getNode(id, controller.signal).then((nodeRes) => {
      if (controller.signal.aborted) return;
      if (nodeRes.ok) {
        setV2Detail(nodeRes.value);
        setLoading(false);
        return;
      }
      if (nodeRes.error.code === "NOT_FOUND") {
        setErrorMsg(nodeRes.error.message || `Claim ${id} Not Found`);
        setLoading(false);
        return;
      }
      if (nodeRes.error.code === "ABORTED") return;

      // Fallback to v1 catalog only when /api/v2 is unreachable (network error)
      useCases.getClaimCard(id).then((v1Res) => {
        if (controller.signal.aborted) return;
        setLoading(false);
        if (!v1Res.ok) {
          setErrorMsg(v1Res.error.message);
          return;
        }
        setV1Detail(v1Res.value);
      });
    });

    return () => {
      controller.abort();
    };
  }, [id, useCases, setActiveClaimId]);

  useEffect(() => {
    if (!id) return;
    const controller = new AbortController();
    useCases.dagV2.getPrerequisiteChain(id, includeBridges, controller.signal).then((chainRes) => {
      if (controller.signal.aborted) return;
      if (chainRes.ok) {
        setChain(chainRes.value);
      } else if (chainRes.error.code !== "ABORTED") {
        setChain(null);
      }
    });
    return () => {
      controller.abort();
    };
  }, [id, includeBridges, useCases.dagV2]);

  if (loading) {
    return (
      <div className="space-y-4">
        <div className="h-28 rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
        <div className="h-64 rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
      </div>
    );
  }

  if (errorMsg || (!v2Detail && !v1Detail)) {
    return (
      <div className="codex-card p-6">
        <h1 className="font-display text-2xl font-semibold">Claim Not Found</h1>
        <p className="mt-2 text-sm" style={{ color: "var(--status-open)" }}>
          {errorMsg ?? `Claim ${id} does not exist in this snapshot.`}
        </p>
        <div className="mt-4 flex gap-2">
          <Link to="/explore" className="codex-btn-ghost inline-block text-xs no-underline">
            Explore DAG
          </Link>
          <Link to="/search" className="codex-btn-ghost inline-block text-xs no-underline">
            Search snapshot
          </Link>
        </div>
      </div>
    );
  }

  // DAG v2 live view
  if (v2Detail) {
    const node = v2Detail.node;
    const allEdges = [...v2Detail.incoming_edges, ...v2Detail.outgoing_edges];

    return (
      <div className="space-y-6">
        <div className="codex-card p-6">
          <div className="flex flex-wrap items-start justify-between gap-4">
            <div>
              <div className="flex flex-wrap items-center gap-2">
                <span className="font-mono-code text-sm font-semibold" style={{ color: "var(--accent)" }}>
                  {node.id}
                </span>
                <span className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                  {node.code}
                </span>
                <span
                  className="rounded px-2 py-0.5 font-mono-code text-xs"
                  style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
                >
                  {node.bucket}
                </span>
                <span
                  className="rounded px-2 py-0.5 font-mono-code text-xs font-semibold"
                  style={{
                    backgroundColor:
                      node.gate_status === "APPROVED"
                        ? "var(--status-derived-bg)"
                        : "var(--status-owed-bg)",
                    color:
                      node.gate_status === "APPROVED"
                        ? "var(--status-derived)"
                        : "var(--status-owed)",
                  }}
                >
                  {node.gate_status}
                </span>
                <span
                  className="rounded px-2 py-0.5 font-mono-code text-xs"
                  style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
                >
                  {node.layer}
                </span>
              </div>
              <h1 className="font-display mt-2 text-3xl font-semibold">{node.title}</h1>
            </div>

            <div className="flex flex-wrap items-center gap-2">
              <button
                type="button"
                data-testid="ai-quick-launcher"
                onClick={() => {
                  setActiveClaimId(node.id);
                  setChatOpen(true);
                }}
                className="codex-btn-primary flex items-center gap-1.5 text-sm"
              >
                <Sparkles className="h-4 w-4" />
                Ask AI
              </button>
              <Link to="/explore" className="codex-btn-ghost text-sm no-underline">
                Open in Explorer
              </Link>
            </div>
          </div>

          <div
            className="mt-5 rounded-lg border p-4 text-sm leading-relaxed"
            style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
          >
            <MathText text={node.statement} fallbackFormula={`\\text{${node.id}}`} />
          </div>

          <div className="mt-5 grid grid-cols-1 gap-4 md:grid-cols-2">
            <div>
              <h2 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                Holds On (Terms)
              </h2>
              {node.holds_on.length === 0 ? (
                <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
                  No explicit holds_on terms listed on this node.
                </p>
              ) : (
                <div className="mt-2 flex flex-wrap gap-1.5">
                  {node.holds_on.map((term) => (
                    <span
                      key={term}
                      className="rounded-md border px-2 py-0.5 font-mono-code text-xs"
                      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
                    >
                      {term}
                    </span>
                  ))}
                </div>
              )}
            </div>

            <div>
              <h2 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                Defines Terms
              </h2>
              {node.defines_terms.length === 0 ? (
                <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
                  None.
                </p>
              ) : (
                <div className="mt-2 flex flex-wrap gap-1.5">
                  {node.defines_terms.map((term) => (
                    <span
                      key={term}
                      className="rounded-md px-2 py-0.5 font-mono-code text-xs"
                      style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
                    >
                      {term}
                    </span>
                  ))}
                </div>
              )}
            </div>
          </div>
        </div>

        <PrerequisiteChainPanel
          activeNodeId={node.id}
          chain={chain}
          includeNonDeductive={includeBridges}
          onToggleNonDeductive={setIncludeBridges}
          onSelectNode={(targetId) => navigate(`/claims/${encodeURIComponent(targetId)}`)}
          onAskAi={() => {
            setActiveClaimId(node.id);
            setChatOpen(true);
          }}
        />

        <EditableSvgViewer
          node={node}
          edges={allEdges}
          onSelectEdge={(edgeId) => setSelectedEdgeId(edgeId)}
        />

        <div className="codex-card p-6">
          <LocatorHealthPanel locators={node.artifacts} />
        </div>

        {/* One-hop incoming and outgoing edges */}
        <div className="grid grid-cols-1 gap-5 lg:grid-cols-2">
          <div className="codex-card p-5">
            <h2 className="flex items-center gap-2 font-display text-lg font-semibold">
              <ArrowLeft className="h-4 w-4" style={{ color: "var(--accent)" }} />
              Incoming Edges ({v2Detail.incoming_edges.length})
            </h2>
            {v2Detail.incoming_edges.length === 0 ? (
              <p className="mt-3 text-xs" style={{ color: "var(--muted)" }}>
                No incoming edges.
              </p>
            ) : (
              <ul className="mt-3 space-y-2 text-xs">
                {v2Detail.incoming_edges.map((e) => (
                  <li
                    key={e.edge_id}
                    className="rounded-lg border p-2.5"
                    style={{ borderColor: "var(--border)" }}
                  >
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <div className="flex flex-wrap items-center gap-2">
                        <Link
                          to={`/claims/${encodeURIComponent(e.from_id)}`}
                          className="font-mono-code font-semibold hover:underline"
                          style={{ color: "var(--accent)" }}
                        >
                          {e.from_id}
                        </Link>
                        <span
                          className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                          style={{
                            backgroundColor: e.is_deductive
                              ? "var(--panel-subtle)"
                              : "var(--status-owed-bg)",
                            color: e.is_deductive ? "var(--ink)" : "var(--status-owed)",
                          }}
                        >
                          {e.kind}
                        </span>
                      </div>
                      <button
                        type="button"
                        data-edge-id={e.edge_id}
                        onClick={() => setSelectedEdgeId(e.edge_id)}
                        className="codex-btn-ghost px-2 py-0.5 text-[11px]"
                      >
                        Inspect Terms Docs
                      </button>
                    </div>
                    {e.note && (
                      <p className="mt-1" style={{ color: "var(--muted)" }}>
                        {e.note}
                      </p>
                    )}
                  </li>
                ))}
              </ul>
            )}
          </div>

          <div className="codex-card p-5">
            <h2 className="flex items-center gap-2 font-display text-lg font-semibold">
              <ArrowRight className="h-4 w-4" style={{ color: "var(--accent)" }} />
              Outgoing Edges ({v2Detail.outgoing_edges.length})
            </h2>
            {v2Detail.outgoing_edges.length === 0 ? (
              <p className="mt-3 text-xs" style={{ color: "var(--muted)" }}>
                No outgoing edges.
              </p>
            ) : (
              <ul className="mt-3 space-y-2 text-xs">
                {v2Detail.outgoing_edges.map((e) => (
                  <li
                    key={e.edge_id}
                    className="rounded-lg border p-2.5"
                    style={{ borderColor: "var(--border)" }}
                  >
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <div className="flex flex-wrap items-center gap-2">
                        <Link
                          to={`/claims/${encodeURIComponent(e.to_id)}`}
                          className="font-mono-code font-semibold hover:underline"
                          style={{ color: "var(--accent)" }}
                        >
                          {e.to_id}
                        </Link>
                        <span
                          className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                          style={{
                            backgroundColor: e.is_deductive
                              ? "var(--panel-subtle)"
                              : "var(--status-owed-bg)",
                            color: e.is_deductive ? "var(--ink)" : "var(--status-owed)",
                          }}
                        >
                          {e.kind}
                        </span>
                      </div>
                      <button
                        type="button"
                        data-edge-id={e.edge_id}
                        onClick={() => setSelectedEdgeId(e.edge_id)}
                        className="codex-btn-ghost px-2 py-0.5 text-[11px]"
                      >
                        Inspect Terms Docs
                      </button>
                    </div>
                    {e.note && (
                      <p className="mt-1" style={{ color: "var(--muted)" }}>
                        {e.note}
                      </p>
                    )}
                  </li>
                ))}
              </ul>
            )}
          </div>
        </div>

        <EdgeTermsDrawer
          edgeId={selectedEdgeId}
          onClose={() => setSelectedEdgeId(null)}
          onNavigateNode={(targetId) => {
            setSelectedEdgeId(null);
            navigate(`/claims/${encodeURIComponent(targetId)}`);
          }}
        />
      </div>
    );
  }

  // Legacy v1 fallback view when /api/v2 is offline
  const detail = v1Detail!;
  const { claim, evidence, incomingEdges, outgoingEdges, termSuppliers, claimMapLinks, atlasPassages } =
    detail;

  const groupedEvidence = new Map<string, EvidenceRecord[]>();
  for (const ev of evidence) {
    const list = groupedEvidence.get(ev.role) ?? [];
    list.push(ev);
    groupedEvidence.set(ev.role, list);
  }

  const primarySourcePath =
    evidence.find((e) => e.resolvedPath && e.pathExists && e.role === "lean_file")?.resolvedPath ??
    evidence.find((e) => e.resolvedPath && e.pathExists)?.resolvedPath ??
    null;

  return (
    <div className="space-y-6">
      {/* Header card */}
      <div className="codex-card p-6">
        <div className="flex flex-wrap items-start justify-between gap-4">
          <div>
            <div className="flex flex-wrap items-center gap-2">
              <span className="font-mono-code text-sm font-semibold" style={{ color: "var(--accent)" }}>
                {claim.id}
              </span>
              <span className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                {claim.code}
              </span>
              <span
                className="rounded px-2 py-0.5 font-mono-code text-xs"
                style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
              >
                {claim.bucket}
              </span>
              <StatusBadge category={claim.statusCategory} detail={claim.statusDetail} />
              <span
                className="rounded px-2 py-0.5 font-mono-code text-xs"
                style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
              >
                Place: {claim.place}
              </span>
            </div>
            <h1 className="font-display mt-2 text-3xl font-semibold">{claim.title}</h1>
          </div>

          <div className="flex flex-wrap items-center gap-2">
            <button
              type="button"
              data-testid="ai-quick-launcher"
              onClick={() => {
                setActiveClaimId(claim.id);
                setChatOpen(true);
              }}
              className="codex-btn-primary flex items-center gap-1.5 text-sm"
            >
              <Sparkles className="h-4 w-4" />
              Ask AI
            </button>
            {primarySourcePath && (
              <Link
                to={`/source?path=${encodeURIComponent(primarySourcePath)}`}
                className="codex-btn-ghost flex items-center gap-1.5 text-sm no-underline"
              >
                <FileCode2 className="h-4 w-4" />
                Open source
              </Link>
            )}
            <Link
              to={`/claims/${encodeURIComponent(claim.id)}/obligations`}
              className="codex-btn-ghost flex items-center gap-1.5 text-sm no-underline"
            >
              <ShieldAlert className="h-4 w-4" />
              Check obligations
            </Link>
            <Link
              to={`/files?owner=${encodeURIComponent(claim.id)}`}
              className="codex-btn-ghost text-sm no-underline"
            >
              Owned files
            </Link>
            {detail.readingRung && (
              <Link
                to={`/read/${detail.readingRung}`}
                className="codex-btn-ghost text-sm no-underline"
              >
                Rung {detail.readingRung}
              </Link>
            )}
          </div>
        </div>

        <div
          className="mt-5 rounded-lg border p-4 text-sm leading-relaxed"
          style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
        >
          <MathText text={claim.statement} fallbackFormula={`\\text{${claim.id}}`} />
        </div>

        <div className="mt-5 grid grid-cols-1 gap-4 md:grid-cols-2">
          <div>
            <h2 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
              Holds On (Terms)
            </h2>
            {claim.holdsOn.length === 0 ? (
              <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
                No explicit holds_on terms listed on this node.
              </p>
            ) : (
              <div className="mt-2 flex flex-wrap gap-1.5">
                {claim.holdsOn.map((term) => {
                  const supplier = termSuppliers[term];
                  return supplier ? (
                    <Link
                      key={term}
                      to={`/claims/${encodeURIComponent(supplier)}`}
                      className="rounded-md border px-2 py-0.5 font-mono-code text-xs hover:underline"
                      style={{
                        borderColor: "var(--border)",
                        backgroundColor: "var(--panel-subtle)",
                        color: "var(--accent)",
                      }}
                      title={`Supplied by ${supplier}`}
                    >
                      {term} ← {supplier}
                    </Link>
                  ) : (
                    <span
                      key={term}
                      className="rounded-md border px-2 py-0.5 font-mono-code text-xs"
                      style={{
                        borderColor: "var(--border)",
                        backgroundColor: "var(--panel-subtle)",
                      }}
                    >
                      {term}
                    </span>
                  );
                })}
              </div>
            )}
          </div>

          <div>
            <h2 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
              Defines Terms
            </h2>
            {claim.definesTerms.length === 0 ? (
              <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
                None.
              </p>
            ) : (
              <div className="mt-2 flex flex-wrap gap-1.5">
                {claim.definesTerms.map((term) => (
                  <span
                    key={term}
                    className="rounded-md px-2 py-0.5 font-mono-code text-xs"
                    style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
                  >
                    {term}
                  </span>
                ))}
              </div>
            )}
          </div>
        </div>
      </div>

      {/* Evidence grouped across all 15 normalized artifact roles */}
      <div className="codex-card p-6">
        <h2 className="font-display text-xl font-semibold">
          Recorded Evidence ({evidence.length})
        </h2>
        <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
          Every artifact field from the committed DAG (Lean, Rust, Agda, receipts, diagnostics, and
          derivation docs). Missing paths are flagged honestly.
        </p>

        {groupedEvidence.size === 0 ? (
          <p className="mt-4 text-sm" style={{ color: "var(--muted)" }}>
            No evidence references recorded on this card.
          </p>
        ) : (
          <div className="mt-4 space-y-4">
            {Array.from(groupedEvidence.entries()).map(([role, items]) => (
              <div
                key={role}
                className="rounded-lg border p-4"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <h3 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                  {groupEvidenceRoles(role)} ({items.length})
                </h3>
                <ul className="mt-2 space-y-1.5 text-xs">
                  {items.map((ev) => (
                    <li key={ev.ordinal} className="flex flex-wrap items-center gap-2">
                      {ev.resolvedPath ? (
                        <>
                          <Link
                            to={`/source?path=${encodeURIComponent(ev.resolvedPath)}`}
                            className="font-mono-code hover:underline"
                            style={{ color: ev.pathExists ? "var(--accent)" : "var(--status-open)" }}
                          >
                            {ev.resolvedPath}
                            {ev.fragment ? `#${ev.fragment}` : ""}
                          </Link>
                          {!ev.pathExists && (
                            <span
                              className="inline-flex items-center gap-1 rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                              style={{
                                backgroundColor: "var(--status-open-bg)",
                                color: "var(--status-open)",
                              }}
                            >
                              <AlertTriangle className="h-3 w-3" /> missing in snapshot
                            </span>
                          )}
                          {ev.annotation && (
                            <span style={{ color: "var(--muted)" }}>({ev.annotation})</span>
                          )}
                        </>
                      ) : (
                        <span className="font-mono-code">{ev.symbol ?? ev.rawRef}</span>
                      )}
                    </li>
                  ))}
                </ul>
              </div>
            ))}
          </div>
        )}
      </div>

      {/* One-hop incoming and outgoing edges */}
      <div className="grid grid-cols-1 gap-5 lg:grid-cols-2">
        <div className="codex-card p-5">
          <h2 className="flex items-center gap-2 font-display text-lg font-semibold">
            <ArrowLeft className="h-4 w-4" style={{ color: "var(--accent)" }} />
            Incoming Edges ({incomingEdges.length})
          </h2>
          {incomingEdges.length === 0 ? (
            <p className="mt-3 text-xs" style={{ color: "var(--muted)" }}>
              No incoming edges.
            </p>
          ) : (
            <ul className="mt-3 space-y-2 text-xs">
              {incomingEdges.map((e) => (
                <li
                  key={e.ordinal}
                  className="rounded-lg border p-2.5"
                  style={{ borderColor: "var(--border)" }}
                >
                  <div className="flex flex-wrap items-center gap-2">
                    <Link
                      to={`/claims/${encodeURIComponent(e.fromId)}`}
                      className="font-mono-code font-semibold hover:underline"
                      style={{ color: "var(--accent)" }}
                    >
                      {e.fromId}
                    </Link>
                    <span
                      className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                      style={{
                        backgroundColor: e.isDeductive
                          ? "var(--panel-subtle)"
                          : "var(--status-owed-bg)",
                        color: e.isDeductive ? "var(--ink)" : "var(--status-owed)",
                      }}
                    >
                      {e.kind}
                    </span>
                  </div>
                  {e.note && (
                    <p className="mt-1" style={{ color: "var(--muted)" }}>
                      {e.note}
                    </p>
                  )}
                </li>
              ))}
            </ul>
          )}
        </div>

        <div className="codex-card p-5">
          <h2 className="flex items-center gap-2 font-display text-lg font-semibold">
            <ArrowRight className="h-4 w-4" style={{ color: "var(--accent)" }} />
            Outgoing Edges ({outgoingEdges.length})
          </h2>
          {outgoingEdges.length === 0 ? (
            <p className="mt-3 text-xs" style={{ color: "var(--muted)" }}>
              No outgoing edges.
            </p>
          ) : (
            <ul className="mt-3 space-y-2 text-xs">
              {outgoingEdges.map((e) => (
                <li
                  key={e.ordinal}
                  className="rounded-lg border p-2.5"
                  style={{ borderColor: "var(--border)" }}
                >
                  <div className="flex flex-wrap items-center gap-2">
                    <Link
                      to={`/claims/${encodeURIComponent(e.toId)}`}
                      className="font-mono-code font-semibold hover:underline"
                      style={{ color: "var(--accent)" }}
                    >
                      {e.toId}
                    </Link>
                    <span
                      className="rounded px-1.5 py-0.5 font-mono-code text-[11px]"
                      style={{
                        backgroundColor: e.isDeductive
                          ? "var(--panel-subtle)"
                          : "var(--status-owed-bg)",
                        color: e.isDeductive ? "var(--ink)" : "var(--status-owed)",
                      }}
                    >
                      {e.kind}
                    </span>
                  </div>
                  {e.note && (
                    <p className="mt-1" style={{ color: "var(--muted)" }}>
                      {e.note}
                    </p>
                  )}
                </li>
              ))}
            </ul>
          )}
        </div>
      </div>

      {/* Atlas Claim Map Crosswalk & Passages */}
      <div className="codex-card p-6">
        <h2 className="font-display text-xl font-semibold">
          Atlas Claim Map & Monograph Passages
        </h2>
        <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
          From <code className="font-mono-code">atlas/000-ATLAS-DAG/atlas_claim_map.yaml</code> (source
          crosswalk only; DAG status governs).
        </p>

        {claimMapLinks.length === 0 ? (
          <p className="mt-3 text-xs" style={{ color: "var(--muted)" }}>
            No claim-specific ledger link recorded in the claim map snapshot.
          </p>
        ) : (
          <div className="mt-3 flex flex-wrap gap-2">
            {claimMapLinks.map((l, idx) => (
              <span
                key={`${l.ledgerClaimId}-${idx}`}
                className="rounded-md border px-2.5 py-1 font-mono-code text-xs"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                {l.ledgerClaimId} ({l.linkStrength}
                {l.ledgerStatus ? ` · ${l.ledgerStatus}` : ""}
                {!l.hasAtlasProse ? " · no claim-specific atlas passage" : ""})
              </span>
            ))}
          </div>
        )}

        {atlasPassages.length > 0 && (
          <div className="mt-4 space-y-3">
            {atlasPassages.map((p) => (
              <div
                key={p.sourceLine}
                className="rounded-lg border p-3.5 text-xs leading-relaxed"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <div className="mb-1 font-mono-code font-semibold" style={{ color: "var(--accent)" }}>
                  atlas.md line {p.sourceLine} {p.heading ? `· ${p.heading}` : ""}
                </div>
                <p>{p.body}</p>
              </div>
            ))}
          </div>
        )}
      </div>
    </div>
  );
}
