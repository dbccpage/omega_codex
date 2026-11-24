import { useEffect, useState } from "react";
import { Link, useParams } from "react-router-dom";
import { AlertTriangle, ArrowLeft, ArrowRight, FileCode2, ShieldAlert } from "lucide-react";
import type { ClaimCardDetail, EvidenceRecord } from "../../domain/models";
import { groupEvidenceRoles } from "../../domain/policies";
import { useReader } from "../context/ReaderContext";
import { StatusBadge } from "../components/StatusBadge";

export function ClaimPage() {
  const { id = "" } = useParams();
  const { useCases, setActiveClaimId } = useReader();
  const [detail, setDetail] = useState<ClaimCardDetail | null>(null);
  const [loading, setLoading] = useState(true);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    setActiveClaimId(id);
    let alive = true;
    setLoading(true);
    setErrorMsg(null);
    useCases.getClaimCard(id).then((res) => {
      if (!alive) return;
      setLoading(false);
      if (!res.ok) {
        setErrorMsg(res.error.message);
        return;
      }
      setDetail(res.value);
    });
    return () => {
      alive = false;
    };
  }, [id, useCases, setActiveClaimId]);

  if (loading) {
    return (
      <div className="space-y-4">
        <div className="h-28 animate-pulse rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
        <div className="h-64 animate-pulse rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />
      </div>
    );
  }

  if (errorMsg || !detail) {
    return (
      <div className="codex-card p-6">
        <h1 className="font-display text-2xl font-semibold">Claim Not Found</h1>
        <p className="mt-2 text-sm" style={{ color: "var(--status-open)" }}>
          {errorMsg ?? `Claim ${id} does not exist in this snapshot.`}
        </p>
        <Link to="/search" className="codex-btn-ghost mt-4 inline-block text-xs no-underline">
          Search snapshot
        </Link>
      </div>
    );
  }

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
            {primarySourcePath && (
              <Link
                to={`/source?path=${encodeURIComponent(primarySourcePath)}`}
                className="codex-btn-primary flex items-center gap-1.5 text-sm no-underline"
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
          {claim.statement}
        </div>

        {/* Terms (holds_on and defines_terms) */}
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

      {/* Atlas Claim Map Crosswalk & Passages (absorbed from atlas/atlas_claim_map.yaml) */}
      <div className="codex-card p-6">
        <h2 className="font-display text-xl font-semibold">
          Atlas Claim Map & Monograph Passages
        </h2>
        <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
          From <code className="font-mono-code">atlas/atlas_claim_map.yaml</code> (source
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
