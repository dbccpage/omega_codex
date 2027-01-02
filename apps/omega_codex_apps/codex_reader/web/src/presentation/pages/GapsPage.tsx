import { useCallback, useEffect, useMemo, useState } from "react";
import { useLocation } from "react-router-dom";
import { AlertTriangle, CheckCircle2, Lock, ShieldAlert, Wrench } from "lucide-react";
import type {
  GapItemV2,
  GapKindV2,
  GapsReportV2,
  GateReceipt,
  GraphOverviewV2,
  LeaseClaimResultV2,
  ProposalRecordV2,
} from "../../domain/v2Models";
import {
  extractGateReceiptFromErrorDetails,
  isReadOnlyQueryParam,
  mergeSubjectSystems,
} from "../../domain/v2Policies";
import { useReader } from "../context/ReaderContext";

const GAP_TABS: readonly { readonly id: "all" | GapKindV2; readonly label: string }[] = [
  { id: "all", label: "All Gaps" },
  { id: "owed", label: "OWED Nodes" },
  { id: "legacy_unattested", label: "Legacy Unattested" },
  { id: "unapproved_edges", label: "Unapproved Edges" },
  { id: "broken_locators", label: "Broken Locators" },
  { id: "stale_reviews", label: "Stale SHA Reviews" },
];

export function GapsPage() {
  const { useCases } = useReader();
  const location = useLocation();
  const isReadOnly = isReadOnlyQueryParam(location.search);

  const [kindFilter, setKindFilter] = useState<"all" | GapKindV2>("all");
  const [subjectFilter, setSubjectFilter] = useState<string>("ALL");
  const [report, setReport] = useState<GapsReportV2 | null>(null);
  const [overview, setOverview] = useState<GraphOverviewV2 | null>(null);
  const [loading, setLoading] = useState(true);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  // Workbench state
  const [workbenchTarget, setWorkbenchTarget] = useState<string | null>(null);
  const [proposalMode, setProposalMode] = useState<"node" | "edge">("edge");
  const [agentId, setAgentId] = useState("curator-ui-01");
  const [queueKind, setQueueKind] = useState("Q4");
  const [leaseResult, setLeaseResult] = useState<LeaseClaimResultV2 | null>(null);

  // Node proposal fields
  const [nodeId, setNodeId] = useState("");
  const [nodeTitle, setNodeTitle] = useState("");
  const [nodeStatement, setNodeStatement] = useState("");
  const [nodeHoldsOn, setNodeHoldsOn] = useState("S0_lean_core_host");

  // Edge proposal fields
  const [edgeFromId, setEdgeFromId] = useState("DER-102");
  const [edgeToId, setEdgeToId] = useState("");
  const [edgeKind, setEdgeKind] = useState("derives");
  const [edgeNote, setEdgeNote] = useState("");
  const [edgeTerms, setEdgeTerms] = useState("S0_lean_core_host");
  const [docId, setDocId] = useState("DOC-CURATION-01");
  const [docRationale, setDocRationale] = useState("Curator terms-evidence justification.");
  const [docCountermodel, setDocCountermodel] = useState("Outside declared finite closure.");

  const [submitting, setSubmitting] = useState(false);
  const [workbenchMsg, setWorkbenchMsg] = useState<string | null>(null);
  const [proposalResult, setProposalResult] = useState<ProposalRecordV2 | null>(null);
  const [verifyReceipt, setVerifyReceipt] = useState<GateReceipt | null>(null);

  const loadGaps = useCallback(() => {
    const controller = new AbortController();
    setLoading(true);
    setErrorMsg(null);
    Promise.all([
      useCases.dagV2.getGaps(
        {
          limit: 200,
          kind: kindFilter === "all" ? undefined : kindFilter,
          subject: subjectFilter === "ALL" ? undefined : subjectFilter,
        },
        controller.signal
      ),
      useCases.dagV2.getOverview({ limit: 1000 }, controller.signal),
    ]).then(([gapsRes, ovRes]) => {
      if (controller.signal.aborted) return;
      setLoading(false);
      if (!gapsRes.ok) {
        if (gapsRes.error.code !== "ABORTED") setErrorMsg(gapsRes.error.message);
        return;
      }
      setReport(gapsRes.value);
      if (ovRes.ok) setOverview(ovRes.value);
    });
    return () => controller.abort();
  }, [useCases.dagV2, kindFilter, subjectFilter]);

  useEffect(() => {
    return loadGaps();
  }, [loadGaps]);

  const mergedGaps = useMemo((): readonly GapItemV2[] => {
    const list = [...(report?.gaps ?? [])];
    const seenTargets = new Set(list.map((g) => `${g.gap_kind}::${g.target_id}`));
    if (overview && (kindFilter === "all" || kindFilter === "owed")) {
      for (const node of overview.nodes) {
        if (node.gate_status === "OWED" || node.bucket === "OWED") {
          const key = `OWED::${node.id}`;
          if (!seenTargets.has(key)) {
            seenTargets.add(key);
            list.push({
              gap_kind: "OWED",
              target_id: node.id,
              detail: `${node.title} (${node.bucket} · ${node.status_detail})`,
            });
          }
        }
      }
    }
    return list;
  }, [report?.gaps, overview, kindFilter]);

  const subjectSystems = useMemo(
    () => mergeSubjectSystems(overview?.subject_systems ?? []),
    [overview?.subject_systems]
  );

  function openFixWorkbench(targetId: string) {
    if (isReadOnly) return;
    setWorkbenchTarget(targetId);
    setNodeId(targetId);
    setEdgeToId(targetId);
    setEdgeNote(`Remediate gap on ${targetId}`);
    setProposalResult(null);
    setVerifyReceipt(null);
    setWorkbenchMsg(null);
  }

  async function handleClaimLease() {
    if (isReadOnly || !workbenchTarget) return;
    setSubmitting(true);
    setWorkbenchMsg(null);
    const res = await useCases.dagV2.claimLease({
      target_id: workbenchTarget,
      queue: queueKind,
      agent_id: agentId.trim() || "curator-ui-01",
      snapshot_revision: report?.snapshot_version ?? "rev-0001",
      ttl_seconds: 300,
    });
    setSubmitting(false);
    if (!res.ok) {
      setWorkbenchMsg(`Lease error (${res.error.code}): ${res.error.message}`);
      return;
    }
    setLeaseResult(res.value);
    setWorkbenchMsg(`Claimed ${res.value.queue} lease ${res.value.lease_id.slice(0, 12)} until ${res.value.expires_at_utc}.`);
  }

  async function handleStageProposal(e: React.FormEvent) {
    e.preventDefault();
    if (isReadOnly) return;
    setSubmitting(true);
    setWorkbenchMsg(null);
    setVerifyReceipt(null);
    const snapshotRev = report?.snapshot_version ?? "rev-0001";
    const leaseToken = leaseResult?.claim_id === workbenchTarget ? leaseResult.lease_token : undefined;

    if (proposalMode === "node") {
      const holds = nodeHoldsOn
        .split(",")
        .map((s) => s.trim())
        .filter(Boolean);
      const res = await useCases.dagV2.proposeNode({
        id: nodeId.trim(),
        code: `O7.${nodeId.trim()}`,
        title: nodeTitle.trim() || `Gap Remediation for ${nodeId.trim()}`,
        statement: nodeStatement.trim() || `Candidate node staged via Gap Workbench for ${nodeId.trim()}.`,
        holds_on: holds,
        defines_terms: [],
        subjects: [{ system: "MSC2020", code: "68Q45" }],
        snapshot_revision: snapshotRev,
        actor_ref: agentId.trim() || "curator-ui-01",
        ...(leaseToken ? { lease_token: leaseToken } : {}),
      });
      setSubmitting(false);
      if (!res.ok) {
        setWorkbenchMsg(`Node proposal failed (${res.error.code}): ${res.error.message}`);
        return;
      }
      setProposalResult(res.value);
      setWorkbenchMsg(
        `Staged node proposal ${res.value.proposal_id} (${res.value.gate_status}, AuthorityEffect: ${res.value.authority_effect}).`
      );
      return;
    }

    const termsList = edgeTerms
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    const res = await useCases.dagV2.proposeEdge({
      from_id: edgeFromId.trim(),
      to_id: edgeToId.trim(),
      kind: edgeKind,
      note: edgeNote.trim() || `Gap remediation transition ${edgeFromId.trim()} -> ${edgeToId.trim()}`,
      terms_applied: termsList,
      edge_terms_docs: [
        {
          doc_id: docId.trim() || "DOC-CURATION-01",
          title: `Terms Evidence for ${edgeFromId.trim()} -> ${edgeToId.trim()}`,
          rule_ids: ["RULE-TERMS-01"],
          terms_applied: termsList,
          rationale: docRationale.trim(),
          countermodels_and_excluded_scope: [docCountermodel.trim()],
          witness_locators: [],
          approval_status: "PENDING",
        },
      ],
      snapshot_revision: snapshotRev,
      actor_ref: agentId.trim() || "curator-ui-01",
      ...(leaseToken ? { lease_token: leaseToken } : {}),
    });
    setSubmitting(false);
    if (!res.ok) {
      setWorkbenchMsg(`Edge proposal failed (${res.error.code}): ${res.error.message}`);
      return;
    }
    setProposalResult(res.value);
    setWorkbenchMsg(
      `Staged edge proposal ${res.value.proposal_id} (${res.value.gate_status}, AuthorityEffect: ${res.value.authority_effect}).`
    );
  }

  async function handleVerifyProposal() {
    if (isReadOnly || !proposalResult) return;
    setSubmitting(true);
    setVerifyReceipt(null);
    const res = await useCases.dagV2.verifyProposal(proposalResult.proposal_id);
    setSubmitting(false);
    if (!res.ok) {
      const receipt = extractGateReceiptFromErrorDetails(res.error.details);
      if (receipt) {
        setVerifyReceipt(receipt);
      }
      setWorkbenchMsg(`Gate verification (${res.error.code}): ${res.error.message}`);
      return;
    }
    setProposalResult(res.value);
    setVerifyReceipt(res.value.gate_receipt ?? null);
    setWorkbenchMsg(`Gate verification completed: ${res.value.gate_receipt?.status ?? res.value.gate_status}.`);
  }

  const displayedReceipt = verifyReceipt ?? proposalResult?.gate_receipt ?? null;

  return (
    <div className="space-y-6">
      <div className="flex flex-wrap items-end justify-between gap-4">
        <div>
          <div className="flex flex-wrap items-center gap-2">
            <h1 className="font-display text-3xl font-semibold">Gap Finder & Curation Workbench</h1>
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
            Inspect OWED nodes, legacy unattested items, unapproved edge_terms_docs, broken artifact locators, and stale SHA reviews.
          </p>
        </div>

        {report && (
          <div className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
            Snapshot {report.snapshot_version} (seq {report.snapshot_seq})
          </div>
        )}
      </div>

      {/* KPI Summary Cards */}
      {report && (
        <div className="grid grid-cols-2 gap-3 sm:grid-cols-5">
          {[
            ["OWED Nodes", report.counts.owed_nodes ?? report.owed_nodes.length],
            ["Legacy Unattested", report.counts.legacy_unattested_nodes ?? report.legacy_unattested_nodes.length],
            ["Unapproved Edges", report.counts.unapproved_edges ?? report.unapproved_edges.length],
            ["Broken Locators", report.counts.broken_locators ?? report.broken_locators.length],
            ["Stale Reviews", report.counts.stale_statement_reviews ?? report.stale_statement_reviews.length],
          ].map(([label, val]) => (
            <div key={String(label)} className="codex-card p-3.5">
              <div className="text-[11px] font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
                {label}
              </div>
              <div className="mt-1 font-mono-code text-2xl font-semibold">{val}</div>
            </div>
          ))}
        </div>
      )}

      {/* Filter Bar (z-30) */}
      <div className="codex-card relative z-30 flex flex-wrap items-center justify-between gap-3 p-4">
        <div className="flex flex-wrap gap-1.5">
          {GAP_TABS.map((tab) => {
            const active = kindFilter === tab.id;
            return (
              <button
                key={tab.id}
                type="button"
                onClick={() => setKindFilter(tab.id)}
                className="rounded-md border px-2.5 py-1 text-xs font-medium transition-colors"
                style={{
                  borderColor: active ? "var(--accent)" : "var(--border)",
                  backgroundColor: active ? "var(--accent-soft)" : "var(--panel)",
                  color: active ? "var(--accent)" : "var(--muted)",
                }}
              >
                {tab.label}
              </button>
            );
          })}
        </div>

        <select
          aria-label="Gap subject filter"
          value={subjectFilter}
          onChange={(e) => setSubjectFilter(e.target.value)}
          className="codex-input text-xs"
        >
          <option value="ALL">All Subject Systems</option>
          {subjectSystems.map((s) => (
            <option key={s.system} value={s.system}>
              {s.system} — {s.domain}
            </option>
          ))}
        </select>
      </div>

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

      {/* Gap Table */}
      <div className="codex-card overflow-x-auto">
        <table className="w-full border-collapse text-left text-xs">
          <thead
            className="sticky top-0 z-10 border-b"
            style={{ backgroundColor: "var(--panel-subtle)", borderColor: "var(--border)" }}
          >
            <tr>
              <th className="px-4 py-2.5 font-semibold">Gap Kind</th>
              <th className="px-4 py-2.5 font-semibold">Target ID</th>
              <th className="px-4 py-2.5 font-semibold">Diagnostic Detail</th>
              <th className="px-4 py-2.5 text-right font-semibold">Action</th>
            </tr>
          </thead>
          <tbody>
            {loading ? (
              <tr>
                <td colSpan={4} className="px-4 py-6 text-center" style={{ color: "var(--muted)" }}>
                  Loading gap diagnostics...
                </td>
              </tr>
            ) : mergedGaps.length === 0 ? (
              <tr>
                <td colSpan={4} className="px-4 py-6 text-center" style={{ color: "var(--muted)" }}>
                  No gaps reported for this filter.
                </td>
              </tr>
            ) : (
              mergedGaps.map((g, idx) => (
                <tr
                  key={`${g.gap_kind}-${g.target_id}-${idx}`}
                  className="border-b transition-colors hover:bg-[var(--panel-subtle)]"
                  style={{ borderColor: "var(--border)" }}
                >
                  <td className="px-4 py-2.5 font-mono-code font-semibold" style={{ color: "var(--status-owed)" }}>
                    <span className="inline-flex items-center gap-1">
                      <AlertTriangle className="h-3.5 w-3.5" />
                      {g.gap_kind}
                    </span>
                  </td>
                  <td className="px-4 py-2.5 font-mono-code font-semibold" style={{ color: "var(--accent)" }}>
                    {g.target_id}
                  </td>
                  <td className="px-4 py-2.5">{g.detail}</td>
                  <td className="px-4 py-2.5 text-right">
                    <button
                      type="button"
                      disabled={isReadOnly}
                      onClick={() => openFixWorkbench(g.target_id)}
                      className="codex-btn-ghost inline-flex items-center gap-1 px-2.5 py-1 text-xs"
                    >
                      <Wrench className="h-3 w-3" />
                      Fix / Fill Missing Gap
                    </button>
                  </td>
                </tr>
              ))
            )}
          </tbody>
        </table>
      </div>

      {/* Fix / Fill Missing Gap Workbench (omitted in ?mode=readonly so "Submit Proposal" never appears) */}
      {!isReadOnly && workbenchTarget && (
        <div className="codex-card space-y-4 p-5">
          <div className="flex flex-wrap items-center justify-between gap-3">
            <div>
              <h2 className="font-display text-xl font-semibold">
                Fix / Fill Missing Gap — <span className="font-mono-code">{workbenchTarget}</span>
              </h2>
              <p className="text-xs" style={{ color: "var(--muted)" }}>
                All staged items enter as <code className="font-mono-code">QUARANTINED_UNVERIFIED</code> (AuthorityEffect: None) until verified by the sovereign gate.
              </p>
            </div>
            <button
              type="button"
              onClick={() => setWorkbenchTarget(null)}
              className="codex-btn-ghost text-xs"
            >
              Close Workbench
            </button>
          </div>

          {/* Lease Claim Controls */}
          <div
            className="flex flex-wrap items-end gap-3 rounded-lg border p-3 text-xs"
            style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
          >
            <div>
              <label htmlFor="lease-agent" className="mb-1 block font-semibold" style={{ color: "var(--muted)" }}>
                Curator / Agent ID
              </label>
              <input
                id="lease-agent"
                type="text"
                value={agentId}
                onChange={(e) => setAgentId(e.target.value)}
                className="codex-input py-1 text-xs"
              />
            </div>
            <div>
              <label htmlFor="lease-queue" className="mb-1 block font-semibold" style={{ color: "var(--muted)" }}>
                Queue (Q1–Q4)
              </label>
              <select
                id="lease-queue"
                value={queueKind}
                onChange={(e) => setQueueKind(e.target.value)}
                className="codex-input py-1 text-xs"
              >
                <option value="Q1">Q1</option>
                <option value="Q2">Q2</option>
                <option value="Q3">Q3</option>
                <option value="Q4">Q4</option>
              </select>
            </div>
            <button
              type="button"
              disabled={submitting}
              onClick={handleClaimLease}
              className="codex-btn-ghost text-xs"
            >
              Claim Lease
            </button>
            {leaseResult && (
              <span className="font-mono-code text-[11px]" style={{ color: "var(--status-derived)" }}>
                Lease active: {leaseResult.lease_id.slice(0, 10)}
              </span>
            )}
          </div>

          {/* Proposal Form */}
          <form onSubmit={handleStageProposal} className="space-y-3 text-xs">
            <div className="flex items-center gap-3">
              <label className="flex items-center gap-1.5 font-medium">
                <input
                  type="radio"
                  name="proposalMode"
                  checked={proposalMode === "edge"}
                  onChange={() => setProposalMode("edge")}
                />
                Stage Edge + edge_terms_docs
              </label>
              <label className="flex items-center gap-1.5 font-medium">
                <input
                  type="radio"
                  name="proposalMode"
                  checked={proposalMode === "node"}
                  onChange={() => setProposalMode("node")}
                />
                Stage Candidate Node
              </label>
            </div>

            {proposalMode === "node" ? (
              <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
                <div>
                  <label className="mb-1 block font-semibold">Node ID</label>
                  <input
                    type="text"
                    required
                    value={nodeId}
                    onChange={(e) => setNodeId(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
                <div>
                  <label className="mb-1 block font-semibold">Title</label>
                  <input
                    type="text"
                    required
                    value={nodeTitle}
                    onChange={(e) => setNodeTitle(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
                <div className="sm:col-span-2">
                  <label className="mb-1 block font-semibold">Statement</label>
                  <textarea
                    rows={2}
                    required
                    value={nodeStatement}
                    onChange={(e) => setNodeStatement(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
                <div className="sm:col-span-2">
                  <label className="mb-1 block font-semibold">holds_on Terms (comma-separated)</label>
                  <input
                    type="text"
                    value={nodeHoldsOn}
                    onChange={(e) => setNodeHoldsOn(e.target.value)}
                    className="codex-input w-full font-mono-code"
                  />
                </div>
              </div>
            ) : (
              <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
                <div>
                  <label className="mb-1 block font-semibold">from_id</label>
                  <input
                    type="text"
                    required
                    value={edgeFromId}
                    onChange={(e) => setEdgeFromId(e.target.value)}
                    className="codex-input w-full font-mono-code"
                  />
                </div>
                <div>
                  <label className="mb-1 block font-semibold">to_id</label>
                  <input
                    type="text"
                    required
                    value={edgeToId}
                    onChange={(e) => setEdgeToId(e.target.value)}
                    className="codex-input w-full font-mono-code"
                  />
                </div>
                <div>
                  <label className="mb-1 block font-semibold">Edge Kind</label>
                  <select
                    value={edgeKind}
                    onChange={(e) => setEdgeKind(e.target.value)}
                    className="codex-input w-full"
                  >
                    <option value="derives">derives</option>
                    <option value="supplies_terms">supplies_terms</option>
                    <option value="extends_to">extends_to</option>
                    <option value="discharges">discharges</option>
                    <option value="motivates_bridge">motivates_bridge</option>
                  </select>
                </div>
                <div>
                  <label className="mb-1 block font-semibold">terms_applied (comma-separated)</label>
                  <input
                    type="text"
                    value={edgeTerms}
                    onChange={(e) => setEdgeTerms(e.target.value)}
                    className="codex-input w-full font-mono-code"
                  />
                </div>
                <div className="sm:col-span-2">
                  <label className="mb-1 block font-semibold">Transition Note (required)</label>
                  <input
                    type="text"
                    required
                    value={edgeNote}
                    onChange={(e) => setEdgeNote(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
                <div>
                  <label className="mb-1 block font-semibold">EdgeTermsDoc ID</label>
                  <input
                    type="text"
                    required
                    value={docId}
                    onChange={(e) => setDocId(e.target.value)}
                    className="codex-input w-full font-mono-code"
                  />
                </div>
                <div>
                  <label className="mb-1 block font-semibold">Countermodels & Excluded Scope</label>
                  <input
                    type="text"
                    required
                    value={docCountermodel}
                    onChange={(e) => setDocCountermodel(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
                <div className="sm:col-span-2">
                  <label className="mb-1 block font-semibold">Terms Rationale</label>
                  <textarea
                    rows={2}
                    required
                    value={docRationale}
                    onChange={(e) => setDocRationale(e.target.value)}
                    className="codex-input w-full"
                  />
                </div>
              </div>
            )}

            <div className="flex flex-wrap items-center gap-2 pt-1">
              <button type="submit" disabled={submitting} className="codex-btn-primary text-xs">
                {submitting ? "Staging..." : "Submit Proposal (Quarantined)"}
              </button>
              {proposalResult && (
                <button
                  type="button"
                  disabled={submitting}
                  onClick={handleVerifyProposal}
                  className="codex-btn-ghost flex items-center gap-1 text-xs"
                >
                  <ShieldAlert className="h-3.5 w-3.5" />
                  Verify via Sovereign Gate
                </button>
              )}
            </div>
          </form>

          {workbenchMsg && (
            <div
              className="rounded-lg border p-3 text-xs"
              style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
            >
              {workbenchMsg}
            </div>
          )}

          {displayedReceipt && (
            <div
              data-testid="gate-receipt-panel"
              className="space-y-2 rounded-lg border p-3 text-xs"
              style={{
                borderColor:
                  displayedReceipt.status === "PASS" ? "var(--border)" : "var(--status-open)",
                backgroundColor: "var(--panel-subtle)",
              }}
            >
              <div className="flex flex-wrap items-center justify-between gap-2 font-mono-code font-semibold">
                <span
                  className="inline-flex items-center gap-1.5"
                  style={{
                    color:
                      displayedReceipt.status === "PASS"
                        ? "var(--status-derived)"
                        : "var(--status-open)",
                  }}
                >
                  {displayedReceipt.status === "PASS" ? (
                    <CheckCircle2 className="h-4 w-4" />
                  ) : (
                    <ShieldAlert className="h-4 w-4" />
                  )}
                  GateReceipt: {displayedReceipt.status}
                </span>
                {displayedReceipt.receipt_sha256 && (
                  <span style={{ color: "var(--muted)" }}>
                    receipt_sha256: {displayedReceipt.receipt_sha256}
                  </span>
                )}
              </div>
              {displayedReceipt.checks.length > 0 && (
                <ul className="space-y-1 border-t pt-2" style={{ borderColor: "var(--border)" }}>
                  {displayedReceipt.checks.map((c, idx) => (
                    <li
                      key={`${c.name}-${idx}`}
                      className="flex flex-wrap items-start justify-between gap-2 font-mono-code text-[11px]"
                    >
                      <div>
                        <span className="font-semibold">{c.name}</span>
                        {c.detail && (
                          <span className="ml-2 font-sans" style={{ color: "var(--muted)" }}>
                            {c.detail}
                          </span>
                        )}
                      </div>
                      <span
                        className="font-semibold"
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
              )}
            </div>
          )}
        </div>
      )}
    </div>
  );
}
