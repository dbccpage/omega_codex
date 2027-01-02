"""G3 impact closures, packet budget, and atomic snapshot tests.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys


from omega_engine_applications.omega_codex_apps.codex_reader.chat_api.domain.v2_models import ContextPacketRequest, estimate_tokens
from omega_engine_applications.omega_codex_apps.codex_reader.chat_api.infrastructure.dag_v2_store_adapter import ShardedDagV2ReadAdapter
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import TokenBudget, packet_wire_size
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    GraphPatchDelta,
    OmissionManifestRegistry,
    ProposalPatch,
    assemble_evidence_packet,
    check_summary_compression_sufficiency,
    compute_artifact_reproduction_closure,
    compute_backward_support_closure,
    compute_forward_impact_closure,
    extract_symbol_line_spans,
    validate_joint_proposals,
    validate_snapshot_full,
    validate_snapshot_incremental,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.atomic_snapshot_store import AtomicSnapshotStore

REPO_ROOT = Path(__file__).resolve().parents[5]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()




def test_g3_t4_separated_closures_incremental_equivalence_and_joint_cycle() -> None:
    """T4: Backward/forward/reproduction closures, remote cycle, distant supplier edit, unrelated addition, and joint union cycle."""
    base_nodes = {
        "SUP-1": {
            "id": "SUP-1",
            "bucket": "OWED",
            "holds_on": ["T1"],
            "defines_terms": ["T1"],
            "outgoing_edge_ids": ["E1", "E_DIST"],
            "incoming_edge_ids": [],
            "artifacts": [{"kind": "local_disk", "path": "docs/sup1.md"}],
        },
        "A": {
            "id": "A",
            "bucket": "DERIVED",
            "holds_on": ["T1"],
            "defines_terms": [],
            "outgoing_edge_ids": ["E2"],
            "incoming_edge_ids": ["E1"],
            "artifacts": [{"kind": "lean_decl", "file": "lean4/A.lean"}],
        },
        "B": {
            "id": "B",
            "bucket": "DERIVED",
            "holds_on": ["T1"],
            "defines_terms": [],
            "outgoing_edge_ids": ["E3"],
            "incoming_edge_ids": ["E2"],
            "artifacts": [{"kind": "lean_decl", "file": "lean4/B.lean"}],
        },
        "C": {
            "id": "C",
            "bucket": "DERIVED",
            "holds_on": ["T1"],
            "defines_terms": [],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": ["E3"],
            "artifacts": [{"kind": "lean_decl", "file": "lean4/C.lean"}],
        },
        "DISTANT": {
            "id": "DISTANT",
            "bucket": "DERIVED",
            "holds_on": ["T1"],
            "defines_terms": [],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": ["E_DIST"],
            "artifacts": [{"kind": "rust_check", "file": "code/rust/dist.rs"}],
        },
    }
    base_edges = {
        "E1": {"edge_id": "E1", "from_id": "SUP-1", "to_id": "A", "kind": "supplies_terms", "is_deductive": True},
        "E2": {"edge_id": "E2", "from_id": "A", "to_id": "B", "kind": "derives", "is_deductive": True},
        "E3": {"edge_id": "E3", "from_id": "B", "to_id": "C", "kind": "derives", "is_deductive": True},
        "E_DIST": {"edge_id": "E_DIST", "from_id": "SUP-1", "to_id": "DISTANT", "kind": "supplies_terms", "is_deductive": True},
    }

    # 1. Three separated closures
    b_nodes, _ = compute_backward_support_closure(target_ids=("C",), nodes=base_nodes, edges=base_edges)
    assert b_nodes == frozenset({"SUP-1", "A", "B", "C"})
    assert "DISTANT" not in b_nodes

    f_nodes = compute_forward_impact_closure(changed_node_ids=("SUP-1",), nodes=base_nodes, edges=base_edges)
    assert "DISTANT" in f_nodes and "C" in f_nodes

    repro = compute_artifact_reproduction_closure(changed_artifact_paths=("lean4/B.lean",), nodes=base_nodes)
    assert repro == frozenset({"B"})

    # 2. Remote cycle C -> A closes A -> B -> C -> A: incremental & full both reject
    c_mod = {**base_nodes["C"], "outgoing_edge_ids": ["E_CYC"]}
    a_mod = {**base_nodes["A"], "incoming_edge_ids": ["E1", "E_CYC"]}
    cyc_delta = GraphPatchDelta(
        patch_id="P-CYC",
        upsert_nodes={"C": c_mod, "A": a_mod},
        upsert_edges={"E_CYC": {"edge_id": "E_CYC", "from_id": "C", "to_id": "A", "kind": "derives", "is_deductive": True}},
    )
    inc_cyc = validate_snapshot_incremental(base_nodes, base_edges, cyc_delta)
    full_cyc = validate_snapshot_full(
        {**base_nodes, "C": c_mod, "A": a_mod},
        {**base_edges, "E_CYC": cyc_delta.upsert_edges["E_CYC"]},
    )
    assert inc_cyc.valid is False and full_cyc.valid is False
    assert inc_cyc.cycle_nodes == full_cyc.cycle_nodes == ("A", "B", "C")

    # 3. Term-supplier edit dropping T1 breaks distant consumer DISTANT
    sup_dropped = {**base_nodes["SUP-1"], "defines_terms": [], "holds_on": []}
    sup_delta = GraphPatchDelta(patch_id="P-SUP", upsert_nodes={"SUP-1": sup_dropped}, upsert_edges={})
    inc_sup = validate_snapshot_incremental(base_nodes, base_edges, sup_delta)
    full_sup = validate_snapshot_full({**base_nodes, "SUP-1": sup_dropped}, base_edges)
    assert inc_sup.valid is False and full_sup.valid is False
    assert "DISTANT" in inc_sup.unsupplied_term_nodes
    assert inc_sup.unsupplied_term_nodes == full_sup.unsupplied_term_nodes

    # 4. Unrelated record addition -> identical valid judgment with strictly less artifact work
    unrel_node = {
        "id": "OWE-UNREL",
        "bucket": "OWED",
        "holds_on": ["T_UNREL"],
        "defines_terms": ["T_UNREL"],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [],
    }
    unrel_delta = GraphPatchDelta(patch_id="P-UNREL", upsert_nodes={"OWE-UNREL": unrel_node}, upsert_edges={})
    inc_unrel = validate_snapshot_incremental(base_nodes, base_edges, unrel_delta)
    full_unrel = validate_snapshot_full({**base_nodes, "OWE-UNREL": unrel_node}, base_edges)
    assert inc_unrel.valid is True and full_unrel.valid is True
    assert inc_unrel.visited_artifact_count < full_unrel.visited_artifact_count

    # 5. Two individually valid proposals whose joint union creates a cycle (X -> Y and Y -> X)
    base_xy = {
        "X": {"id": "X", "bucket": "OWED", "holds_on": ["T"], "defines_terms": ["T"], "outgoing_edge_ids": [], "incoming_edge_ids": [], "artifacts": []},
        "Y": {"id": "Y", "bucket": "OWED", "holds_on": ["T"], "defines_terms": ["T"], "outgoing_edge_ids": [], "incoming_edge_ids": [], "artifacts": []},
    }
    d1 = GraphPatchDelta(
        patch_id="P1",
        upsert_nodes={
            "X": {**base_xy["X"], "outgoing_edge_ids": ["E_XY"]},
            "Y": {**base_xy["Y"], "incoming_edge_ids": ["E_XY"]},
        },
        upsert_edges={"E_XY": {"edge_id": "E_XY", "from_id": "X", "to_id": "Y", "kind": "derives", "is_deductive": True}},
    )
    d2 = GraphPatchDelta(
        patch_id="P2",
        upsert_nodes={
            "Y": {**base_xy["Y"], "outgoing_edge_ids": ["E_YX"]},
            "X": {**base_xy["X"], "incoming_edge_ids": ["E_YX"]},
        },
        upsert_edges={"E_YX": {"edge_id": "E_YX", "from_id": "Y", "to_id": "X", "kind": "derives", "is_deductive": True}},
    )
    indiv, joint_cyc = validate_joint_proposals(base_xy, {}, (d1, d2))
    assert indiv[0].valid is True and indiv[1].valid is True
    assert joint_cyc.valid is False
    assert joint_cyc.asymmetric_edges == ()
    assert joint_cyc.cycle_nodes == ("X", "Y")

    # 6. Dangling node endpoint reference must be caught as asymmetric; unsupplied holds must not leak downstream
    dangling_nodes = {
        **base_nodes,
        "C": {**base_nodes["C"], "outgoing_edge_ids": ["E_GHOST_DELETED"]},
    }
    dangling_rep = validate_snapshot_full(dangling_nodes, base_edges)
    assert dangling_rep.valid is False
    assert "E_GHOST_DELETED" in dangling_rep.asymmetric_edges

    # Dropping T1 on SUP-1 must flag A, B, C, AND DISTANT (unsupplied holds on A must NOT leak to B/C!)
    assert set(full_sup.unsupplied_term_nodes.keys()) == {"A", "B", "C", "DISTANT"}
    assert inc_sup.unsupplied_term_nodes == full_sup.unsupplied_term_nodes


def test_g3_t6_packet_budget_omission_manifest_symbol_spans_and_summary_collision(tmp_path: Path) -> None:
    """T6: Reconciled packet accounting, zero silent truncation, fetchable revision-bound omission manifest, symbol spans, summary collision."""
    # 1. Atlas domain assemble_evidence_packet + revision-bound OmissionManifestRegistry
    long_stmt = "Detailed theorem statement " + ("word " * 120)
    cards = [
        (
            {
                "result_id": f"DER-{i}",
                "code": f"D.{i}",
                "title": f"Claim {i}",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "effective_status": "ESTABLISHED",
                "statement": long_stmt,
                "holds_on": [f"T_{i}"],
                "holds_on_definitions": {f"T_{i}": [{"supplier_id": f"OWE-{i}", "statement": f"Term def {i} " * 20}]},
                "defines_terms": [],
                "discharged_by": [],
                "lean_module": "M",
                "lean_file": "lean4/M.lean",
                "lean_theorems": ["t"],
                "lean_receipt": None,
                "rust_checks": [],
                "verification_mode": "lean",
                "receipt_binding_scope": "current",
                "evidence_state": {},
                "counterexamples_and_excluded_scope": [],
                "incoming_dependencies": [],
            },
            "fts_card_hit",
        )
        for i in range(1, 6)
    ]
    budget = TokenBudget.create(450).unwrap()
    pkt_res = assemble_evidence_packet(
        question="theorem statement",
        snap="rev-snap-1",
        budget=budget,
        candidate_cards=cards,
        chunk_hits=[],
        exact_ids_only=False,
        requested_docs=set(),
        requested_ids=set(),
        section_lookup=lambda _: None,
    )
    assert pkt_res.is_ok, pkt_res
    pkt = pkt_res.unwrap()
    assert packet_wire_size(pkt.to_dict()) <= 450
    assert pkt.omitted_count >= 1
    assert pkt.omission_manifest_handle is not None
    assert len(pkt.omission_manifest) == pkt.omitted_count

    reg = OmissionManifestRegistry()
    reg.register(
        handle=pkt.omission_manifest_handle,
        snapshot_revision=pkt.snapshot_revision,
        omitted_items=pkt.omission_manifest,
    )
    fetched = reg.fetch(pkt.omission_manifest_handle, expected_snapshot_revision="rev-snap-1")
    assert fetched.is_ok and len(fetched.unwrap()) == pkt.omitted_count
    stale_fetch = reg.fetch(pkt.omission_manifest_handle, expected_snapshot_revision="rev-snap-2")
    assert stale_fetch.is_err

    # 2. Chat API ShardedDagV2ReadAdapter.build_context_packet: final serialized budget (incl. terms & omissions) & zero silent truncation
    v2_root = tmp_path / "dag" / "v2"
    (v2_root / "nodes").mkdir(parents=True)
    (v2_root / "edges").mkdir(parents=True)
    (v2_root / "indexes").mkdir(parents=True)
    (v2_root / "manifest.json").write_text(
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 3, "snapshot_revision": "rev-api-3"}),
        encoding="utf-8",
    )
    (v2_root / "indexes" / "terms_catalog.json").write_text(json.dumps({"T_LONG": "OWE-TERM"}), encoding="utf-8")
    (v2_root / "nodes" / "OWE-TERM.json").write_text(
        json.dumps(
            {
                "id": "OWE-TERM",
                "title": "Long term supplier",
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "gate_status": "APPROVED",
                "holds_on": ["T_LONG"],
                "defines_terms": ["T_LONG"],
                "statement": "Supplier definition " + ("clause " * 110),
                "incoming_edge_ids": [],
                "outgoing_edge_ids": [],
            }
        ),
        encoding="utf-8",
    )
    very_long_stmt = "Exact non-truncated statement " + ("alpha " * 200) + "TAIL_MARKER_END"
    assert len(very_long_stmt) > 1000
    for idx in range(1, 5):
        (v2_root / "nodes" / f"DER-HUB-{idx}.json").write_text(
            json.dumps(
                {
                    "id": f"DER-HUB-{idx}",
                    "title": f"Hub claim {idx}",
                    "bucket": "DERIVED",
                    "status_detail": "LEAN4_VERIFIED",
                    "gate_status": "APPROVED",
                    "holds_on": ["T_LONG"],
                    "defines_terms": [],
                    "statement": very_long_stmt,
                    "incoming_edge_ids": [],
                    "outgoing_edge_ids": [],
                }
            ),
            encoding="utf-8",
        )

    adapter = ShardedDagV2ReadAdapter(v2_root=v2_root, repo_root=tmp_path)
    api_pkt_res = adapter.build_context_packet(ContextPacketRequest(question="Hub claim", token_budget=700))
    assert api_pkt_res.is_ok(), api_pkt_res
    api_pkt = api_pkt_res.value
    assert api_pkt.estimated_tokens_used <= 700
    # Verify actual serialized envelope size including included_term_definitions & omission_manifest_handle <= 700
    wire_env = {
        "snapshot_seq": api_pkt.snapshot_seq,
        "snapshot_revision": api_pkt.snapshot_revision,
        "question": api_pkt.question,
        "token_budget": api_pkt.token_budget,
        "estimated_tokens_used": api_pkt.estimated_tokens_used,
        "token_estimate_method": api_pkt.token_estimate_method,
        "budget_status": api_pkt.budget_status,
        "included_nodes": list(api_pkt.included_nodes),
        "included_edges": list(api_pkt.included_edges),
        "included_terms_docs": list(api_pkt.included_terms_docs),
        "included_term_definitions": api_pkt.included_term_definitions,
        "omitted_count": api_pkt.omitted_count,
        "omitted_by_budget": list(api_pkt.omitted_by_budget),
        **({"omission_manifest_handle": api_pkt.omission_manifest_handle} if api_pkt.omission_manifest_handle else {}),
    }
    assert estimate_tokens(json.dumps(wire_env, sort_keys=True, separators=(",", ":"), ensure_ascii=False)) <= 700
    if api_pkt.included_nodes:
        # Zero silent truncation at 800 chars!
        assert "TAIL_MARKER_END" in str(api_pkt.included_nodes[0]["statement"])
    assert api_pkt.omitted_count >= 1 and api_pkt.omission_manifest_handle is not None
    fetched_api = adapter.fetch_omission_manifest(api_pkt.omission_manifest_handle, expected_snapshot_revision="rev-api-3")
    assert fetched_api.is_ok() and len(fetched_api.value) == api_pkt.omitted_count
    stale_api = adapter.fetch_omission_manifest(api_pkt.omission_manifest_handle, expected_snapshot_revision="rev-api-999")
    assert stale_api.is_err()

    # 3. Symbol/line span indexing on real Lean & Rust repository files
    lean_rel = "fm/lean/LocalCompatibility.lean"
    lean_spans = extract_symbol_line_spans((REPO_ROOT / lean_rel).read_text(encoding="utf-8"), file_path=lean_rel)
    assert any(s.symbol_name == "three_window_frustrated_parity_obstruction" and s.line_start > 0 for s in lean_spans)

    rust_rel = "code/rust/math/information_theory/information/local_observation.rs"
    rust_spans = extract_symbol_line_spans((REPO_ROOT / rust_rel).read_text(encoding="utf-8"), file_path=rust_rel)
    assert len(rust_spans) >= 1 and all(s.line_end >= s.line_start for s in rust_spans)

    # 4. Summary compression collision check (static & post-retraction)
    states = {
        "S_both_routes": {"color": "green", "routes": ("R1", "R2"), "scope_ok": True},
        "S_single_route": {"color": "green", "routes": ("R1",), "scope_ok": True},
        "S_mismatch": {"color": "green", "routes": ("R1", "R2"), "scope_ok": False},
    }
    # Dropping scope_ok causes static collision; dropping route count causes post-retraction collision when R1 is retracted!
    col = check_summary_compression_sufficiency(
        states=states,
        summary_fn=lambda st: st["color"],
        query_fn=lambda st: bool(st["routes"]) and st["scope_ok"],
        retraction_fn=lambda st: {**st, "routes": tuple(r for r in st["routes"] if r != "R1")},
    )
    assert col.sufficient is False
    assert len(col.static_collisions) >= 1
    assert ("S_both_routes", "S_single_route") in col.post_retraction_collisions


def test_g3_t10_atomic_publication_stale_patch_crash_recovery_idempotency_and_rollback(tmp_path: Path) -> None:
    """T10: Atomic snapshots, endpoint-array sync, stale-patch refusal, crash-before/after recovery, idempotency, rollback, telemetry."""
    store = AtomicSnapshotStore(tmp_path / "atomic_store")
    init_nodes = {
        "OWE-1": {"id": "OWE-1", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": ["T1"], "outgoing_edge_ids": [], "incoming_edge_ids": [], "artifacts": []},
        "DER-1": {"id": "DER-1", "bucket": "DERIVED", "holds_on": ["T1"], "defines_terms": [], "outgoing_edge_ids": [], "incoming_edge_ids": [], "artifacts": []},
    }
    init_edges = {
        "E-SUP": {"edge_id": "E-SUP", "from_id": "OWE-1", "to_id": "DER-1", "kind": "supplies_terms", "is_deductive": True}
    }
    m1 = store.initialize(nodes=init_nodes, edges=init_edges).unwrap()
    assert m1.snapshot_seq == 1
    _, n1, _ = store.read_snapshot(1).unwrap()
    # Endpoint arrays automatically synchronized during migration/init!
    assert n1["OWE-1"]["outgoing_edge_ids"] == ["E-SUP"]
    assert n1["DER-1"]["incoming_edge_ids"] == ["E-SUP"]

    # 1. Valid patch -> seq 2; seq 1 stays immutable & readable
    patch_v2 = ProposalPatch(
        patch_id="P-002",
        idempotency_key="idem-p002",
        base_snapshot_seq=m1.snapshot_seq,
        base_etag=m1.etag,
        upsert_nodes={
            "DER-2": {"id": "DER-2", "bucket": "DERIVED", "holds_on": ["T1"], "defines_terms": [], "artifacts": []}
        },
        upsert_edges={
            "E-D2": {"edge_id": "E-D2", "from_id": "DER-1", "to_id": "DER-2", "kind": "derives", "is_deductive": True}
        },
    )
    m2 = store.publish_patch(patch_v2).unwrap()
    assert m2.snapshot_seq == 2 and m2.node_count == 3 and m2.edge_count == 2
    _, n1_still, _ = store.read_snapshot(1).unwrap()
    _, n2, _ = store.read_snapshot(2).unwrap()
    assert len(n1_still) == 2 and len(n2) == 3
    assert n2["DER-1"]["outgoing_edge_ids"] == ["E-D2"]
    assert n2["DER-2"]["incoming_edge_ids"] == ["E-D2"]

    # 2. Idempotent retry returns seq 2 without duplicating sequence; conflicting payload with same key fails closed
    m2_retry = store.publish_patch(patch_v2).unwrap()
    assert m2_retry.snapshot_seq == 2 and m2_retry.etag == m2.etag
    bad_idem = ProposalPatch(
        patch_id="P-002-CONFLICT",
        idempotency_key="idem-p002",
        base_snapshot_seq=m2.snapshot_seq,
        base_etag=m2.etag,
        upsert_nodes={"DER-X": {"id": "DER-X", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
        upsert_edges={},
    )
    assert store.publish_patch(bad_idem).is_err

    # 3. Stale patch refusal (stale seq AND wrong ETag)
    stale_patch = ProposalPatch(
        patch_id="P-STALE",
        idempotency_key="idem-stale",
        base_snapshot_seq=1,
        base_etag=m1.etag,
        upsert_nodes={"OWE-NEW": {"id": "OWE-NEW", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
        upsert_edges={},
    )
    stale_res = store.publish_patch(stale_patch)
    assert stale_res.is_err and "OPTIMISTIC_CONCURRENCY_MISMATCH" in stale_res.unwrap_err().message

    # 4. Simulated crash BEFORE atomic publish -> current pointer unchanged at seq 2; recover() cleans staging
    crash_pre = ProposalPatch(
        patch_id="P-CRASH-PRE",
        idempotency_key="idem-crash-pre",
        base_snapshot_seq=m2.snapshot_seq,
        base_etag=m2.etag,
        upsert_nodes={"OWE-PRE": {"id": "OWE-PRE", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
        upsert_edges={},
    )
    assert store.publish_patch(crash_pre, simulate_crash="before_publish").is_err
    assert store.current_manifest().unwrap().snapshot_seq == 2
    rec_pre = store.recover().unwrap()
    assert rec_pre.active_snapshot_seq == 2
    assert len(rec_pre.aborted_staging_dirs) == 1

    # 5. Simulated crash AFTER atomic publish before journal commit -> recover() reconciles seq 3 cleanly
    crash_post = ProposalPatch(
        patch_id="P-CRASH-POST",
        idempotency_key="idem-crash-post",
        base_snapshot_seq=m2.snapshot_seq,
        base_etag=m2.etag,
        upsert_nodes={"OWE-POST": {"id": "OWE-POST", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
        upsert_edges={},
    )
    assert store.publish_patch(crash_post, simulate_crash="after_publish_before_journal_commit").is_err
    rec_post = store.recover().unwrap()
    assert rec_post.active_snapshot_seq == 3
    assert rec_post.reconciled_journal_entries >= 1
    # Retry after recovery is idempotent!
    assert store.publish_patch(crash_post).unwrap().snapshot_seq == 3

    # 6. Rollback preserves seq 3 while switching active pointer back to seq 1;
    #    publishing a new patch after rollback allocates monotonic seq 4 without overwriting seq 2 or seq 3!
    rb = store.rollback_to(1).unwrap()
    assert rb.snapshot_seq == 1
    assert store.current_manifest().unwrap().snapshot_seq == 1
    assert store.read_snapshot(3).is_ok
    patch_after_rb = ProposalPatch(
        patch_id="P-AFTER-RB",
        idempotency_key="idem-after-rb",
        base_snapshot_seq=rb.snapshot_seq,
        base_etag=rb.etag,
        upsert_nodes={"OWE-BRANCH": {"id": "OWE-BRANCH", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
        upsert_edges={},
    )
    m4 = store.publish_patch(patch_after_rb).unwrap()
    assert m4.snapshot_seq == 4, f"Expected monotonic seq 4 after rollback, got {m4.snapshot_seq}"
    # Historical seq 2 and seq 3 remain intact and readable, and idempotent retry of P-002 still resolves seq 2!
    _, n2_preserved, _ = store.read_snapshot(2).unwrap()
    assert "DER-2" in n2_preserved and "OWE-BRANCH" not in n2_preserved
    assert store.read_snapshot(3).is_ok
    assert store.publish_patch(patch_v2).unwrap().snapshot_seq == 2

    # 7. Scale/latency/memory/storage telemetry
    metrics = store.measure_read_metrics()
    assert metrics["snapshot_seq"] == 4
    assert metrics["disk_storage_bytes"] > 0
    assert metrics["cold_read_ms"] >= 0.0 and metrics["warm_read_ms"] >= 0.0


def test_g3_t10_cross_process_lockfile_prevents_concurrent_write_corruption(tmp_path: Path) -> None:
    """T10: OS-level lockfile guards publish_patch, rollback_to, and recover across separate OS processes."""
    store_root = tmp_path / "cross_proc_store"
    store = AtomicSnapshotStore(store_root, lock_timeout_seconds=5.0)
    init_nodes = {
        "OWE-1": {
            "id": "OWE-1",
            "bucket": "OWED",
            "holds_on": ["T1"],
            "defines_terms": ["T1"],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [],
            "artifacts": [],
        },
        "DER-1": {
            "id": "DER-1",
            "bucket": "DERIVED",
            "holds_on": ["T1"],
            "defines_terms": [],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [],
            "artifacts": [],
        },
    }
    init_edges = {
        "E-SUP": {
            "edge_id": "E-SUP",
            "from_id": "OWE-1",
            "to_id": "DER-1",
            "kind": "supplies_terms",
            "is_deductive": True,
        }
    }
    m1 = store.initialize(nodes=init_nodes, edges=init_edges).unwrap()
    assert m1.snapshot_seq == 1

    # 1. Spawn a real OS child process holding the lockfile; verify short-timeout writers fail closed
    ready_file = tmp_path / "child_locked.ready"
    release_file = tmp_path / "child_release.go"
    holder_script = (
        "from pathlib import Path\n"
        "import time\n"
        "from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.atomic_snapshot_store import _cross_process_file_lock\n"
        f"lock_path = Path({str(store_root / '.snapshot_store.lock')!r})\n"
        f"ready = Path({str(ready_file)!r})\n"
        f"release = Path({str(release_file)!r})\n"
        "with _cross_process_file_lock(lock_path, 5.0):\n"
        "    ready.write_text('locked', encoding='utf-8')\n"
        "    deadline = time.monotonic() + 10.0\n"
        "    while not release.exists() and time.monotonic() < deadline:\n"
        "        time.sleep(0.02)\n"
    )
    proc = subprocess.Popen(
        [sys.executable, "-c", holder_script],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        # Wait until child confirms OS lock acquired
        import time

        wait_deadline = time.monotonic() + 10.0
        while not ready_file.exists():
            assert proc.poll() is None, f"Lock holder exited early: {proc.stderr.read() if proc.stderr else ''}"
            assert time.monotonic() < wait_deadline, "Timed out waiting for child process to acquire OS lock"
            time.sleep(0.02)

        short_store = AtomicSnapshotStore(store_root, lock_timeout_seconds=0.12)
        contending_patch = ProposalPatch(
            patch_id="P-LOCK-TEST",
            idempotency_key="idem-lock-test",
            base_snapshot_seq=m1.snapshot_seq,
            base_etag=m1.etag,
            upsert_nodes={"OWE-2": {"id": "OWE-2", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": []}},
            upsert_edges={},
        )
        p_res = short_store.publish_patch(contending_patch)
        assert p_res.is_err and "SNAPSHOT_STORE_LOCK_TIMEOUT" in p_res.unwrap_err().message

        rb_res = short_store.rollback_to(1)
        assert rb_res.is_err and "SNAPSHOT_STORE_LOCK_TIMEOUT" in rb_res.unwrap_err().message

        rec_res = short_store.recover()
        assert rec_res.is_err and "SNAPSHOT_STORE_LOCK_TIMEOUT" in rec_res.unwrap_err().message

        # Lock-free readers can still read immutable seq 1 cleanly while write lock is held!
        assert short_store.read_snapshot(1).is_ok
    finally:
        release_file.write_text("go", encoding="utf-8")
        out, err = proc.communicate(timeout=10)
        assert proc.returncode == 0, f"Child lock holder failed: {out} {err}"

    # 2. Two real OS processes concurrently racing on base_snapshot_seq=1:
    #    Exactly one succeeds (seq 2), the other fails cleanly with OPTIMISTIC_CONCURRENCY_MISMATCH, zero corruption!
    racer_script = (
        "import json, sys\n"
        "from pathlib import Path\n"
        "from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import ProposalPatch\n"
        "from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.atomic_snapshot_store import AtomicSnapshotStore\n"
        "root, pid, etag = Path(sys.argv[1]), sys.argv[2], sys.argv[3]\n"
        "st = AtomicSnapshotStore(root, lock_timeout_seconds=10.0)\n"
        "patch = ProposalPatch(\n"
        "    patch_id=pid,\n"
        "    idempotency_key=f'idem-{pid}',\n"
        "    base_snapshot_seq=1,\n"
        "    base_etag=etag,\n"
        "    upsert_nodes={f'OWE-{pid}': {'id': f'OWE-{pid}', 'bucket': 'OWED', 'holds_on': ['T1'], 'defines_terms': []}},\n"
        "    upsert_edges={},\n"
        ")\n"
        "res = st.publish_patch(patch)\n"
        "if res.is_ok:\n"
        "    print(json.dumps({'ok': True, 'seq': res.unwrap().snapshot_seq}))\n"
        "else:\n"
        "    print(json.dumps({'ok': False, 'msg': res.unwrap_err().message}))\n"
    )
    p_a = subprocess.Popen(
        [sys.executable, "-c", racer_script, str(store_root), "PROC-A", m1.etag],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    p_b = subprocess.Popen(
        [sys.executable, "-c", racer_script, str(store_root), "PROC-B", m1.etag],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    out_a, err_a = p_a.communicate(timeout=15)
    out_b, err_b = p_b.communicate(timeout=15)
    assert p_a.returncode == 0, err_a
    assert p_b.returncode == 0, err_b
    res_a = json.loads(out_a.strip())
    res_b = json.loads(out_b.strip())
    winners = [r for r in (res_a, res_b) if r["ok"]]
    losers = [r for r in (res_a, res_b) if not r["ok"]]
    assert len(winners) == 1 and winners[0]["seq"] == 2, (res_a, res_b)
    assert len(losers) == 1 and "OPTIMISTIC_CONCURRENCY_MISMATCH" in losers[0]["msg"], (res_a, res_b)
    assert store.current_manifest().unwrap().snapshot_seq == 2
    assert store.read_snapshot(2).is_ok

    # 3. Corrupt current_snapshot.json fails closed as Err(Refusal) rather than raising
    corrupt_root = tmp_path / "corrupt_store"
    corrupt_store = AtomicSnapshotStore(corrupt_root)
    corrupt_root.mkdir(parents=True, exist_ok=True)
    (corrupt_root / "current_snapshot.json").write_text("{not-json", encoding="utf-8")
    assert corrupt_store.current_manifest().is_err


# ---------------------------------------------------------------------------
# G4 (T7 Deep 25-File Original Atlas Verification + 3-Page Pilot + Full Disposable T7-COR)
# ---------------------------------------------------------------------------



def test_p1_1_atomic_snapshot_store_blocks_patch_id_path_escape(tmp_path: Path) -> None:
    """P1 #1: Traversals in patch_id cannot escape staging or touch unrelated sibling directories."""
    store_root = tmp_path / "store"
    victim_dir = tmp_path / "victim"
    victim_dir.mkdir()
    keep_file = victim_dir / "KEEP.txt"
    keep_file.write_text("DO_NOT_TOUCH", encoding="utf-8")

    store = AtomicSnapshotStore(store_root)
    m1 = store.initialize(nodes={}, edges={}).unwrap()
    pub = store.publish_patch(
        ProposalPatch(
            patch_id="x/../../victim",
            idempotency_key="idem-escape",
            base_snapshot_seq=m1.snapshot_seq,
            base_etag=m1.etag,
            upsert_nodes={},
            upsert_edges={},
        )
    )
    assert pub.is_ok, pub
    m2 = pub.unwrap()
    assert m2.snapshot_seq == 2
    assert m2.applied_patch_id == "x/../../victim"
    assert keep_file.read_text(encoding="utf-8") == "DO_NOT_TOUCH"
    assert not (store_root / "snapshots" / "seq_0002" / "KEEP.txt").exists()


def test_p2_8_atomic_snapshot_store_initialize_refuses_clobber_after_init(tmp_path: Path) -> None:
    """P2 #8: Duplicate initialize succeeds only for exact seq_0001 no-op and refuses otherwise."""
    nodes_1 = {
        "OWE-1": {"id": "OWE-1", "bucket": "OWED", "holds_on": ["T1"], "defines_terms": ["T1"]}
    }
    edges_1: dict[str, dict[str, object]] = {}

    noop_store = AtomicSnapshotStore(tmp_path / "noop_store")
    m1 = noop_store.initialize(nodes=nodes_1, edges=edges_1).unwrap()
    idem_before = (tmp_path / "noop_store" / "idempotency_index.json").read_bytes()
    manifest_before = (tmp_path / "noop_store" / "snapshots" / "seq_0001" / "manifest.json").read_bytes()

    dup_same = noop_store.initialize(nodes=nodes_1, edges=edges_1)
    assert dup_same.is_ok and dup_same.unwrap().etag == m1.etag
    assert (tmp_path / "noop_store" / "idempotency_index.json").read_bytes() == idem_before
    assert (tmp_path / "noop_store" / "snapshots" / "seq_0001" / "manifest.json").read_bytes() == manifest_before

    dup_diff = noop_store.initialize(
        nodes={"OWE-DIFF": {"id": "OWE-DIFF", "bucket": "OWED", "holds_on": ["T2"], "defines_terms": ["T2"]}},
        edges={},
    )
    assert dup_diff.is_err and "SNAPSHOT_STORE_ALREADY_INITIALIZED" in dup_diff.unwrap_err().message

    m2 = noop_store.publish_patch(
        ProposalPatch(
            patch_id="P-2",
            idempotency_key="idem-p2",
            base_snapshot_seq=m1.snapshot_seq,
            base_etag=m1.etag,
            upsert_nodes={"OWE-2": {"id": "OWE-2", "bucket": "OWED", "holds_on": ["T2"], "defines_terms": ["T2"]}},
            upsert_edges={},
        )
    ).unwrap()
    assert m2.snapshot_seq == 2
    idem_after_p2 = (tmp_path / "noop_store" / "idempotency_index.json").read_bytes()

    reinit_after_p2 = noop_store.initialize(nodes=nodes_1, edges=edges_1)
    assert reinit_after_p2.is_err and "SNAPSHOT_STORE_ALREADY_INITIALIZED" in reinit_after_p2.unwrap_err().message
    assert noop_store.current_manifest().unwrap().snapshot_seq == 2
    assert (tmp_path / "noop_store" / "idempotency_index.json").read_bytes() == idem_after_p2

    noop_store.rollback_to(1).unwrap()
    reinit_after_rb = noop_store.initialize(nodes=nodes_1, edges=edges_1)
    assert reinit_after_rb.is_err and "SNAPSHOT_STORE_ALREADY_INITIALIZED" in reinit_after_rb.unwrap_err().message
    assert noop_store.read_snapshot(2).is_ok


def test_p1_3_and_p2_6_impact_closures_discharge_and_7_joint_parents() -> None:
    """P1 #3 & P2 #6: Reject discharging conclusion holds_on, accept 7 joint parents (>64 combos), report budget exhaustion."""
    # 1. P1 #3: edge discharges T_req while DER-C still holds on T_req
    nodes_disch = {
        "OWE-S": {
            "id": "OWE-S",
            "bucket": "OWED",
            "holds_on": ["T_req"],
            "defines_terms": ["T_req"],
            "incoming_edge_ids": [],
            "outgoing_edge_ids": ["E-SC"],
        },
        "DER-C": {
            "id": "DER-C",
            "bucket": "DERIVED",
            "holds_on": ["T_req"],
            "defines_terms": [],
            "incoming_edge_ids": ["E-SC"],
            "outgoing_edge_ids": [],
        },
    }
    edges_disch = {
        "E-SC": {
            "edge_id": "E-SC",
            "from_id": "OWE-S",
            "to_id": "DER-C",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["T_req"],
            "discharged_terms": ["T_req"],
        }
    }
    rep_disch = validate_snapshot_full(nodes_disch, edges_disch)
    assert rep_disch.valid is False
    assert "DER-C" in rep_disch.unsupplied_term_nodes
    inc_disch = validate_snapshot_incremental(
        {}, {}, GraphPatchDelta(patch_id="P-DISCH", upsert_nodes=nodes_disch, upsert_edges=edges_disch)
    )
    assert inc_disch.valid is False and "DER-C" in inc_disch.unsupplied_term_nodes

    # 2. P2 #6 positive: 7 joint parents with 2 routes each (2^7 = 128 > 64) where choice #1 on all 7 uses wrong alt term
    nodes_7: dict[str, dict[str, object]] = {}
    edges_7: dict[str, dict[str, object]] = {}
    der_in: list[str] = []
    for k in range(7):
        alt_id = f"OWE-ALT-{k}"
        req_id = f"OWE-REQ-{k}"
        pk_id = f"DER-P-{k}"
        e_alt = f"E-ALT-{k}"
        e_req = f"E-REQ-{k}"
        e_to = f"E-TO-{k}"
        nodes_7[alt_id] = {
            "id": alt_id,
            "bucket": "OWED",
            "holds_on": [f"ALT_{k}"],
            "defines_terms": [f"ALT_{k}"],
            "incoming_edge_ids": [],
            "outgoing_edge_ids": [e_alt],
        }
        nodes_7[req_id] = {
            "id": req_id,
            "bucket": "OWED",
            "holds_on": [f"REQ_{k}"],
            "defines_terms": [f"REQ_{k}"],
            "incoming_edge_ids": [],
            "outgoing_edge_ids": [e_req],
        }
        nodes_7[pk_id] = {
            "id": pk_id,
            "bucket": "DERIVED",
            "holds_on": [f"ALT_{k}"],
            "defines_terms": [],
            "incoming_edge_ids": [e_alt, e_req],
            "outgoing_edge_ids": [e_to],
        }
        # Route G1 provides only ALT_k; Route G2 provides REQ_k cleanly? Give pk_id holds_on=[]?
        # Even simpler: pk_id defines_terms=[f"ALT_{k}"]? No, make G1 hold ALT_k + S0 and G2 hold REQ_k + ALT_k.
        nodes_7[pk_id]["holds_on"] = []
        nodes_7[alt_id]["defines_terms"] = [f"A_BASE_{k}"]
        nodes_7[alt_id]["holds_on"] = [f"A_BASE_{k}"]
        nodes_7[req_id]["defines_terms"] = [f"REQ_{k}"]
        nodes_7[req_id]["holds_on"] = [f"REQ_{k}"]
        edges_7[e_alt] = {
            "edge_id": e_alt,
            "from_id": alt_id,
            "to_id": pk_id,
            "kind": "derives",
            "is_deductive": True,
            "premise_group_ids": ["G_A"],
            "terms_applied": [f"A_BASE_{k}"],
        }
        edges_7[e_req] = {
            "edge_id": e_req,
            "from_id": req_id,
            "to_id": pk_id,
            "kind": "derives",
            "is_deductive": True,
            "premise_group_ids": ["G_B"],
            "terms_applied": [f"REQ_{k}"],
        }
        edges_7[e_to] = {
            "edge_id": e_to,
            "from_id": pk_id,
            "to_id": "DER-JOIN-7",
            "kind": "derives",
            "is_deductive": True,
            "premise_group_ids": ["JOIN"],
            "terms_applied": [],
        }
        der_in.append(e_to)
    nodes_7["DER-JOIN-7"] = {
        "id": "DER-JOIN-7",
        "bucket": "DERIVED",
        "holds_on": [f"REQ_{k}" for k in range(7)],
        "defines_terms": [],
        "incoming_edge_ids": der_in,
        "outgoing_edge_ids": [],
    }
    rep_7 = validate_snapshot_full(nodes_7, edges_7)
    assert rep_7.valid is True, rep_7
    assert rep_7.budget_exhausted_nodes == ()

    # 3. P2 #6 negative control: 13 joint parents (2^13 = 8192 > 4096) with needed combo past cap reports budget_exhausted_nodes
    nodes_13: dict[str, dict[str, object]] = {}
    edges_13: dict[str, dict[str, object]] = {}
    in_13: list[str] = []
    for k in range(13):
        a_id, b_id, p_id = f"O13-A-{k}", f"O13-B-{k}", f"D13-P-{k}"
        ea, eb, et = f"E13-A-{k}", f"E13-B-{k}", f"E13-T-{k}"
        nodes_13[a_id] = {"id": a_id, "bucket": "OWED", "holds_on": [f"AA_{k}"], "defines_terms": [f"AA_{k}"], "incoming_edge_ids": [], "outgoing_edge_ids": [ea]}
        nodes_13[b_id] = {"id": b_id, "bucket": "OWED", "holds_on": [f"BB_{k}"], "defines_terms": [f"BB_{k}"], "incoming_edge_ids": [], "outgoing_edge_ids": [eb]}
        nodes_13[p_id] = {"id": p_id, "bucket": "DERIVED", "holds_on": [], "defines_terms": [], "incoming_edge_ids": [ea, eb], "outgoing_edge_ids": [et]}
        edges_13[ea] = {"edge_id": ea, "from_id": a_id, "to_id": p_id, "kind": "derives", "is_deductive": True, "premise_group_ids": ["G1"], "terms_applied": [f"AA_{k}"]}
        edges_13[eb] = {"edge_id": eb, "from_id": b_id, "to_id": p_id, "kind": "derives", "is_deductive": True, "premise_group_ids": ["G2"], "terms_applied": [f"BB_{k}"]}
        edges_13[et] = {"edge_id": et, "from_id": p_id, "to_id": "D13-JOIN", "kind": "derives", "is_deductive": True, "premise_group_ids": ["J"], "terms_applied": []}
        in_13.append(et)
    nodes_13["D13-JOIN"] = {
        "id": "D13-JOIN",
        "bucket": "DERIVED",
        "holds_on": [f"BB_{k}" for k in range(13)],
        "defines_terms": [],
        "incoming_edge_ids": in_13,
        "outgoing_edge_ids": [],
    }
    rep_13 = validate_snapshot_full(nodes_13, edges_13)
    assert rep_13.valid is False
    assert rep_13.budget_exhausted_nodes == ("D13-JOIN",)


