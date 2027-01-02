"""Unit, adversarial firewall, and receipt verification tests for omega_engine_applications.omega_codex_apps.codex_search.discovery."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

import numpy as np
import pytest

from omega_engine_applications.omega_codex_apps.codex_search.discovery.benchmark import (
    _build_bm25_index,
    _matches_target,
    rank_hybrid_rrf_abstaining,
    rank_lexical,
    rank_structural,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.dag_ext import (
    EDGE_KINDS,
    GRAPH_VIEWS,
    _make_edge,
    _make_inference_node,
    edge_dedup_key,
    filter_graph_view,
    validate_edge,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.embed_pilot import (
    CORE_ALEPH_PREFIXES,
    append_shard,
    compute_vector_id,
    load_shard_cache,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.fingerprints import (
    FINGERPRINT_SCHEMA_VERSION,
    alpha_normalize_signature,
    build_retrieval_text,
    compute_fingerprints,
    find_comparison_obligations,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.host_verifier import (
    make_verification_fields,
    parse_print_axioms_output,
    verify_receipt_binding,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.inventory import module_name_for_path
from omega_engine_applications.omega_codex_apps.codex_search.discovery.lean_extract import (
    compute_elaborated_decl_id,
    compute_source_occurrence_id,
    parse_declarations_with_namespaces,
)
from omega_engine_applications.omega_codex_apps.codex_search.discovery.woland_packet import build_worker_packet, record_verifier_outcome

DISCOVERY_DIR = Path(__file__).resolve().parent
RECEIPTS_DIR = DISCOVERY_DIR / "receipts"


def test_module_name_resolution_aleph_and_math() -> None:
    assert module_name_for_path("fm/lean/Aleph/0.0.0.0.3.Obstruction.lean", "Aleph") == "Aleph.«0.0.0.0.3.Obstruction»"
    assert module_name_for_path("fm/lean/Math/Algebra/Ring.lean", "Math") == "Algebra.Ring"
    assert module_name_for_path("fm/lean/Sciences/Physics/Quantum/Q.lean", "Sciences") == "Sciences.Physics.Quantum.Q"


def test_host_verifier_firewall_blocks_forged_and_self_promoted_inputs() -> None:
    # P0: Source parser cannot self-promote to elaborated/verified without host receipt.
    with pytest.raises(ValueError, match="self-promote"):
        make_verification_fields(
            extraction_method="source_parser",
            elaboration_status="success",
            axiom_audit_status="passed",
            admission_status="verified",
        )
    with pytest.raises(ValueError, match="self-promote"):
        make_verification_fields(
            extraction_method="source_parser",
            admission_status="verified",
        )

    # Valid source_parser candidate fields pass.
    cand = make_verification_fields(extraction_method="source_parser")
    assert cand["admission_status"] == "candidate"
    assert cand["verification_receipt_id"] is None

    # P0: Forged worker outcome (no host receipt) is refused by record_verifier_outcome.
    with tempfile.TemporaryDirectory() as tmp:
        log_path = Path(tmp) / "outcomes.jsonl"
        with pytest.raises(ValueError):
            record_verifier_outcome(
                receipt={"goal_id": "G-1", "actual_exit_code": 0, "issued_by": "worker"},
                used_premises=[],
                failed_attempts=[],
                log_path=log_path,
            )
        # Tampered receipt_id is also refused.
        forged = {
            "schema": "aleph_host_verification_receipt/v1",
            "issued_by": "host_lean_verifier",
            "receipt_id": "VER-0000000000000000",
            "goal_id": "G-1",
            "frozen_statement_hash": "abc",
            "repository_revision": "deadbeef",
            "source_blob_hash": "abc",
            "proof_artifact_hash": "abc",
            "lean_toolchain": "4.33.0",
            "dependency_environment_hash": "abc",
            "actual_verifier_command": "nonexistent-command",
            "actual_exit_code": 0,
            "stdout_hash": "abc",
            "stderr_hash": "abc",
            "elaborated_theorem_identities": ["Thm"],
            "transitive_axioms": [],
            "axiom_policy": {},
            "verification_disposition": "VERIFIED_BY_HOST",
        }
        assert verify_receipt_binding(forged) is False
        with pytest.raises(ValueError):
            record_verifier_outcome(
                receipt=forged,
                used_premises=[],
                failed_attempts=[],
                log_path=log_path,
            )


def test_parse_print_axioms_output() -> None:
    sample = (
        "'Foo.bar' does not depend on any axioms\n"
        "'Foo.baz' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\n"
    )
    thms, axs = parse_print_axioms_output(sample)
    assert thms == ["Foo.bar", "Foo.baz"]
    assert axs == ["Quot.sound", "propext", "sorryAx"]


def test_nested_and_sibling_namespaces_and_independent_identities() -> None:
    lean_src = "\n".join(
        [
            "namespace A",
            "namespace B",
            "theorem t : True := trivial",
            "end B",
            "section S",
            "theorem s_thm : True := trivial",
            "end S",
            "namespace C",
            "theorem t : True := trivial",
            "end C",
            "end A",
            "theorem root_thm : True := trivial",
        ]
    )
    decls = parse_declarations_with_namespaces(lean_src)
    fqns = [f"{d['active_namespace']}.{d['name']}" if d["active_namespace"] else d["name"] for d in decls]
    assert fqns == ["A.B.t", "A.s_thm", "A.C.t", "root_thm"]

    occ1 = compute_source_occurrence_id("blob1", "a.lean", 1, 3)
    occ2 = compute_source_occurrence_id("blob2", "a.lean", 1, 3)
    elab1 = compute_elaborated_decl_id("env1", "Aleph.A", "A.B.t")
    elab2 = compute_elaborated_decl_id("env2", "Aleph.A", "A.B.t")
    assert occ1 != occ2
    assert elab1 != elab2


def test_fingerprints_alpha_equivalence_and_distinct_constant_preservation() -> None:
    rec_a = {
        "fqn": "Aleph.A.thm1",
        "module": "Aleph.A",
        "kind": "theorem",
        "signature_text": "theorem thm1 (x y : Nat) (h : x = y) : y = x",
        "body_text": "Eq.symm h",
        "source_text": "theorem thm1 (x y : Nat) (h : x = y) : y = x := Eq.symm h",
        "statement_deps": ["Eq"],
        "proof_deps": ["Eq.symm"],
    }
    rec_b = {
        "fqn": "Aleph.B.thm2",
        "module": "Aleph.B",
        "kind": "theorem",
        "signature_text": "theorem thm2 (u v : Nat) (q : u = v) : v = u",
        "body_text": "Eq.symm q",
        "source_text": "theorem thm2 (u v : Nat) (q : u = v) : v = u := Eq.symm q",
        "statement_deps": ["Eq"],
        "proof_deps": ["Eq.symm"],
    }
    fp_a = compute_fingerprints(rec_a, revision="rev1")
    fp_b = compute_fingerprints(rec_b, revision="rev1")

    assert fp_a["schema"] == FINGERPRINT_SCHEMA_VERSION
    assert fp_a["declaration_identity"] != fp_b["declaration_identity"]
    assert fp_a["exact_source_hash"] != fp_b["exact_source_hash"]
    assert fp_a["dependency_signature"] == fp_b["dependency_signature"]
    assert alpha_normalize_signature("(x y : Nat) (h : x = y) : y = x") == alpha_normalize_signature(
        "(u v : Nat) (q : u = v) : v = u"
    )
    obs = find_comparison_obligations([{**rec_a, "fingerprints": fp_a}, {**rec_b, "fingerprints": fp_b}])
    assert len(obs) >= 1
    assert all(o["status"] == "candidate_unverified" and o["authority_effect"] == "None" for o in obs)


def test_retrieval_text_excludes_proof_body_bloat() -> None:
    rec = {
        "fqn": "Aleph.Test.myThm",
        "module": "Aleph.Test",
        "kind": "theorem",
        "signature_text": "theorem myThm (h : P) : Q",
        "body_text": "SECRET_PROOF_TACTIC_TOKEN_XYZ " * 50,
        "docstring": "Preserves Q from P.",
    }
    txt, truncated = build_retrieval_text(rec)
    assert "Aleph.Test.myThm" in txt
    assert "SECRET_PROOF_TACTIC_TOKEN_XYZ" not in txt
    assert truncated is False


def test_extended_multigraph_provenance_hyperedges_and_cycles() -> None:
    assert len(EDGE_KINDS) == 16
    assert len(GRAPH_VIEWS) == 6
    assert GRAPH_VIEWS["compilation"]["acyclic_required"] is True
    assert GRAPH_VIEWS["mathematics"]["acyclic_required"] is False

    with pytest.raises(ValueError):
        validate_edge({"src": "a", "dst": "b", "kind": "STATEMENT_DEPENDENCY", "provenance_class": "proposed_semantic"})

    with pytest.raises(ValueError):
        _make_inference_node("INF-BAD", premises=["only_one"], conclusion="c", views=["mathematics"], rule_description="bad")

    e1 = _make_edge("fqn:A", "fqn:B", "TRANSLATES_TO", provenance_class="proposed_semantic", evidence="e1", revision="r1")
    e2 = _make_edge("fqn:A", "fqn:B", "TRANSLATES_TO", provenance_class="proposed_semantic", evidence="e2", revision="r2")
    e_rev = _make_edge("fqn:B", "fqn:A", "TRANSLATES_TO", provenance_class="proposed_semantic", evidence="e1", revision="r1")
    assert edge_dedup_key(e1) != edge_dedup_key(e2)

    inf = _make_inference_node(
        "INF-OK", premises=["p1", "p2"], conclusion="c", views=["mathematics"], rule_description="joint"
    )
    dag = {"edges": [e1, e2, e_rev], "inference_nodes": [inf]}
    math_view = filter_graph_view(dag, "mathematics")
    comp_view = filter_graph_view(dag, "compilation")
    assert len(math_view["edges"]) == 3
    assert len(math_view["inference_nodes"]) == 1
    assert len(comp_view["edges"]) == 0


def test_abstaining_rrf_and_strict_target_matching() -> None:
    assert _matches_target("Aleph.Obstruction.O_blocks_factors", "O_blocks_factors") is True
    assert _matches_target("Aleph.Obstruction.O_blocks_factors_extra", "O_blocks_factors") is False

    # Lane 2 has zero scores everywhere -> must abstain completely (contribute 0).
    scored_lex = [(0, 2.0), (1, 0.5)]
    scored_zero = [(1, 0.0), (0, 0.0)]
    fused = rank_hybrid_rrf_abstaining([(scored_lex, 0.0, 1.0), (scored_zero, 0.0, 1.0)], 2)
    assert fused[0][0] == 0
    assert fused[0][1] > fused[1][1]
    # Exact RRF score when lane 2 abstains is purely from lane 1.
    assert fused[0][1] == pytest.approx(1.0 / (60 + 1))

    questions = json.loads((DISCOVERY_DIR / "eval_questions_v1.json").read_text(encoding="utf-8"))["questions"]
    assert {q["split"] for q in questions} == {"known_target", "holdout"}


def test_append_only_shards_and_model_bound_vector_id() -> None:
    vid1 = compute_vector_id("hello", model_name="BAAI/bge-small-en-v1.5", preprocessing_version="v1")
    vid2 = compute_vector_id("hello", model_name="BAAI/bge-small-en-v1.5", preprocessing_version="v2")
    assert vid1 != vid2

    with tempfile.TemporaryDirectory() as tmp:
        sdir = Path(tmp) / "embed_shards"
        append_shard(sdir, 0, [vid1], [np.ones(384, dtype=np.float32)])
        append_shard(sdir, 1, [vid2], [np.zeros(384, dtype=np.float32)])
        loaded, next_idx = load_shard_cache(sdir)
        assert next_idx == 2
        assert vid1 in loaded and vid2 in loaded
        assert float(loaded[vid1][0]) == pytest.approx(1.0)
        assert float(loaded[vid2][0]) == pytest.approx(0.0)


def test_woland_packet_budget_and_receipts_integrity() -> None:
    pkt = build_worker_packet(
        goal_id="G-1",
        frozen_statement="Prove X",
        trusted_environment={"lean": "4.33.0"},
        required_terms=["T1"],
        relevant_aleph_declarations=[{"fqn": f"Aleph.D{i}", "stmt": "long " * 40} for i in range(15)],
        candidate_donor_declarations=[{"fqn": f"Donor.D{i}", "stmt": "long " * 40} for i in range(10)],
        relevant_paper_passages=[{"paper": f"P{i}", "text": "passage " * 40} for i in range(10)],
        known_counterexamples=["C1"],
        suggested_proof_strategies=["S1"],
        available_certificates=["lake env lean"],
        remaining_obligations=["O1"],
        token_budget=1800,
    )
    assert pkt["estimated_tokens"] <= 1800
    assert len(pkt["omitted"]) > 0
    assert pkt["authority_effect"] == "None"

    expected_receipts = [
        "baseline_census_receipt.json",
        "lean_inventory_receipt.json",
        "aleph_extraction_receipt.json",
        "extended_dag_receipt.json",
        "embedding_pilot_receipt.json",
        "hybrid_benchmark_receipt.json",
        "paper_lean_aleph_connections.json",
        "campaign_llr_bqnf_report.json",
        "ir_families_and_bridges.json",
        "woland_sample_packets.json",
        "expansion_queue_spec.json",
    ]
    for fname in expected_receipts:
        p = RECEIPTS_DIR / fname
        assert p.is_file(), f"Missing receipt {fname}"
        data = json.loads(p.read_text(encoding="utf-8"))
        assert data.get("authority_effect") == "None", f"{fname} must declare authority_effect: None"

    woland_data = json.loads((RECEIPTS_DIR / "woland_sample_packets.json").read_text(encoding="utf-8"))
    for pkt_item in woland_data["packets"]:
        assert 1000 <= pkt_item["estimated_tokens"] <= 2000
        assert pkt_item["within_target_1000_2000_band"] is True
    host_receipts = woland_data.get("host_verification_receipts") or []
    assert len(host_receipts) == 3
    for hr in host_receipts:
        assert verify_receipt_binding(hr) is True


def test_core_aleph_prefixes_cover_crosswalk_owners() -> None:
    repo = Path(__file__).resolve().parents[4]
    for entry in CORE_ALEPH_PREFIXES:
        assert "Discovery/" not in entry
        if entry.endswith(".lean"):
            assert (repo / entry).is_file(), entry
    crosswalk = repo / "fm/lean/verification/aleph_discovery_crosswalk.tsv"
    lines = crosswalk.read_text(encoding="utf-8").splitlines()
    owner_at = lines[0].split("\t").index("owner")
    for line in lines[1:]:
        if not line.strip():
            continue
        full = f"fm/lean/Aleph/{line.split(chr(9))[owner_at]}"
        assert any(full.startswith(prefix) for prefix in CORE_ALEPH_PREFIXES), full
