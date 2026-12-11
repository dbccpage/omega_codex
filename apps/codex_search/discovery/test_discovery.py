"""Unit and receipt verification tests for apps.codex_search.discovery."""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

import pytest

from apps.codex_search.discovery.benchmark import rank_hybrid_rrf, rank_lexical, rank_structural, _build_bm25_index
from apps.codex_search.discovery.dag_ext import (
    EDGE_KINDS,
    GRAPH_VIEWS,
    _make_edge,
    _make_inference_node,
    filter_graph_view,
    validate_edge,
)
from apps.codex_search.discovery.fingerprints import (
    FINGERPRINT_SCHEMA_VERSION,
    alpha_normalize_signature,
    build_retrieval_text,
    compute_fingerprints,
    find_comparison_obligations,
)
from apps.codex_search.discovery.inventory import module_name_for_path
from apps.codex_search.discovery.woland_packet import build_worker_packet, record_verifier_outcome

DISCOVERY_DIR = Path(__file__).resolve().parent
RECEIPTS_DIR = DISCOVERY_DIR / "receipts"


def test_module_name_resolution_aleph_and_math() -> None:
    assert module_name_for_path("fm/lean/Aleph/0.0.0.0.3.Obstruction.lean", "Aleph") == "Aleph.«0.0.0.0.3.Obstruction»"
    assert module_name_for_path("fm/lean/Math/Algebra/Ring.lean", "Math") == "Algebra.Ring"
    assert module_name_for_path("fm/lean/Sciences/Physics/Quantum/Q.lean", "Sciences") == "Sciences.Physics.Quantum.Q"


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
    # Bound variables x, y, h vs u, v, q normalize to identical placeholders in signature body.
    assert alpha_normalize_signature("(x y : Nat) (h : x = y) : y = x") == alpha_normalize_signature(
        "(u v : Nat) (q : u = v) : v = u"
    )
    # Comparison obligations must stay candidate_unverified and never merge declarations.
    obs = find_comparison_obligations(
        [{**rec_a, "fingerprints": fp_a}, {**rec_b, "fingerprints": fp_b}]
    )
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


def test_extended_dag_schema_provenance_hyperedges_and_cycles() -> None:
    assert len(EDGE_KINDS) == 16
    assert len(GRAPH_VIEWS) == 6

    with pytest.raises(ValueError):
        validate_edge({"src": "a", "dst": "b", "kind": "STATEMENT_DEPENDENCY", "provenance_class": "proposed_semantic"})

    with pytest.raises(ValueError):
        _make_inference_node("INF-BAD", premises=["only_one"], conclusion="c", views=["mathematics"], rule_description="bad")

    # Legitimate equivalence cycle is permitted.
    e1 = _make_edge("fqn:A", "fqn:B", "TRANSLATES_TO", provenance_class="proposed_semantic", evidence="test")
    e2 = _make_edge("fqn:B", "fqn:A", "TRANSLATES_TO", provenance_class="proposed_semantic", evidence="test")
    inf = _make_inference_node(
        "INF-OK", premises=["p1", "p2"], conclusion="c", views=["mathematics"], rule_description="joint"
    )
    dag = {"edges": [e1, e2], "inference_nodes": [inf]}
    math_view = filter_graph_view(dag, "mathematics")
    comp_view = filter_graph_view(dag, "compilation")
    assert len(math_view["edges"]) == 2
    assert len(math_view["inference_nodes"]) == 1
    assert len(comp_view["edges"]) == 0


def test_hybrid_benchmark_ranking_and_holdout_split() -> None:
    questions = json.loads((DISCOVERY_DIR / "eval_questions_v1.json").read_text(encoding="utf-8"))["questions"]
    splits = {q["split"] for q in questions}
    assert splits == {"known_target", "holdout"}
    assert sum(1 for q in questions if q["split"] == "known_target") == 8
    assert sum(1 for q in questions if q["split"] == "holdout") == 8

    docs = [
        {"fqn": "Aleph.Obstruction.O_blocks_factors", "fingerprints": {"retrieval_text": "FQN: Aleph.Obstruction.O_blocks_factors\nStatement: O pi need a b -> Not Factors", "structural_tags": ["obstruction_pattern"], "alpha_normalized_type": "∀ a b, _v0 = _v1"}},
        {"fqn": "Math.Algebra.AddComm", "fingerprints": {"retrieval_text": "FQN: Math.Algebra.AddComm\nStatement: a + b = b + a", "structural_tags": [], "alpha_normalized_type": "a + b = b + a"}},
    ]
    bm25 = _build_bm25_index(docs)
    lex = rank_lexical("O_blocks_factors obstruction", docs, bm25)
    st = rank_structural("obstruction", docs)
    hyb = rank_hybrid_rrf([lex, st], len(docs))
    assert lex[0] == 0
    assert st[0] == 0
    assert hyb[0] == 0


def test_woland_packet_budget_and_verifier_outcome_firewall() -> None:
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

    with tempfile.TemporaryDirectory() as tmp:
        log_path = Path(tmp) / "outcomes.jsonl"
        ok = record_verifier_outcome(
            goal_id="G-1",
            verifier_command="lake env lean X.lean",
            exit_code=0,
            used_premises=["p1"],
            failed_attempts=[],
            axioms_observed=["propext"],
            log_path=log_path,
        )
        bad = record_verifier_outcome(
            goal_id="G-2",
            verifier_command="lake env lean Y.lean",
            exit_code=0,
            used_premises=[],
            failed_attempts=["sorry left"],
            axioms_observed=["sorryAx"],
            log_path=log_path,
        )
        assert ok["disposition"] == "VERIFIED_BY_HOST"
        assert bad["disposition"] == "FAILED_OBLIGATION"
        assert bad["self_promotion_blocked"] is True


def test_generated_receipts_validity_and_authority_effect() -> None:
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

    woland_pkts = json.loads((RECEIPTS_DIR / "woland_sample_packets.json").read_text(encoding="utf-8"))["packets"]
    for pkt in woland_pkts:
        assert 1000 <= pkt["estimated_tokens"] <= 2000
        assert pkt["within_target_1000_2000_band"] is True

    bridges = json.loads((RECEIPTS_DIR / "ir_families_and_bridges.json").read_text(encoding="utf-8"))["scientific_bridges"]
    assert len(bridges) == 8
    for b in bridges:
        assert b["terms"] and b["excluded_scope"]
