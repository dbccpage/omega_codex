"""Focused tests for paper→proof typed handoff (not executed in this session)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_pipelines.proof_obligation_pipeline import (
    compile_proof_obligation_artifact,
)

from omega_research_engine.proof_obligation_bridge import (
    AUTHORITY_EFFECT,
    HANDOFF_SCHEMA,
    MAX_REPAIR_ATTEMPTS,
    ProofBridgeError,
    ProofStatus,
    RETURN_SCHEMA,
    build_proof_candidate_receipt,
    compile_proof_obligation,
    refuse_free_form_proofer_seed,
    verify_proof_return,
)
from omega_research_engine.rip_papers_policy import (
    StageEligibility,
    evaluate_adversary_receipt,
    run_rip_papers_policy,
)


def _finding() -> dict:
    span = b"selected claim text"
    return {
        "finding_id": "F-UNBOUND-LOG-CORPUS",
        "claim_id": "C-001",
        "paper_path": "tests_mvp/fixtures/009_gtoc_ground_up_iteration/001_gtoc_time.md",
        "paper_sha256": "a" * 64,
        "source_span": {"start_byte": 10, "end_byte": 10 + len(span)},
        "span_text": span.decode("utf-8"),
        "theorem_statement": "composition of retractions is a retraction",
        "hypotheses": ["retraction r", "retraction s"],
        "scope": "sole_paper_carrier",
        "nonclaims": ["does not claim Lean seal"],
        "cochain_fields": {
            "carrier": "paper bytes",
            "C0": "defs",
            "C1": "unbound log entries",
            "ZeroRel": "",
            "Q1": "provenance obligations",
            "d0": "textual repair",
            "d1": "",
        },
        "lean": {
            "target": "PaperGT000.Composition",
            "statement_hash": "b" * 64,
            "import_hash": "c" * 64,
            "print_axioms_evidence_shape": "sorry_free_empty_axiom_list",
        },
        "rust_witness_required": False,
    }


def _compile(**kwargs):
    base = dict(
        finding=_finding(),
        parent_sweep_run_id="20260723T213056Z_251ece136828",
        verified_bundle_hash="d" * 64,
        base_git_commit="e" * 40,
        candidate_sha256="f" * 64,
        carrier_sha256="1" * 64,
        producer_id="paper-sweep-producer",
        producer_provider_id="local-structural-producer",
        required_evaluator_id="paper-sweep-adversary-required",
    )
    output_path = kwargs.pop("output_path", None)
    base.update(kwargs)
    if output_path is not None:
        return compile_proof_obligation_artifact(output_path=output_path, **base)
    return compile_proof_obligation(**base)


def test_packet_source_span_carrier_hash_tamper() -> None:
    result = _compile()
    handoff = result["handoff"]
    assert handoff["schema"] == HANDOFF_SCHEMA
    assert handoff["authority_effect"] == AUTHORITY_EFFECT
    assert result["successor_packet_candidate"]["auto_execute"] is False

    ret = build_proof_candidate_receipt(
        handoff=handoff,
        pipeline_completed=True,
        proof_status=ProofStatus.CANDIDATE_GENERATED,
        producer_provider_id="local-structural-producer",
        evaluator_provider_id="independent-evaluator",
        attempt=1,
        candidate_artifact_sha256="2" * 64,
    )
    assert ret["schema"] == RETURN_SCHEMA
    assert ret["closes_proof_signoff"] is False
    assert ret["pipeline_completed"] is True
    assert ret["proof_status"] == "CandidateGenerated"

    # carrier tamper
    with pytest.raises(ProofBridgeError, match="carrier"):
        verify_proof_return(
            handoff=handoff,
            return_receipt=ret,
            carrier_bytes=b"wrong",
        )
    # span tamper
    with pytest.raises(ProofBridgeError, match="span"):
        verify_proof_return(
            handoff=handoff,
            return_receipt=ret,
            span_bytes=b"not-the-span",
        )
    # receipt hash tamper
    bad = dict(ret)
    bad["receipt_sha256"] = "0" * 64
    with pytest.raises(ProofBridgeError, match="receipt_sha256"):
        verify_proof_return(handoff=handoff, return_receipt=bad)


def test_refuse_free_form_proofer_input() -> None:
    with pytest.raises(ProofBridgeError, match="free-form"):
        refuse_free_form_proofer_seed("prove uniqueness of identity")
    with pytest.raises(ProofBridgeError, match="schema"):
        refuse_free_form_proofer_seed({"schema": "not-handoff"})


def test_self_review_rejection() -> None:
    handoff = _compile()["handoff"]
    ret = build_proof_candidate_receipt(
        handoff=handoff,
        pipeline_completed=True,
        proof_status=ProofStatus.CANDIDATE_GENERATED,
        producer_provider_id="same-provider",
        evaluator_provider_id="same-provider",
        attempt=1,
    )
    with pytest.raises(ProofBridgeError, match="self-review"):
        verify_proof_return(handoff=handoff, return_receipt=ret)


def test_fabricated_i3_rejection() -> None:
    handoff = _compile()["handoff"]
    ret = build_proof_candidate_receipt(
        handoff=handoff,
        pipeline_completed=True,
        proof_status=ProofStatus.CANDIDATE_GENERATED,
        producer_provider_id="p1",
        evaluator_provider_id="e1",
        attempt=1,
    )
    # inject fabricated I3 claim
    body = {k: v for k, v in ret.items() if k != "receipt_sha256"}
    body["independence_class"] = "I3_CROSS_MODEL"
    body["fabricated"] = True
    from omega_symbol_game.research_packets import digest_payload

    body["receipt_sha256"] = digest_payload(body)
    with pytest.raises(ProofBridgeError, match="fabricated|I3"):
        verify_proof_return(handoff=handoff, return_receipt=body)


def test_three_attempt_enforcement() -> None:
    handoff = _compile()["handoff"]
    assert handoff["max_repair_attempts"] == MAX_REPAIR_ATTEMPTS
    with pytest.raises(ProofBridgeError, match="attempt"):
        build_proof_candidate_receipt(
            handoff=handoff,
            pipeline_completed=True,
            proof_status=ProofStatus.CANDIDATE_GENERATED,
            producer_provider_id="p1",
            evaluator_provider_id="e1",
            attempt=4,
        )


def test_returned_candidates_cannot_close_proof_or_release() -> None:
    handoff = _compile()["handoff"]
    ret = build_proof_candidate_receipt(
        handoff=handoff,
        pipeline_completed=True,
        proof_status=ProofStatus.CANDIDATE_GENERATED,
        producer_provider_id="p1",
        evaluator_provider_id="e1",
        attempt=1,
    )
    ok = verify_proof_return(handoff=handoff, return_receipt=ret)
    assert ok["closes_proof_signoff"] is False
    assert ok["closes_release"] is False
    assert ok["authority_effect"] == AUTHORITY_EFFECT
    # forced close flags refused
    body = {k: v for k, v in ret.items() if k != "receipt_sha256"}
    body["closes_proof_signoff"] = True
    from omega_symbol_game.research_packets import digest_payload

    body["receipt_sha256"] = digest_payload(body)
    with pytest.raises(ProofBridgeError, match="proof signoff"):
        verify_proof_return(handoff=handoff, return_receipt=body)


def test_adversary_only_acceptance_cannot_yield_stabilized_survivor() -> None:
    carrier = "a" * 64
    external = {
        "status": "ACCEPT",
        "independence_class": "I3_CROSS_MODEL",
        "carrier_sha256": carrier,
        "receipt_kind": "external_role_receipt",
    }
    receipts, handoff = run_rip_papers_policy(
        producer_id="producer",
        adversary_id="adversary",
        producer_model_id="model-a",
        adversary_model_id="model-b",
        adversary_receipt=external,
        frozen_carrier_sha256=carrier,
        attempt=1,
    )
    proof = [r for r in receipts if r.role.value == "proof_signoff"][0]
    assert proof.status == StageEligibility.NOT_ELIGIBLE
    assert handoff.workflow_terminal != "StabilizedSurvivor"
    assert "BLOCKED@proof" in handoff.workflow_state
    assert handoff.mathematical_terminal == "OpenObstruction"
    assert handoff.authority_effect == "None"
    assert handoff.closed is False


def test_authority_effect_none_on_new_artifacts(tmp_path: Path) -> None:
    out = tmp_path / "handoff.json"
    result = _compile(output_path=out)
    assert result["authority_effect"] == AUTHORITY_EFFECT
    assert result["handoff"]["authority_effect"] == AUTHORITY_EFFECT
    assert result["successor_packet_candidate"]["authority_effect"] == AUTHORITY_EFFECT
    on_disk = json.loads(out.read_text(encoding="utf-8"))
    assert on_disk["handoff"]["authority_effect"] == AUTHORITY_EFFECT


def test_same_model_adversary_refused() -> None:
    ok, reason = evaluate_adversary_receipt(
        producer_id="p",
        adversary_id="a",
        adversary_model_id="same",
        producer_model_id="same",
        receipt={
            "status": "ACCEPT",
            "independence_class": "I3_CROSS_MODEL",
            "carrier_sha256": "a" * 64,
        },
        frozen_carrier_sha256="a" * 64,
    )
    assert ok is False
    assert "same-model" in reason
