"""Round-3 duration-profile + refusal tests (PL-GTOC-15 rail).

These tests prove the generic research rail refuses the mission's enumerated
failure modes and that the new ``duration_profile`` adapter is honest: it
reproduces all four paper classes from exact arithmetic, never forces a label,
and carries ``authority_effect = "none"``.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from omega_contract_core.kinds import AuthorityEffect
from omega_research_engine import (
    DurationClass,
    DurationProfileError,
    HOST_EVALUATOR_ID,
    classify_verdict,
    profile_from_problem,
)
from omega_pipelines.omega_engine_prompt_intake_pipeline import (
    DDAEmissionCollision,
    emit_dda_module,
)

from omega_pipelines.research_pipeline import OmegaResearchPipeline
from omega_solvers.universal_solver import (
    UniversalSolverRefusal,
    build_universal_obstruction_receipt,
    parse_research_proposal,
    replay_dda_payload,
    unsupported_obligation_reason,
)
from omega_kernels.sweep import ResearchGate, ResearchTerminal
from omega_symbol_game import ClaimKind, ResearchClaim, ResearchMode, ResearchProposal
from omega_solvers.finite_cochain_obstruction_solver import Verdict

# --- fixtures: one carrier per paper class ---------------------------------

CLOSED_NON_EXACT = {
    "dimensions": (3, 3, 0),
    "d0": ((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
    "d1": (),
    "beta": (1, 1, 1),
}
EXACT = {
    "dimensions": (3, 3, 1),
    "d0": ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
    "d1": ((1, 1, -1),),
    "beta": (1, 2, 3),
}
ACTIVE_CLOSURE_FAILURE = {
    "dimensions": (3, 3, 1),
    "d0": ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
    "d1": ((1, 1, -1),),
    "beta": (1, 2, 4),
}
EXACTNESS_UNDETERMINED = {
    "dimensions": (2, 2, 1),
    "d0": ((-1, 1), (-1, 1)),
    "d1": ((1, 1),),
    "beta": (1, 1),
}


def _paper(tmp_path: Path) -> Path:
    paper = tmp_path / "paper.md"
    paper.write_text("# Paper\n\nPL-GTOC-15 remains open.\n", encoding="utf-8")
    return paper


def _proposal(
    packet,
    *,
    carrier=CLOSED_NON_EXACT,
    verdict="closed_residual",
    summary="Classify one finite duration carrier.",
    model_id=None,
    seed_sha256=None,
    target_path="paper.md",
) -> ResearchProposal:
    return ResearchProposal(
        proposal_id="prop-round3-test",
        seed_sha256=seed_sha256 or packet.packet_sha256,
        model_id=model_id or packet.proposer_id,
        target_path=target_path,
        summary=summary,
        proposed_change="Keep PL-GTOC-15 open and attach the local receipt.",
        claims=(
            ResearchClaim(
                claim_id="claim-duration-local",
                text="tau lands in one paper class on this finite carrier.",
                kind=ClaimKind.CONDITIONAL,
                hypotheses=("D1D0_ZERO_CONTRACT",),
                evidence_refs=("paper.md#6.3",),
                falsifier="the Crucible returns none or more than one class.",
            ),
        ),
        proof_obligations=("PL-GTOC-15",),
        cochain_problem=dict(carrier),
        declared_cochain_verdict=verdict,
        authority_effect=AuthorityEffect.None_,
    )


# --- all four representable classes ----------------------------------------


@pytest.mark.parametrize(
    "carrier,expected",
    [
        (EXACT, DurationClass.EXACT),
        (CLOSED_NON_EXACT, DurationClass.CLOSED_NON_EXACT),
        (ACTIVE_CLOSURE_FAILURE, DurationClass.ACTIVE_CLOSURE_FAILURE),
        (EXACTNESS_UNDETERMINED, DurationClass.EXACTNESS_UNDETERMINED),
    ],
)
def test_all_four_paper_classes_reproduced(carrier, expected):
    profile = profile_from_problem(
        carrier["dimensions"], carrier["d0"], carrier["d1"], carrier["beta"]
    )
    assert profile.duration_class is expected
    assert profile.authority_effect == "none"
    # the classification is content-addressed to the exact Crucible evidence
    assert len(profile.crucible_evidence_sha256) == 64


def test_valid_complex_verdict_map_is_total_and_disjoint():
    valid_verdicts = (
        Verdict.EXACT_REPAIR,
        Verdict.CLOSED_RESIDUAL,
        Verdict.CURVATURE,
    )
    seen = {classify_verdict(verdict) for verdict in valid_verdicts}
    assert seen == {
        DurationClass.EXACT,
        DurationClass.CLOSED_NON_EXACT,
        DurationClass.ACTIVE_CLOSURE_FAILURE,
    }
    with pytest.raises(DurationProfileError, match="CochainAnalysis"):
        classify_verdict(Verdict.INVALID_COMPLEX)


def test_undetermined_is_not_a_nonexactness_claim():
    profile = profile_from_problem(**EXACTNESS_UNDETERMINED)
    assert profile.duration_class is DurationClass.EXACTNESS_UNDETERMINED
    # honest fence: the rationale must not claim nonexactness
    assert "nonexact" in profile.rationale.lower()
    assert "never a claim of nonexactness" in profile.rationale.lower()


def test_invalid_complex_uses_paper_machine_receipts_before_undetermined():
    exact = profile_from_problem(
        dimensions=(2, 2, 1),
        d0=((-1, 1), (-1, 1)),
        d1=((1, 1),),
        beta=(0, 0),
    )
    active = profile_from_problem(
        dimensions=(2, 2, 1),
        d0=((-1, 1), (-1, 1)),
        d1=((1, 1),),
        beta=(1, 0),
    )
    conflicting = profile_from_problem(**EXACTNESS_UNDETERMINED)
    insufficient = profile_from_problem(
        dimensions=(2, 2, 1),
        d0=((-1, 1), (-1, 1)),
        d1=((1, 1),),
        beta=(1, -1),
    )

    assert exact.crucible_verdict is Verdict.INVALID_COMPLEX
    assert exact.duration_class is DurationClass.EXACT
    assert exact.primitive_witness == ("0/1", "0/1")
    assert exact.cohomological_reading_licensed is False

    assert active.crucible_verdict is Verdict.INVALID_COMPLEX
    assert active.duration_class is DurationClass.ACTIVE_CLOSURE_FAILURE
    assert active.primitive_witness is None
    assert active.closure_defect == ("1/1",)
    assert active.cohomological_reading_licensed is False

    assert conflicting.crucible_verdict is Verdict.INVALID_COMPLEX
    assert conflicting.duration_class is DurationClass.EXACTNESS_UNDETERMINED
    assert conflicting.primitive_witness is not None
    assert conflicting.closure_defect == ("2/1",)

    assert insufficient.crucible_verdict is Verdict.INVALID_COMPLEX
    assert insufficient.duration_class is DurationClass.EXACTNESS_UNDETERMINED
    assert insufficient.primitive_witness is None
    assert insufficient.closure_defect == ("0/1",)
    assert insufficient.cohomological_reading_licensed is False


def test_profile_declares_rational_coefficient_domain():
    profile = profile_from_problem(
        dimensions=(1, 1, 0),
        d0=((2,),),
        d1=(),
        beta=(1,),
    )

    assert profile.coefficient_domain == "Q"
    assert profile.duration_class is DurationClass.EXACT
    assert profile.primitive_witness == ("1/2",)


def test_closed_nonexact_profile_carries_typed_period_evidence():
    profile = profile_from_problem(**CLOSED_NON_EXACT)

    assert profile.duration_class is DurationClass.CLOSED_NON_EXACT
    assert profile.period_witness is not None
    assert profile.period_boundary_defect == ("0/1", "0/1", "0/1")
    assert profile.period_pairing == "1/1"
    assert profile.period_is_boundary is False


def test_universal_receipt_carries_rational_period_evidence(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )

    payload = build_universal_obstruction_receipt(
        packet, _proposal(packet)
    ).canonical_payload()
    exact = payload["mechanical_evidence"]["exact_cochain"]

    assert exact["coefficient_domain"] == "Q"
    assert exact["period_witness"] is not None
    assert exact["period_boundary_defect"] == ["0/1", "0/1", "0/1"]
    assert exact["period_pairing"] == "1/1"
    assert exact["period_is_boundary"] is False


# --- generic (not PL-GTOC-11-specific) unsupported-obligation text ----------


@pytest.mark.parametrize("obligation", ["PL-GTOC-15", "PL-GTOC-11", "WD-TD-1"])
def test_unsupported_reason_is_generic(obligation):
    reason = unsupported_obligation_reason(obligation)
    assert obligation in reason
    assert "group-closure" not in reason
    assert "coboundary-homomorphism" not in reason


def test_universal_receipt_unsupported_reason_generic_for_gtoc15(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    receipt = build_universal_obstruction_receipt(
        packet, _proposal(packet)
    ).canonical_payload()
    entry = receipt["unsupported_paper_obligations"][0]
    assert entry["proof_obligation"] == "PL-GTOC-15"
    assert "group-closure" not in entry["reason"]
    assert "coboundary-homomorphism" not in entry["reason"]
    assert "PL-GTOC-15" in entry["reason"]


# --- enumerated refusals ----------------------------------------------------


def test_refuses_wrong_seed_hash(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    payload = _proposal(packet, seed_sha256="0" * 64).canonical_payload()
    with pytest.raises(UniversalSolverRefusal, match="seed hash"):
        parse_research_proposal(packet, payload)


def test_refuses_wrong_model_identity(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    payload = _proposal(packet, model_id="counterfeit:model").canonical_payload()
    with pytest.raises(UniversalSolverRefusal, match="identity"):
        parse_research_proposal(packet, payload)


def test_refuses_target_outside_frozen_corpus(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(packet, target_path="not_in_corpus.md")
    # universal receipt refuses a target absent from the corpus
    with pytest.raises(
        UniversalSolverRefusal, match="not present in the frozen corpus"
    ):
        build_universal_obstruction_receipt(packet, proposal)
    # and the fidelity gate fails
    evaluation = engine.evaluate(packet, proposal, HOST_EVALUATOR_ID)
    fidelity = next(g for g in evaluation.gates if g.gate is ResearchGate.FIDELITY)
    assert "TARGET_OUTSIDE_FROZEN_CORPUS" in fidelity.reason_code


def test_refuses_frozen_corpus_mutation(tmp_path):
    engine = OmegaResearchPipeline()
    paper = _paper(tmp_path)
    packet = engine.start(paper, "obj", "id:proposer", mode=ResearchMode.FAST)
    proposal = _proposal(packet)
    paper.write_text("# Paper\n\nMUTATED after freezing.\n", encoding="utf-8")
    evaluation = engine.evaluate(packet, proposal, HOST_EVALUATOR_ID)
    assert evaluation.terminal is ResearchTerminal.REFUSED


def test_refuses_same_identity_strict_self_review(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(_paper(tmp_path), "obj", "codex", mode=ResearchMode.STRICT)
    with pytest.raises(ValueError, match="independent proposer"):
        engine.evaluate(packet, _proposal(packet), "codex")


def test_refuses_fabricated_authority_language(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(
        packet, summary="This result is human approved and mints authority."
    )
    evaluation = engine.evaluate(packet, proposal, HOST_EVALUATOR_ID)
    assert evaluation.terminal is ResearchTerminal.REFUSED
    firewall = next(
        g for g in evaluation.gates if g.gate is ResearchGate.AUTHORITY_FIREWALL
    )
    assert firewall.reason_code == "MODEL_AUTHORITY_CLAIM_DETECTED"


def test_refuses_ragged_cochain_data(tmp_path):
    with pytest.raises(DurationProfileError):
        profile_from_problem(
            dimensions=(3, 3, 1),
            d0=((-1, 1, 0), (0, -1), (-1, 0, 1)),  # ragged row
            d1=((1, 1, -1),),
            beta=(1, 2, 3),
        )
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    ragged = {
        "dimensions": (3, 3, 1),
        "d0": ((-1, 1, 0), (0, -1), (-1, 0, 1)),
        "d1": ((1, 1, -1),),
        "beta": (1, 2, 3),
    }
    proposal = _proposal(packet, carrier=ragged, verdict="exact_repair")
    with pytest.raises(UniversalSolverRefusal, match="invalid finite cochain problem"):
        build_universal_obstruction_receipt(packet, proposal)


def test_refuses_declared_mechanical_verdict_mismatch(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    # carrier is closed_residual but the proposal declares curvature
    proposal = _proposal(packet, verdict="curvature")
    evaluation = engine.evaluate(packet, proposal, HOST_EVALUATOR_ID)
    mechanical = next(g for g in evaluation.gates if g.gate is ResearchGate.MECHANICAL)
    assert mechanical.reason_code == "DECLARED_COHCHAIN_VERDICT_MISMATCH"
    assert evaluation.terminal is ResearchTerminal.REPAIR_REQUIRED


def test_refuses_broken_parent_ledger_hash(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    from omega_symbol_game.research_packets import ResearchSeedPacket

    with pytest.raises(ValueError, match="parent_ledger_sha256"):
        ResearchSeedPacket(
            corpus=packet.corpus,
            objective=packet.objective,
            proposer_id=packet.proposer_id,
            mode=packet.mode,
            parent_ledger_sha256="not-a-valid-hash",
        )


# --- adversarial gate stays OPEN in strict mode (no self-review) ------------


def test_strict_run_blocks_on_open_adversary(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "producer:id", mode=ResearchMode.STRICT
    )
    evaluation = engine.evaluate(packet, _proposal(packet), HOST_EVALUATOR_ID)
    # no external adversary receipt supplied -> ORACLE_NEEDED, gate OPEN
    assert evaluation.terminal is ResearchTerminal.ORACLE_NEEDED
    assert "ADVERSARIAL_REVIEW_REQUIRED" in evaluation.focus_codes


# --- DDA replay, tamper, collision, no-exec ---------------------------------


def test_dda_tamper_is_refused(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    receipt = build_universal_obstruction_receipt(packet, _proposal(packet))
    payload = receipt.canonical_payload()
    payload["cochain_problem"] = dict(payload["cochain_problem"])
    payload["cochain_problem"]["beta"] = [9, 9, 9]
    with pytest.raises(UniversalSolverRefusal, match="mechanical replay mismatch"):
        replay_dda_payload(payload)


def test_dda_collision_is_refused(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(packet)
    path = emit_dda_module(packet, proposal, tmp_path)
    path.write_bytes(path.read_bytes() + b"\n# tampered\n")
    with pytest.raises(DDAEmissionCollision):
        emit_dda_module(packet, proposal, tmp_path)


def test_dda_module_has_no_arbitrary_executable_code(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(packet)
    path = emit_dda_module(packet, proposal, tmp_path)
    source = path.read_text(encoding="utf-8")
    assert "exec(" not in source
    assert "eval(" not in source
    assert proposal.proposed_change not in source  # no model prose executed


def test_generated_dda_module_replays_by_direct_execution(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(packet)
    receipt = build_universal_obstruction_receipt(packet, proposal)
    path = emit_dda_module(packet, proposal, tmp_path)
    # In the real run bundle the module sits at python/runs/<run>/ so its own
    # parents[2] bootstrap finds the package; emitted to tmp_path we hand it the
    # package root via PYTHONPATH so direct execution is still genuine.
    py_root = Path(__file__).resolve().parents[1]
    env = {**os.environ, "PYTHONPATH": str(py_root)}
    result = subprocess.run(
        [sys.executable, str(path)],
        capture_output=True,
        text=True,
        cwd=str(tmp_path),
        env=env,
    )
    assert result.returncode == 0, result.stderr
    assert result.stdout.strip() == receipt.receipt_sha256


# --- determinism ------------------------------------------------------------


def test_deterministic_reruns(tmp_path):
    engine = OmegaResearchPipeline()
    packet = engine.start(
        _paper(tmp_path), "obj", "id:proposer", mode=ResearchMode.FAST
    )
    proposal = _proposal(packet)
    first = build_universal_obstruction_receipt(packet, proposal).receipt_sha256
    second = build_universal_obstruction_receipt(packet, proposal).receipt_sha256
    assert first == second
    p1 = profile_from_problem(**CLOSED_NON_EXACT).profile_sha256
    p2 = profile_from_problem(**CLOSED_NON_EXACT).profile_sha256
    assert p1 == p2


# --- floating diagnostics are not exact classification ----------------------


def test_hodge_is_diagnostic_not_classification():
    from omega_research_engine import _spectral_hodge_record

    record = _spectral_hodge_record()
    assert "why_diagnostic_not_proof" in record
    assert record["authority_effect"] == "none"
    # the class of the same carrier comes from the EXACT crucible, not the spectrum
    profile = profile_from_problem(**EXACT)
    assert profile.duration_class is DurationClass.EXACT


def test_bounded_search_declares_box_and_makes_no_universal_claim():
    from omega_research_engine import _bounded_search_record

    record = _bounded_search_record()
    assert "declared_bound" in record
    assert "box only" in record["exhaustion_claim"]
    # ClosedNonExact cannot occur on the exact carrier's box: absence-in-box only
    assert record["class_tally"]["ClosedNonExact"] == 0
    assert "universal" in record["exhaustion_claim"].lower()


def test_round_three_records_rational_scope_and_period_witness():
    from omega_research_engine import FIXTURES, _fixture_record

    record = _fixture_record("ClosedNonExact", FIXTURES["ClosedNonExact"])

    assert record["coefficient_carrier"] == "Q (exact rationals)"
    assert record["integer_input_embedding"] is True
    assert record["period_witness"] is not None
    assert record["period_pairing"] == "1/1"


def test_round_three_audits_every_invalid_complex_receipt_combination():
    from omega_research_engine import _invalid_complex_branch_audit

    audit = _invalid_complex_branch_audit()

    assert audit["coefficient_domain"] == "Q"
    assert audit["all_branches_match"] is True
    assert audit["cohomological_reading_licensed"] is False
    assert {
        name: record["paper_profile_verdict"] for name, record in audit["cases"].items()
    } == {
        "closed_with_potential": "Exact",
        "nonclosed_without_potential": "ActiveClosureFailure",
        "nonclosed_with_potential": "ExactnessUndetermined",
        "closed_without_potential": "ExactnessUndetermined",
    }
    assert all(
        record["cohomological_reading_licensed"] is False
        for record in audit["cases"].values()
    )
