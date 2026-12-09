"""Tests for Channel E Isolated Runtime Verification (E04 and E05)."""

from pathlib import Path

from anomalon.omega_engine.research_papers.use_cases.channel_e_verification import (
    ChannelEVerificationUseCase,
    E04AdversarialReceipt,
    E05TamperRejectionReceipt,
)


def test_channel_e_verification_coda_q(tmp_path: Path) -> None:
    paper_dir = Path("omega_engine_atlas/006_vector_and_quantum_observer_geometries")
    if not (paper_dir / "code" / "tests" / "test_coda_q_core_refusals.py").exists():
        return

    e04, e05 = ChannelEVerificationUseCase.verify_channel_e(
        paper_dir=paper_dir,
        emit_evidence_dir=tmp_path,
        snapshot_sha256="0cc3045a8433b2e6251d4d3262afc4840baefe3208f11d5714f9d8fcc76d9f66",
        paper_id="coda_q",
        update_bundle=False,
    )

    # Check E04
    assert isinstance(e04, E04AdversarialReceipt)
    assert e04.check_id == "E04"
    assert e04.status == "PASS"
    assert e04.pytest_exit_code == 0
    assert e04.passed_pytest_tests == 13
    assert e04.probes_evaluated == 9
    assert e04.probes_refused == 9
    assert e04.authority_effect == "None"
    assert (tmp_path / "adversarial_refusal_receipt.json").exists()

    # Check E05
    assert isinstance(e05, E05TamperRejectionReceipt)
    assert e05.check_id == "E05"
    assert e05.status == "PASS"
    assert e05.pytest_exit_code == 0
    assert e05.passed_pytest_tests == 4
    assert e05.mutants_evaluated == 4
    assert e05.mutants_killed == 4
    assert e05.authority_effect == "None"
    assert (tmp_path / "tamper_rejection_receipt.json").exists()
