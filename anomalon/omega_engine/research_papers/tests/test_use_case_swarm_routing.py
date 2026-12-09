"""Tests for Operad Swarm Deliberation Routing."""

import pytest

from anomalon.omega_engine.research_papers.domain.models.paper_spec import (
    EADCAddress,
    MonographEnvelope,
    PaperSpecification,
    Section,
)
from anomalon.omega_engine.research_papers.domain.swarms.deliberation import ConsensusStatus
from anomalon.omega_engine.research_papers.use_cases.swarm_orchestrator import SwarmOrchestrator
from omega_engine_woland.runtime import build_woland_swarm
from omega_engine_woland.use_cases.base_swarm.specializations import OmegaEnginePaperReviewSwarm


@pytest.fixture
def orchestrator(tmp_path) -> SwarmOrchestrator:
    return SwarmOrchestrator(build_woland_swarm(OmegaEnginePaperReviewSwarm, repo_root=tmp_path))


def test_clean_screens_do_not_reach_consensus_without_the_woland_gate(orchestrator) -> None:
    sections = tuple(
        Section(id=f"sec_{i}", title=f"Section {i}", level=2, content="Bounded analysis.")
        for i in range(1, 7)
    )
    env = MonographEnvelope(
        title="Valid Swarm Monograph",
        abstract="A mathematically bounded monograph on finite obstruction complexes.",
        sections=sections,
        keywords=("CODA",),
        authority_effect="None",
    )
    paper = PaperSpecification(
        paper_id="P_SWARM_001",
        title="Valid Swarm Monograph",
        eadc_address=EADCAddress.parse("EA:005.coda.001"),
        authors=("Author 1",),
        abstract=env.abstract,
        monograph=env,
    )

    clean_content = (
        "---\ntitle: Valid Swarm Monograph\n---\n"
        "# Valid Swarm Monograph\n\n"
        "This experimental model supports the bounded claim under declared assumptions.\n"
    )

    bout = orchestrator.run_review_bout(paper, None, clean_content)

    assert len(bout.turns) == 5
    assert all(turn.passed_checks for turn in bout.turns)
    # Every screen passed, but a fixture bout never reaches CheckPassed: no consensus.
    assert bout.woland_receipt_id
    assert bout.routing_terminal != "CheckPassed"
    assert bout.status == ConsensusStatus.DIALETHEIC_TENSION
    assert bout.unresolved_objections == (
        f"Woland: the review bout ended on {bout.routing_terminal}",
    )


def test_swarm_deliberation_objection_on_hype(orchestrator) -> None:
    # 6 sections but contains forbidden hype words
    sections = tuple(
        Section(id=f"sec_{i}", title=f"Section {i}", level=2, content="Content")
        for i in range(1, 7)
    )
    env = MonographEnvelope(
        title="Hype Monograph",
        abstract="Abstract with claims.",
        sections=sections,
        keywords=("CODA",),
        authority_effect="None",
    )
    paper = PaperSpecification(
        paper_id="P_SWARM_002",
        title="Hype Monograph",
        eadc_address=EADCAddress.parse("EA:005.coda.001"),
        authors=("Author 1",),
        abstract=env.abstract,
        monograph=env,
    )

    hype_content = "This paper fundamentally proves a universal result that is flawless.\n"

    bout = orchestrator.run_review_bout(paper, None, hype_content)

    assert bout.status == ConsensusStatus.DIALETHEIC_TENSION
    assert len(bout.unresolved_objections) > 0
    assert any("Thanatos" in obj for obj in bout.unresolved_objections)


def test_audit_review_obligations_vector_and_quantum_observer_geometries(orchestrator, tmp_path) -> None:
    from pathlib import Path
    paper_dir = Path("omega_engine_atlas/006_vector_and_quantum_observer_geometries")
    monograph_path = paper_dir / "vector_and_quantum_observer_geometries.md"
    assert monograph_path.is_file(), monograph_path

    bout = orchestrator.audit_review_obligations(
        paper_dir=paper_dir,
        monograph_path=monograph_path,
        paper_id="006_vector_and_quantum_observer_geometries",
        emit_witnesses_dir=tmp_path,
    )

    assert bout.status == ConsensusStatus.DIALETHEIC_TENSION
    assert len(bout.unresolved_objections) == 8
    assert len(bout.witness_records) == 8
    expected_ids = {"B01", "B02", "B03", "B04", "B05", "B06", "D02", "D04"}
    assert {w.check_id for w in bout.witness_records} == expected_ids
    assert all(w.status == "NOT_VERIFIED" for w in bout.witness_records)
    for cid in expected_ids:
        assert (tmp_path / f"witness_{cid}.json").exists()


def test_audit_review_obligations_the_authority_gap(orchestrator, tmp_path) -> None:
    from pathlib import Path
    paper_dir = Path("omega_engine_atlas/005_the_authority_gap")
    monograph_path = paper_dir / "the_authority_gap.md"
    assert monograph_path.is_file(), monograph_path

    bout = orchestrator.audit_review_obligations(
        paper_dir=paper_dir,
        monograph_path=monograph_path,
        paper_id="005_the_authority_gap",
        emit_witnesses_dir=tmp_path,
        auto_remediate=True,
    )

    assert bout.status == ConsensusStatus.DIALETHEIC_TENSION
    assert len(bout.unresolved_objections) == 8
    assert len(bout.witness_records) == 8
    expected_ids = {"B01", "B02", "B03", "B04", "B05", "B06", "D02", "D04"}
    assert {w.check_id for w in bout.witness_records} == expected_ids
    assert all(w.status == "NOT_VERIFIED" for w in bout.witness_records)
    for cid in expected_ids:
        assert (tmp_path / f"witness_{cid}.json").exists()


def test_audit_review_obligations_never_rewrites_a_claim(orchestrator, tmp_path) -> None:
    paper_dir = tmp_path / "paper"
    paper_dir.mkdir()
    test_mono = paper_dir / "test_monograph.md"
    content_with_hype = "This paper proves a universal result.\n"
    test_mono.write_text(content_with_hype, encoding="utf-8")

    bout = orchestrator.audit_review_obligations(
        paper_dir=paper_dir,
        monograph_path=test_mono,
        paper_id="coda_q",
        auto_remediate=True,
    )

    assert bout.status == ConsensusStatus.DIALETHEIC_TENSION
    assert all(w.status == "NOT_VERIFIED" for w in bout.witness_records)
    assert test_mono.read_text(encoding="utf-8") == content_with_hype


def test_screen_findings_reach_the_bout_as_seat_evidence(orchestrator) -> None:
    sections = tuple(
        Section(id=f"sec_{i}", title=f"Section {i}", level=2, content="Content")
        for i in range(1, 7)
    )
    env = MonographEnvelope(
        title="Continuum Monograph",
        abstract="A continuum bound.",
        sections=sections,
        keywords=("CODA",),
        authority_effect="None",
    )
    paper = PaperSpecification(
        paper_id="P_SWARM_003",
        title="Continuum Monograph",
        eadc_address=EADCAddress.parse("EA:005.coda.001"),
        authors=("Author 1",),
        abstract=env.abstract,
        monograph=env,
    )
    calls = []
    run_bout = orchestrator.woland.run_bout

    def recording(objective, task_key, **kwargs):
        calls.append((objective, kwargs))
        return run_bout(objective, task_key, **kwargs)

    orchestrator.woland.run_bout = recording
    bout = orchestrator.run_review_bout(paper, None, "The bound naturally follows.\n")

    (objective, kwargs), = calls
    evidence = kwargs["carrier_context"]["screen_evidence"]
    assert len(evidence["seat_koroviev"]) == 1 and "naturally follows" in evidence["seat_koroviev"][0]
    assert len(evidence["seat_margarita"]) == 1 and evidence["seat_margarita"][0].startswith("[SQ_002]")
    # The critic reads the objective, so the findings are in it too.
    assert "naturally follows" in objective and "[SQ_002]" in objective
    # The native bout accepts the evidence and still runs to a receipt.
    assert bout.woland_receipt_id
