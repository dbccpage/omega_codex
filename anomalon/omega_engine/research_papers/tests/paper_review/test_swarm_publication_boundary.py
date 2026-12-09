"""The public swarm API must execute the same severe gate as the CLI."""

import pytest

from anomalon.omega_engine.research_papers.use_cases import paper_review_swarm as swarm


def test_empty_manuscript_cannot_be_ready(tmp_path):
    manuscript = tmp_path / "paper.md"
    manuscript.write_text("# An empty candidate\n\nNo results are supplied.\n", encoding="utf-8")
    receipt = swarm.run_swarm_review(str(manuscript), fuel=0)
    assert receipt.overall_status == "NEEDS_REVISION"
    assert receipt.summary["verdict"] == "NOT READY FOR ZENODO REPUBLICATION"
    assert len(receipt.stages) == 8
    severe = receipt.stages[-1]
    assert severe.stage_index == 99
    assert severe.status == "BLOCKED"


@pytest.mark.parametrize("status", ["NOT_VERIFIED", "SKIPPED", "UNKNOWN"])
def test_unknown_gate_status_cannot_be_accepted(tmp_path, monkeypatch, status):
    manuscript = tmp_path / "paper.md"
    manuscript.write_text("# A candidate\n", encoding="utf-8")
    monkeypatch.setattr(
        swarm, "run_stage_omega", lambda *_: swarm.StageResult(99, "severe", status)
    )
    receipt = swarm.run_swarm_review(str(manuscript), fuel=0)
    assert receipt.overall_status == "NEEDS_REVISION"
    assert "Stage 99 (severe)" in receipt.summary["obstruction_report"]["blocked_stages"]
