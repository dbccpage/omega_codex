"""Tests for StageRunnerUseCase in paper_iteration use cases."""

from anomalon.omega_engine.research_papers.use_cases.paper_iteration.stage_runner import StageRunnerUseCase


def test_stage_runner_execute_all_stages_default():
    runner = StageRunnerUseCase()
    results = runner.execute_all_stages("omega_research/programs/test_paper")
    assert len(results) == len(StageRunnerUseCase.STAGES)
    for r in results:
        assert r.status == "NOT_ATTEMPTED"
        assert not r.evidence_eligible
        assert "Eligibility projection only" in r.output_message


def test_stage_runner_execute_all_stages_dev_only():
    runner = StageRunnerUseCase()
    results = runner.execute_all_stages("omega_research/programs/test_paper", dev_only=True)
    assert len(results) == len(StageRunnerUseCase.STAGES)
    # Stages 0-3 are eligibility projections
    for r in results[:4]:
        assert r.status == "NOT_ATTEMPTED"
        assert "Eligibility projection only" in r.output_message
    # Stages 4 and 5 are skipped in dev-only mode
    for r in results[4:]:
        assert r.status == "NOT_ATTEMPTED"
        assert "Skipped in dev-only mode" in r.output_message
