"""Bounded concurrency, resume, and strict identity tests (Step 2)."""

from __future__ import annotations

import asyncio
from pathlib import Path

import pytest

try:
    from omega_pipelines.paper_sweep_coordinator import TEST_PAPER_SHA256, PaperSweepCoordinator
    from omega_pipelines.research_iteration import (
        AgentIdentity,
        AgentRole,
        ConcurrencyLimits,
        InFlightTracker,
        IterationJob,
        IterationOutcome,
        IterationState,
        IterationTargetKind,
        OmegaResearchIterationPipeline,
        OutcomeKind,
        PaperCandidateSummary,
        RefusalCode,
        plan_program,
        run_jobs_bounded,
    )
    from omega_pipelines.research_iteration.types import config_hash, stable_job_id
except ImportError:
    pytestmark = pytest.mark.skip(reason="Legacy omega_pipelines not present")
from anomalon.omega_engine.research_papers.use_cases.paper_iteration.paper_obstruction_trace import (
    TEST_PAPER_SHA256 as PILOT_SHA,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
_PILOT = (
    REPO_ROOT / "omega_engine_py" / "omega_higher_category_theory" / "tests" / "fixtures" / "009_gtoc_ground_up_iteration"
    / "001_gtoc_time.md"
)


def _nested_three(tmp_path: Path) -> Path:
    root = tmp_path / "prog"
    nested = root / "nested"
    nested.mkdir(parents=True)
    for name, body in (
        ("001_alpha.md", "# Alpha\n"),
        ("002_beta.md", "# Beta\n"),
        ("003_gamma.md", "# Gamma\n"),
    ):
        (nested / name).write_text(body, encoding="utf-8")
    return root


@pytest.mark.asyncio
async def test_bounded_concurrency_overlap_and_cap() -> None:
    tracker = InFlightTracker()
    gate = asyncio.Event()
    started = 0
    started_lock = asyncio.Lock()

    async def runner(job: IterationJob) -> IterationOutcome:
        nonlocal started
        async with started_lock:
            started += 1
            if started >= 2:
                gate.set()
        await gate.wait()
        await asyncio.sleep(0)  # yield
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=IterationState.CANDIDATE,
            job_id=job.job_id,
            paper=PaperCandidateSummary(
                run_id=job.job_id[:12],
                source_sha256=job.paper.source_sha256 if job.paper else "0" * 64,
                candidate_sha256=job.paper.source_sha256 if job.paper else "0" * 64,
                workflow_state="CANDIDATE",
                workflow_terminal="ok",
                mathematical_terminal="OpenObstruction",
                bundle_dir="",
            ),
        )

    # Build three synthetic jobs
    jobs: list[IterationJob] = []
    for i in range(3):
        digest = f"{i:064x}"
        from omega_pipelines.research_iteration.types import PaperTarget

        target = PaperTarget(
            path=f"{i:03d}.md",
            source_sha256=digest,
            absolute_path=f"/tmp/{i:03d}.md",
        )
        jobs.append(
            IterationJob(
                job_id=stable_job_id({"i": i, "h": digest}),
                kind=IterationTargetKind.PAPER,
                state=IterationState.PLANNED,
                config_sha256=config_hash({"c": 1}),
                paper=target,
            )
        )

    outcomes = await run_jobs_bounded(
        jobs,
        runner,
        limits=ConcurrencyLimits(global_max=2),
        tracker=tracker,
    )
    assert len(outcomes) == 3
    assert tracker.overlap_observed is True
    assert tracker.peak <= 2
    assert tracker.peak >= 2
    # Deterministic order: plan order, not completion order.
    assert [o.job_id for o in outcomes] == [j.job_id for j in jobs]


def test_nested_three_paper_programme_bounded(tmp_path: Path) -> None:
    root = _nested_three(tmp_path)
    tracker = InFlightTracker()
    pipeline = OmegaResearchIterationPipeline(
        max_concurrency=2,
        tracker=tracker,
    )

    async def fake_runner(job: IterationJob) -> IterationOutcome:
        assert job.paper is not None
        # Record overlap without sleeping on wall clock: wait until 2 entered.
        if tracker is not None:
            # The outer run_jobs_bounded already tracks enter/exit around the runner.
            await asyncio.sleep(0.01)
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=IterationState.CANDIDATE,
            job_id=job.job_id,
            paper=PaperCandidateSummary(
                run_id="r",
                source_sha256=job.paper.source_sha256,
                candidate_sha256=job.paper.source_sha256,
                workflow_state="CANDIDATE",
                workflow_terminal="ok",
                mathematical_terminal="OpenObstruction",
                bundle_dir=str(tmp_path / "b" / job.job_id[:8]),
                paper_name=Path(job.paper.path).name,
            ),
        )

    pipeline._paper_runner = fake_runner
    outcome = pipeline.run_program(
        root,
        output_root=tmp_path / "out",
        use_full_protocol=True,
        prefer_pilot_profile=False,
        max_concurrency=2,
    )
    assert outcome.kind is OutcomeKind.PROGRAM
    assert outcome.program is not None
    assert outcome.program.total_jobs == 3
    assert outcome.program.completed_jobs == 3
    plan, _ = plan_program(root)
    assert [o.job_id for o in outcome.program.paper_outcomes] == [
        j.job_id for j in plan.jobs
    ]
    assert tracker.peak <= 2
    assert tracker.overlap_observed is True


def test_one_failed_paper_does_not_erase_siblings(tmp_path: Path) -> None:
    root = _nested_three(tmp_path)

    async def runner(job: IterationJob) -> IterationOutcome:
        assert job.paper is not None
        name = Path(job.paper.path).name
        if name == "002_beta.md":
            raise RuntimeError("injected boom")
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=IterationState.CANDIDATE,
            job_id=job.job_id,
            paper=PaperCandidateSummary(
                run_id="r",
                source_sha256=job.paper.source_sha256,
                candidate_sha256=job.paper.source_sha256,
                workflow_state="CANDIDATE",
                workflow_terminal="ok",
                mathematical_terminal="OpenObstruction",
                bundle_dir="",
                paper_name=name,
            ),
        )

    pipeline = OmegaResearchIterationPipeline(max_concurrency=3)
    pipeline._paper_runner = runner
    outcome = pipeline.run_program(root, max_concurrency=3, use_full_protocol=True)
    assert outcome.program is not None
    states = [o.state for o in outcome.program.paper_outcomes]
    assert IterationState.CANDIDATE in states
    assert IterationState.REFUSED in states
    # Two successes + one isolated failure
    assert sum(1 for s in states if s is IterationState.CANDIDATE) == 2
    assert sum(1 for s in states if s is IterationState.REFUSED) == 1


def test_resume_skips_verified_and_refuses_hash_collision(tmp_path: Path) -> None:
    root = _nested_three(tmp_path)
    calls = {"n": 0}

    async def runner(job: IterationJob) -> IterationOutcome:
        calls["n"] += 1
        assert job.paper is not None
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=IterationState.CANDIDATE,
            job_id=job.job_id,
            paper=PaperCandidateSummary(
                run_id="r",
                source_sha256=job.paper.source_sha256,
                candidate_sha256=job.paper.source_sha256,
                workflow_state="CANDIDATE",
                workflow_terminal="ok",
                mathematical_terminal="OpenObstruction",
                bundle_dir="",
            ),
        )

    pipeline = OmegaResearchIterationPipeline(max_concurrency=2)
    pipeline._paper_runner = runner
    first = pipeline.run_program(root, max_concurrency=2, use_full_protocol=True)
    assert first.program is not None
    assert calls["n"] == 3

    second = pipeline.run_program(root, max_concurrency=2, use_full_protocol=True)
    assert second.program is not None
    # Resume reuses verified artifacts — no additional runner calls.
    assert calls["n"] == 3
    assert [o.job_id for o in second.program.paper_outcomes] == [
        o.job_id for o in first.program.paper_outcomes
    ]

    # Hash collision: same job_id, different material
    job = first.program.paper_outcomes[0]
    collided = pipeline.resume.get(job.job_id, "f" * 64)
    assert collided is not None
    assert collided.refusal_code is RefusalCode.HASH_COLLISION


def test_same_provider_and_model_strict_self_review_refused(tmp_path: Path) -> None:
    paper = tmp_path / "001_x.md"
    paper.write_text("# X\n", encoding="utf-8")
    OmegaResearchIterationPipeline()
    same = AgentIdentity(
        provider_id="openai",
        model_id="gpt-x",
        agent_id="agent-a",
        role=AgentRole.PRODUCER,
    )
    # Force structural profile with colliding identities
    from omega_pipelines.research_iteration.profiles import StructuralPaperProfile

    profile = StructuralPaperProfile(
        producer=same,
        adversary=AgentIdentity(
            provider_id="openai",
            model_id="gpt-x",
            agent_id="agent-b",
            role=AgentRole.ADVERSARY,
        ),
    )
    from omega_pipelines.research_iteration.discovery import build_paper_target

    target = build_paper_target(paper)
    outcome = profile.run(target, output_root=str(tmp_path / "b"))
    assert outcome.state is IterationState.REFUSED
    assert outcome.refusal_code in {
        RefusalCode.SAME_PROVIDER_REVIEW,
        RefusalCode.SAME_MODEL_REVIEW,
    }

    # Distinct provider+model allowed
    ok_profile = StructuralPaperProfile(
        producer=AgentIdentity(
            provider_id="openai",
            model_id="gpt-x",
            agent_id="prod",
            role=AgentRole.PRODUCER,
        ),
        adversary=AgentIdentity(
            provider_id="anthropic",
            model_id="claude-y",
            agent_id="adv",
            role=AgentRole.ADVERSARY,
        ),
    )
    ok = ok_profile.run(target, output_root=str(tmp_path / "b2"))
    assert ok.state is IterationState.CANDIDATE
    assert ok.paper is not None
    assert paper.read_bytes()  # source still present
    assert (Path(ok.paper.bundle_dir) / "input" / "paper.md").read_bytes() == paper.read_bytes()


def test_pilot_full_protocol_still_compatible(tmp_path: Path) -> None:
    source_before = _PILOT.read_bytes()
    assert __import__("hashlib").sha256(source_before).hexdigest() == PILOT_SHA
    coordinator = PaperSweepCoordinator(
        output_root=tmp_path / "009_gtoc_ground_up_iteration" / "001_gtoc_time",
        expected_sha256=TEST_PAPER_SHA256,
    )
    report = coordinator.run(_PILOT, run_id="testpilot_step2_compat")
    assert report.source_sha256 == TEST_PAPER_SHA256
    assert report.authority_effect == "None"
    assert _PILOT.read_bytes() == source_before

    pipeline = OmegaResearchIterationPipeline()
    outcome = pipeline.run_paper(
        _PILOT,
        expected_sha256=TEST_PAPER_SHA256,
        output_root=tmp_path / "via_pipeline",
        use_full_protocol=True,
        prefer_pilot_profile=True,
        run_id="testpilot_via_pipeline",
    )
    assert outcome.paper is not None
    assert outcome.paper.source_sha256 == TEST_PAPER_SHA256
    from omega_contract_core.kinds import AuthorityEffect

    assert outcome.paper.authority_effect is AuthorityEffect.None_
    assert _PILOT.read_bytes() == source_before
