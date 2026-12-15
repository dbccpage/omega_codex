"""Bounded asyncio orchestration for independent paper jobs.

- Global max concurrency
- Optional per-provider limits
- Backpressure via semaphores
- No unbounded task creation
- No global mutable registry
- Deterministic result order independent of completion order
- Failure isolation: one job exception becomes a typed refused/blocked outcome
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from typing import Awaitable, Callable, Sequence

from .types import (
    IterationJob,
    IterationOutcome,
    OutcomeKind,
    RefusalCode,
    refused,
)


JobRunner = Callable[[IterationJob], Awaitable[IterationOutcome]]


@dataclass
class ConcurrencyLimits:
    global_max: int = 4
    per_provider: dict[str, int] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.global_max < 1:
            raise ValueError("global_max must be positive")
        for key, value in self.per_provider.items():
            if value < 1:
                raise ValueError(f"per_provider limit for {key} must be positive")


@dataclass
class InFlightTracker:
    """Deterministic concurrency witness for tests (no wall-clock assertions)."""

    current: int = 0
    peak: int = 0
    samples: list[int] = field(default_factory=list)
    overlap_observed: bool = False

    def enter(self) -> None:
        self.current += 1
        self.peak = max(self.peak, self.current)
        self.samples.append(self.current)
        if self.current >= 2:
            self.overlap_observed = True

    def exit(self) -> None:
        self.current -= 1
        self.samples.append(self.current)


async def run_jobs_bounded(
    jobs: Sequence[IterationJob],
    runner: JobRunner,
    *,
    limits: ConcurrencyLimits | None = None,
    provider_for_job: Callable[[IterationJob], str] | None = None,
    tracker: InFlightTracker | None = None,
    cancel_event: asyncio.Event | None = None,
) -> list[IterationOutcome]:
    """Run jobs with bounded concurrency; return outcomes in *plan order*."""
    limits = limits or ConcurrencyLimits()
    global_sem = asyncio.Semaphore(limits.global_max)
    provider_sems: dict[str, asyncio.Semaphore] = {
        key: asyncio.Semaphore(value) for key, value in limits.per_provider.items()
    }
    # Pre-create default provider sems lazily
    results: dict[int, IterationOutcome] = {}

    async def _one(index: int, job: IterationJob) -> None:
        if cancel_event is not None and cancel_event.is_set():
            results[index] = refused(
                kind=OutcomeKind.PAPER,
                job_id=job.job_id,
                code=RefusalCode.UNSUPPORTED,
                message="cancelled before start",
            )
            return
        provider = provider_for_job(job) if provider_for_job else "default"
        if provider not in provider_sems and provider in limits.per_provider:
            provider_sems[provider] = asyncio.Semaphore(limits.per_provider[provider])
        provider_sem = provider_sems.get(provider)

        await global_sem.acquire()
        if provider_sem is not None:
            await provider_sem.acquire()
        if tracker is not None:
            tracker.enter()
        try:
            if cancel_event is not None and cancel_event.is_set():
                outcome = refused(
                    kind=OutcomeKind.PAPER,
                    job_id=job.job_id,
                    code=RefusalCode.UNSUPPORTED,
                    message="cancelled",
                )
            else:
                try:
                    outcome = await runner(job)
                except Exception as error:  # noqa: BLE001 — isolate sibling failures
                    outcome = refused(
                        kind=OutcomeKind.PAPER,
                        job_id=job.job_id,
                        code=RefusalCode.UNSUPPORTED,
                        message=f"job failure isolated: {error}",
                    )
            # Preserve plan job_id
            if outcome.job_id != job.job_id:
                outcome = IterationOutcome(
                    kind=outcome.kind,
                    state=outcome.state,
                    job_id=job.job_id,
                    refusal_code=outcome.refusal_code,
                    refusal_message=outcome.refusal_message,
                    proposal=outcome.proposal,
                    paper=outcome.paper,
                    program=outcome.program,
                )
            results[index] = outcome
        finally:
            if tracker is not None:
                tracker.exit()
            if provider_sem is not None:
                provider_sem.release()
            global_sem.release()

    # Bounded fan-out: at most len(jobs) tasks, semaphore caps concurrency.
    tasks = [asyncio.create_task(_one(i, job)) for i, job in enumerate(jobs)]
    await asyncio.gather(*tasks)
    return [results[i] for i in range(len(jobs))]


def run_jobs_bounded_sync(
    jobs: Sequence[IterationJob],
    runner: JobRunner,
    **kwargs,
) -> list[IterationOutcome]:
    return asyncio.run(run_jobs_bounded(jobs, runner, **kwargs))


__all__ = [
    "ConcurrencyLimits",
    "InFlightTracker",
    "JobRunner",
    "run_jobs_bounded",
    "run_jobs_bounded_sync",
]
