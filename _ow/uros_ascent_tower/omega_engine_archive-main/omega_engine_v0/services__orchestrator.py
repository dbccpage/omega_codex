"""
--- yaml
id: Λ421
title: woland_orchestrator
file_name: orchestrator.py
file_location: ~/anomalon/anomalon_kernel/application/services/
status: Kinetic
invariance_level: Tier 5
logic_system: Orchestration
substrate: Python
---
"""

import uuid
import structlog

from anomalon_kernel.application.bus import DomainEventBus
from anomalon_kernel.domain.agents.woland import Woland
from anomalon_kernel.domain.job import JobPosting
from anomalon_kernel.domain.events import JobPostingReceived, WolandVerdict
from anomalon_kernel.domain.primitives.result import Success


class WolandOrchestrator:
    """
    Wires the Professor to the Nervous System.
    """
    def __init__(self, bus: DomainEventBus, woland: Woland):
        self.bus = bus
        self.woland = woland

        # Subscribe to Reality
        self.bus.subscribe(JobPostingReceived, self.handle_job_posting)

    async def handle_job_posting(self, event: JobPostingReceived):
        """
        Reacts to new job postings entering the system.
        """
        # 1. Convert Event to Entity (Simple mapping for now)
        posting = JobPosting(
            id=event.metadata.get("id"),
            source_url=event.source_url,
            raw_text=event.raw_content,
            cleaned_text=event.raw_content, # Assume cleaning happens here or in posting init
            posted_at=event.occurred_at
        )

        # 2. Summon the Professor
        result = await self.woland.judge_job_posting(posting)

        # 3. Publish Verdict
        if isinstance(result, Success):
            verdict = WolandVerdict(
                subject_id=str(posting.id),
                verdict="APPROVED",
                reason="Epistemic Integrity Verified",
                metrics=result.value.metrics.__dict__
            )
        else:
            verdict = WolandVerdict(
                subject_id=str(posting.id),
                verdict="REJECTED",
                reason=result.error,
                metrics={}
            )

        await self.bus.publish(verdict)


_log = structlog.get_logger()


def solve_problem(problem_spec: dict):
    """
    Application entrypoint for an end-to-end problem run.
    Delegates to omega_entrypoint so the same logic runs without duplicating code.
    """
    from anomalon_kernel.application.omega_entrypoint import solve_problem as _solve

    return _solve(problem_spec)


def consume_result(result, trace_id: str, step: int):
    """Consume result and log app.consume. Used by omega_entrypoint."""
    from anomalon_kernel.application.omega_entrypoint import consume_result as _consume

    return _consume(result, trace_id, step)
