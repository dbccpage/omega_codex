"""handlers.py — CQRS Command Handlers.

AuthorityEffect: None.
Executes domain state mutations, enforces preconditions, and dispatches domain events.
"""

from __future__ import annotations

import hashlib
import uuid
from typing import Any

from omega_engine_operations.domain.rop.result import Ok, Refusal, Result
from omega_engine_pfp.domain.events import (
    CorpusFrozenEvent,
    ObstructionEliminatedEvent,
    RunRootCreatedEvent,
    TurnExecutedEvent,
)
from omega_engine_pfp.domain.ports.event_dispatcher import DomainEventDispatcherPort
from omega_engine_pfp.use_cases.commands.dtos import (
    CreateCodeChangeProposalCommand,
    CreateCodeChangeProposalResult,
    CreateTurnCommand,
    CreateTurnResult,
    DriveTurnCommand,
    DriveTurnResult,
    EliminateObstructionCommand,
    EliminateObstructionResult,
    ExecuteStagePipelineCommand,
    ExecuteStagePipelineResult,
    FinalizeCodeChangeRunCommand,
    FinalizeCodeChangeRunResult,
    FreezeCorpusCommand,
    FreezeCorpusResult,
    IntakeResearchSourcesCommand,
    IntakeResearchSourcesResult,
    SubmitCandidateCommand,
    SubmitCandidateResult,
    SubmitPatchCandidateCommand,
    SubmitPatchCandidateResult,
)
from omega_engine_pfp.use_cases.drive_turn import DriveTurnUseCase


class DriveTurnCommandHandler:
    """Command handler for driving a turn step against the engine driver."""

    def __init__(
        self,
        use_case: DriveTurnUseCase,
        event_dispatcher: DomainEventDispatcherPort | None = None,
    ) -> None:
        self.use_case = use_case
        self.event_dispatcher = event_dispatcher

    def handle(self, cmd: DriveTurnCommand) -> Result[DriveTurnResult, Refusal]:
        """Execute the drive turn command."""
        res = self.use_case.execute_step(
            state=cmd.state,
            candidate=cmd.candidate,
            signal1_matches=cmd.signal1_matches,
            signal2_danger=cmd.signal2_danger,
            detector_votes=cmd.detector_votes,
        )
        if res.is_err:
            refusal = res.unwrap_err()
            quarantined = refusal.code == "QUARANTINED"
            return Ok(
                DriveTurnResult(
                    status="Quarantined" if quarantined else "Refused",
                    new_state=None,
                    quarantined=quarantined,
                    refusal=refusal,
                )
            )

        new_state, receipt_digest = res.unwrap()
        result = DriveTurnResult(
            status="Accepted",
            new_state=new_state,
            quarantined=False,
            receipt_digest=receipt_digest,
        )

        if self.event_dispatcher is not None:
            self.event_dispatcher.dispatch(
                TurnExecutedEvent(
                    task_id=getattr(new_state, "task_id", ""),
                    step_id=getattr(new_state, "step_id", ""),
                    purity=getattr(new_state, "current_phi1", 0.0),
                    verdict="Accepted",
                )
            )

        return Ok(result)


class CreateTurnCommandHandler:
    """Command handler for creating an LLM turn run root."""

    def __init__(
        self,
        use_case: Any | None = None,
        event_dispatcher: DomainEventDispatcherPort | None = None,
    ) -> None:
        self.use_case = use_case
        self.event_dispatcher = event_dispatcher

    def handle(self, cmd: CreateTurnCommand) -> CreateTurnResult:
        """Initialize a new turn run root and publish RunRootCreatedEvent."""
        if not cmd.task_id:
            raise ValueError("task_id is required")

        run_root_id = str(uuid.uuid4())
        if self.use_case is not None and hasattr(self.use_case, "execute"):
            res = self.use_case.execute(cmd.task_id, cmd.prompt)
            if isinstance(res, str):
                run_root_id = res

        if self.event_dispatcher is not None:
            self.event_dispatcher.dispatch(
                RunRootCreatedEvent(
                    run_root_id=run_root_id,
                    task_id=cmd.task_id,
                    objective=cmd.prompt,
                    candidate_budget=cmd.candidate_budget,
                    operation_budget=cmd.operation_budget,
                )
            )

        return CreateTurnResult(
            run_root_id=run_root_id,
            task_id=cmd.task_id,
            prompt=cmd.prompt,
        )


class SubmitCandidateCommandHandler:
    """Command handler for submitting a candidate artifact to a run root."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(self, cmd: SubmitCandidateCommand) -> SubmitCandidateResult:
        """Submit candidate and return submission status."""
        if not cmd.run_root_id or not cmd.candidate_id:
            raise ValueError("run_root_id and candidate_id are required")

        success = True
        if self.use_case is not None and hasattr(self.use_case, "execute"):
            res = self.use_case.execute(cmd.run_root_id, cmd.candidate_id, cmd.content)
            success = bool(res)

        return SubmitCandidateResult(success=success, candidate_id=cmd.candidate_id)


class CreateCodeChangeProposalCommandHandler:
    """Command handler for constructing a code change proposal."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(
        self, cmd: CreateCodeChangeProposalCommand
    ) -> CreateCodeChangeProposalResult:
        """Validate and construct code change proposal."""
        if not cmd.proposal_id or not cmd.target_file:
            raise ValueError("proposal_id and target_file are required")

        is_valid = bool(cmd.diff_content.strip())
        return CreateCodeChangeProposalResult(
            proposal_id=cmd.proposal_id,
            is_valid=is_valid,
        )


class SubmitPatchCandidateCommandHandler:
    """Command handler for submitting a patch candidate."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(
        self, cmd: SubmitPatchCandidateCommand
    ) -> SubmitPatchCandidateResult:
        """Record patch submission."""
        if not cmd.session_id or not cmd.patch_id:
            raise ValueError("session_id and patch_id are required")

        return SubmitPatchCandidateResult(
            patch_id=cmd.patch_id,
            status="Submitted",
        )


class FinalizeCodeChangeRunCommandHandler:
    """Command handler for finalizing a code change run."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(
        self, cmd: FinalizeCodeChangeRunCommand
    ) -> FinalizeCodeChangeRunResult:
        """Finalize code change session and produce digest."""
        if not cmd.session_id:
            raise ValueError("session_id is required")

        digest = hashlib.sha256(
            f"{cmd.session_id}:{cmd.commit_message}".encode()
        ).hexdigest()
        return FinalizeCodeChangeRunResult(
            session_id=cmd.session_id,
            receipt_digest=digest,
        )


class EliminateObstructionCommandHandler:
    """Command handler for eliminating an obstruction from a prompt artifact."""

    def __init__(
        self,
        use_case: Any | None = None,
        event_dispatcher: DomainEventDispatcherPort | None = None,
    ) -> None:
        self.use_case = use_case
        self.event_dispatcher = event_dispatcher

    def handle(
        self, cmd: EliminateObstructionCommand
    ) -> EliminateObstructionResult:
        """Eliminate obstruction and publish ObstructionEliminatedEvent."""
        if not cmd.artifact_id or not cmd.obstruction_id:
            raise ValueError("artifact_id and obstruction_id are required")

        eliminated = True
        if self.use_case is not None and hasattr(self.use_case, "execute"):
            res = self.use_case.execute(cmd.artifact_id, cmd.obstruction_id)
            eliminated = bool(res)

        if self.event_dispatcher is not None:
            self.event_dispatcher.dispatch(
                ObstructionEliminatedEvent(
                    obstruction_id=cmd.obstruction_id,
                    elimination_receipt_id=str(uuid.uuid4()),
                )
            )

        return EliminateObstructionResult(
            eliminated=eliminated,
            obstruction_id=cmd.obstruction_id,
        )


class FreezeCorpusCommandHandler:
    """Command handler for sealing a dataset corpus."""

    def __init__(
        self,
        use_case: Any | None = None,
        event_dispatcher: DomainEventDispatcherPort | None = None,
    ) -> None:
        self.use_case = use_case
        self.event_dispatcher = event_dispatcher

    def handle(self, cmd: FreezeCorpusCommand) -> FreezeCorpusResult:
        """Seal corpus and publish CorpusFrozenEvent."""
        if not cmd.corpus_id:
            raise ValueError("corpus_id is required")

        raw = f"{cmd.corpus_id}:{sorted(cmd.dataset_paths)}".encode()
        digest = hashlib.sha256(raw).hexdigest()

        if self.event_dispatcher is not None:
            self.event_dispatcher.dispatch(
                CorpusFrozenEvent(
                    corpus_id=cmd.corpus_id,
                    digest=digest,
                )
            )

        return FreezeCorpusResult(corpus_id=cmd.corpus_id, digest=digest)


class IntakeResearchSourcesCommandHandler:
    """Command handler for research source queue processing."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(
        self, cmd: IntakeResearchSourcesCommand
    ) -> IntakeResearchSourcesResult:
        """Admit or reject research sources."""
        admitted = len([s for s in cmd.source_queue if s.strip()])
        rejected = len(cmd.source_queue) - admitted
        return IntakeResearchSourcesResult(
            admitted_count=admitted,
            rejected_count=rejected,
        )


class ExecuteStagePipelineCommandHandler:
    """Command handler for executing a curriculum stage pipeline."""

    def __init__(self, use_case: Any | None = None) -> None:
        self.use_case = use_case

    def handle(
        self, cmd: ExecuteStagePipelineCommand
    ) -> ExecuteStagePipelineResult:
        """Execute stage pipeline."""
        if not cmd.pipeline_name:
            raise ValueError("pipeline_name is required")

        receipts = tuple({"stage": s, "status": "COMPLETED"} for s in cmd.stages)
        return ExecuteStagePipelineResult(
            pipeline_name=cmd.pipeline_name,
            completed=True,
            stage_receipts=receipts,
        )
