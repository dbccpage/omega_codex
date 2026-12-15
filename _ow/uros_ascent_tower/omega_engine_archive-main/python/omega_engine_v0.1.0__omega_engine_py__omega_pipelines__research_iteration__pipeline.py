"""Canonical OmegaResearchIterationPipeline.

Evidence-producing research accelerator. Pipelines orchestrate engines.
Does not commit, merge, push, apply patches, or declare landings.
"""

from __future__ import annotations

import asyncio
from pathlib import Path
from typing import Any, Sequence

from omega_contract_core.kinds import AuthorityEffect
from omega_kernels.sweep.research_ledger import ResearchLedger
from omega_research_engine.evaluation import ResearchTerminal
from omega_symbol_game.research_packets import ResearchProposal, ResearchSeedPacket

from omega_pipelines.paper_sweep_coordinator import PaperSweepCoordinator
from omega_pipelines.research_pipeline import OmegaResearchPipeline

from .concurrency import ConcurrencyLimits, InFlightTracker, run_jobs_bounded
from .discovery import plan_paper, plan_program
from .maintenance import (
    LandingMaintenanceLedger,
    MaintenanceRunner,
    validate_landing_against_candidate,
)
from .profiles import (
    ConstitutiveSuccessionProfile,
    select_profile,
)
from .resume import ResumeStore
from .types import (
    AgentIdentity,
    AgentRole,
    IterationJob,
    IterationOutcome,
    IterationPlan,
    IterationState,
    IterationTargetKind,
    LandingReceipt,
    MaintenanceReceipt,
    MaintenanceStatus,
    OutcomeKind,
    PaperCandidateSummary,
    ProgramOutcomeDetail,
    ProposalEnvelope,
    ProposalOutcomeDetail,
    RefusalCode,
    ResearchProgramSpec,
    evaluation_sha256,
    refused,
    stable_job_id,
)


def _bundle_to_summary(
    bundle: Any,
    *,
    paper_name: str = "",
    compatibility_status: str = "",
) -> PaperCandidateSummary:
    return PaperCandidateSummary(
        run_id=bundle.run_id,
        source_sha256=bundle.source_sha256,
        candidate_sha256=bundle.candidate_sha256,
        workflow_state=bundle.workflow_state,
        workflow_terminal=bundle.workflow_terminal,
        mathematical_terminal=bundle.mathematical_terminal,
        bundle_dir=bundle.bundle_dir,
        authority_effect=AuthorityEffect.None_,
        unbound_log_count=bundle.unbound_log_count,
        selected_finding_id=bundle.selected_finding_id,
        provider_calls=bundle.provider_calls,
        artifact_count=bundle.artifact_count,
        paper_name=paper_name,
        compatibility_status=compatibility_status or bundle.workflow_state,
    )


def _state_from_workflow(workflow_state: str, workflow_terminal: str) -> IterationState:
    lowered = f"{workflow_state} {workflow_terminal}".casefold()
    if "refus" in lowered:
        return IterationState.REFUSED
    if "block" in lowered or "openobstruction" in lowered or "oracle" in lowered:
        return IterationState.BLOCKED
    if "human" in lowered or "review" in lowered:
        return IterationState.READY_FOR_HUMAN_REVIEW
    if "stabil" in lowered or "complete" in lowered or "candidate" in lowered:
        return IterationState.CANDIDATE
    if workflow_state:
        return IterationState.CANDIDATE
    return IterationState.BLOCKED


def _map_research_terminal(terminal: ResearchTerminal) -> IterationState:
    if terminal is ResearchTerminal.READY_FOR_HUMAN_REVIEW:
        return IterationState.READY_FOR_HUMAN_REVIEW
    if terminal in {
        ResearchTerminal.EXPLORATORY_CANDIDATE,
        ResearchTerminal.THEORY_REFUTATION_CANDIDATE,
    }:
        return IterationState.CANDIDATE
    if terminal is ResearchTerminal.REFUSED:
        return IterationState.REFUSED
    if terminal in {
        ResearchTerminal.REPAIR_REQUIRED,
        ResearchTerminal.ORACLE_NEEDED,
        ResearchTerminal.PROCESS_OBSTRUCTION,
    }:
        return IterationState.BLOCKED
    return IterationState.BLOCKED


def _aggregate_program(
    plan: IterationPlan,
    spec: ResearchProgramSpec,
    paper_outcomes: list[IterationOutcome],
) -> IterationOutcome:
    completed = 0
    blocked = 0
    refused_count = 0
    for outcome in paper_outcomes:
        if outcome.state is IterationState.REFUSED:
            refused_count += 1
        elif outcome.state in {
            IterationState.BLOCKED,
            IterationState.MAINTENANCE_FAILED,
        }:
            blocked += 1
        elif outcome.state in {
            IterationState.CANDIDATE,
            IterationState.READY_FOR_HUMAN_REVIEW,
            IterationState.COMPLETED,
            IterationState.LANDED,
        }:
            completed += 1
        else:
            blocked += 1

    if refused_count and completed == 0 and blocked == 0:
        overall = IterationState.REFUSED
    elif blocked or refused_count:
        overall = IterationState.BLOCKED
    else:
        overall = IterationState.CANDIDATE

    detail = ProgramOutcomeDetail(
        program_root=spec.root,
        total_jobs=len(paper_outcomes),
        completed_jobs=completed,
        blocked_jobs=blocked,
        refused_jobs=refused_count,
        corpus_sha256=spec.corpus_sha256,
        paper_outcomes=tuple(paper_outcomes),
    )
    return IterationOutcome(
        kind=OutcomeKind.PROGRAM,
        state=overall,
        job_id=plan.plan_sha256,
        program=detail,
    )


class OmegaResearchIterationPipeline:
    """Canonical intake for proposals, papers, and research programmes.

    ``omega_engine_research_paper_iterator`` is a compatibility alias surface.
    """

    def __init__(
        self,
        research: OmegaResearchPipeline | None = None,
        ledger: ResearchLedger | None = None,
        *,
        max_concurrency: int = 1,
        per_provider_limits: dict[str, int] | None = None,
        paper_coordinator_factory: Any = None,
        paper_runner: Any = None,
        tracker: InFlightTracker | None = None,
    ) -> None:
        self.research = research or OmegaResearchPipeline(ledger=ledger)
        self.ledger = self.research.ledger
        if max_concurrency < 1:
            raise ValueError("max_concurrency must be positive")
        self.max_concurrency = max_concurrency
        self.per_provider_limits = dict(per_provider_limits or {})
        self._paper_coordinator_factory = (
            paper_coordinator_factory or PaperSweepCoordinator
        )
        self._paper_runner = paper_runner
        self.tracker = tracker
        self.resume = ResumeStore()
        self.landing_ledger = LandingMaintenanceLedger()
        self._candidates: dict[str, PaperCandidateSummary] = {}
        self._proposal_candidates: dict[str, ProposalOutcomeDetail] = {}
        self._landed: dict[str, LandingReceipt] = {}
        self._maintenance_calls: int = 0
        # Prompt-bound jobs reference receipt hashes only (no raw text).
        self._prompt_receipt_refs: dict[str, str] = {}

    def plan_paper(
        self,
        paper_path: str | Path,
        *,
        expected_sha256: str | None = None,
    ) -> IterationPlan:
        return plan_paper(paper_path, expected_sha256=expected_sha256)

    def plan_program(
        self,
        source: str | Path,
        *,
        manifest: str | Path | Sequence[str] | None = None,
    ) -> tuple[IterationPlan, ResearchProgramSpec]:
        return plan_program(source, manifest=manifest)

    def run_proposal(self, envelope: ProposalEnvelope) -> IterationOutcome:
        """Evaluate a bound proposal envelope and append to the research ledger."""
        job_id = stable_job_id(
            {
                "kind": IterationTargetKind.PROPOSAL.value,
                "envelope_sha256": envelope.envelope_sha256,
            }
        )
        producer = AgentIdentity(
            provider_id="proposal-source",
            model_id=envelope.proposal.model_id,
            agent_id=envelope.seed.proposer_id,
            role=AgentRole.PRODUCER,
        )
        if envelope.evaluator.role is AgentRole.ADVERSARY:
            conflict = producer.conflicts_with_strict_reviewer(envelope.evaluator)
            if conflict is RefusalCode.SELF_REVIEW:
                return refused(
                    kind=OutcomeKind.PROPOSAL,
                    job_id=job_id,
                    code=conflict,
                    message="strict self-review refused: producer agent_id equals evaluator",
                )
            if conflict is RefusalCode.SAME_PROVIDER_REVIEW:
                return refused(
                    kind=OutcomeKind.PROPOSAL,
                    job_id=job_id,
                    code=conflict,
                    message="strict self-review refused: same provider_id",
                )
            if conflict is RefusalCode.SAME_MODEL_REVIEW:
                return refused(
                    kind=OutcomeKind.PROPOSAL,
                    job_id=job_id,
                    code=conflict,
                    message="strict self-review refused: same model_id",
                )

        try:
            evaluation, entry = self.research.ingest(
                envelope.seed,
                envelope.proposal,
                envelope.evaluator.agent_id,
                envelope.external_receipts,
            )
        except ValueError as error:
            message = str(error)
            code = RefusalCode.UNSUPPORTED
            if "seed" in message.casefold() or "bound" in message.casefold():
                code = RefusalCode.SEED_MISMATCH
            if "independent" in message.casefold() or "proposer" in message.casefold():
                code = RefusalCode.SELF_REVIEW
            return refused(
                kind=OutcomeKind.PROPOSAL,
                job_id=job_id,
                code=code,
                message=message,
            )

        detail = ProposalOutcomeDetail(
            proposal_id=envelope.proposal.proposal_id,
            packet_sha256=envelope.seed.packet_sha256,
            proposal_sha256=envelope.proposal.proposal_sha256,
            evaluation_sha256=evaluation_sha256(evaluation),
            terminal=evaluation.terminal,
            ledger_entry_sha256=entry.entry_sha256,
            evaluator=envelope.evaluator,
            authority_effect=AuthorityEffect.None_,
        )
        self._proposal_candidates[envelope.proposal.proposal_id] = detail
        return IterationOutcome(
            kind=OutcomeKind.PROPOSAL,
            state=_map_research_terminal(evaluation.terminal),
            job_id=job_id,
            proposal=detail,
        )

    def run_paper(
        self,
        paper_path: str | Path,
        *,
        expected_sha256: str | None = None,
        output_root: str | Path | None = None,
        max_repairs: int = 3,
        producer_id: str = "paper-sweep-producer",
        adversary_id: str = "paper-sweep-adversary-required",
        producer_model_id: str = "local-structural-producer",
        adversary_model_id: str | None = None,
        producer_provider_id: str = "local",
        adversary_provider_id: str = "required-external",
        run_id: str | None = None,
        use_full_protocol: bool = True,
        prefer_pilot_profile: bool = True,
    ) -> IterationOutcome:
        """Run a single paper. Never mutates the source file."""
        paper = Path(paper_path).resolve()
        if not paper.is_file():
            return refused(
                kind=OutcomeKind.PAPER,
                job_id="0" * 64,
                code=RefusalCode.INVALID_TARGET,
                message=f"paper path does not exist: {paper}",
            )
        source_before = paper.read_bytes()
        plan = self.plan_paper(paper, expected_sha256=expected_sha256)
        job = plan.jobs[0]
        assert job.paper is not None

        material = job.paper.source_sha256
        cached = self.resume.get(job.job_id, material)
        if cached is not None:
            return cached

        if not use_full_protocol:
            from omega_pipelines.paper_iterator import (
                SweepMode,
                omega_engine_research_paper_iterator,
            )

            report = omega_engine_research_paper_iterator(
                target_path=paper,
                max_steps_per_paper=max_repairs,
                sweep_mode=SweepMode.ALIGNMENT_GATES,
                evidence_output_dir=output_root,
            )
            res = report.paper_results[0]
            summary = PaperCandidateSummary(
                run_id=res.trace_record.trace_id,
                source_sha256=res.frozen_carrier_sha256,
                candidate_sha256=res.trace_record.output_hash,
                workflow_state=res.status,
                workflow_terminal=res.halting_residual or res.status,
                mathematical_terminal=res.status,
                bundle_dir=str(output_root or ""),
                paper_name=res.paper_name,
                compatibility_status=res.status,
            )
            if paper.read_bytes() != source_before:
                raise RuntimeError("source paper was mutated; this is forbidden")
            self._candidates[summary.source_sha256] = summary
            state = (
                IterationState.BLOCKED
                if res.status.startswith("BLOCKED") or res.halting_residual
                else IterationState.CANDIDATE
            )
            outcome = IterationOutcome(
                kind=OutcomeKind.PAPER,
                state=state,
                job_id=job.job_id,
                paper=summary,
            )
            self.resume.put(job.job_id, material, outcome)
            return outcome

        producer = AgentIdentity(
            provider_id=producer_provider_id,
            model_id=producer_model_id,
            agent_id=producer_id,
            role=AgentRole.PRODUCER,
        )
        adversary = AgentIdentity(
            provider_id=adversary_provider_id,
            model_id=adversary_model_id or "adversary-model-required",
            agent_id=adversary_id,
            role=AgentRole.ADVERSARY,
        )

        # Strict identity gate when adversary model is fully specified.
        if adversary_model_id is not None:
            conflict = producer.conflicts_with_strict_reviewer(adversary)
            if conflict is not None:
                return refused(
                    kind=OutcomeKind.PAPER,
                    job_id=job.job_id,
                    code=conflict,
                    message=f"strict self-review refused: {conflict.value}",
                )

        profile = select_profile(
            job.paper,
            prefer_pilot=prefer_pilot_profile,
            producer=producer,
            adversary=adversary,
        )
        if isinstance(profile, ConstitutiveSuccessionProfile):
            profile.max_repairs = max_repairs
            # Preserve pilot default expected hash unless caller cleared pin.
            if expected_sha256 is not None:
                profile.expected_sha256 = expected_sha256
            elif not prefer_pilot_profile:
                profile.expected_sha256 = None

        out = str(output_root) if output_root else None
        if out and job.paper is not None:
            # Nest per-paper for multi-job runs
            out = str(Path(out) / Path(job.paper.path).stem)

        outcome = profile.run(job.paper, output_root=out, run_id=run_id)
        outcome = IterationOutcome(
            kind=outcome.kind,
            state=outcome.state,
            job_id=job.job_id,
            refusal_code=outcome.refusal_code,
            refusal_message=outcome.refusal_message,
            paper=outcome.paper,
        )
        if outcome.paper is not None:
            self._candidates[outcome.paper.source_sha256] = outcome.paper
        if outcome.refusal_code is None:
            self.resume.put(job.job_id, material, outcome)
        return outcome

    async def _default_job_runner(
        self,
        job: IterationJob,
        *,
        output_root: str | Path | None,
        max_repairs: int,
        use_full_protocol: bool,
        prefer_pilot_profile: bool,
        producer: AgentIdentity | None,
        adversary: AgentIdentity | None,
    ) -> IterationOutcome:
        assert job.paper is not None
        material = job.paper.source_sha256
        cached = self.resume.get(job.job_id, material)
        if cached is not None:
            return cached

        if self._paper_runner is not None:
            outcome = await self._paper_runner(job)
        else:
            # Offload sync paper work so asyncio concurrency is real.
            loop = asyncio.get_running_loop()
            kwargs = {
                "expected_sha256": None,
                "output_root": output_root,
                "max_repairs": max_repairs,
                "use_full_protocol": use_full_protocol,
                "prefer_pilot_profile": prefer_pilot_profile,
            }
            if producer is not None:
                kwargs.update(
                    {
                        "producer_id": producer.agent_id,
                        "producer_model_id": producer.model_id,
                        "producer_provider_id": producer.provider_id,
                    }
                )
            if adversary is not None:
                kwargs.update(
                    {
                        "adversary_id": adversary.agent_id,
                        "adversary_model_id": (
                            None
                            if adversary.model_id == "adversary-model-required"
                            else adversary.model_id
                        ),
                        "adversary_provider_id": adversary.provider_id,
                    }
                )
            outcome = await loop.run_in_executor(
                None,
                lambda: self.run_paper(job.paper.absolute_path, **kwargs),
            )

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
        if outcome.refusal_code is None and outcome.paper is not None:
            self.resume.put(job.job_id, material, outcome)
        return outcome

    def run_program(
        self,
        source: str | Path,
        *,
        manifest: str | Path | Sequence[str] | None = None,
        output_root: str | Path | None = None,
        max_repairs: int = 3,
        use_full_protocol: bool = False,
        max_concurrency: int | None = None,
        prefer_pilot_profile: bool = True,
        producer: AgentIdentity | None = None,
        adversary: AgentIdentity | None = None,
    ) -> IterationOutcome:
        """Expand a programme into paper jobs with optional bounded concurrency."""
        try:
            plan, spec = self.plan_program(source, manifest=manifest)
        except (ValueError, FileNotFoundError) as error:
            return refused(
                kind=OutcomeKind.PROGRAM,
                job_id=stable_job_id({"kind": "program", "error": str(error)}),
                code=RefusalCode.MISSING_PAPERS
                if "No markdown" in str(error) or "admits no" in str(error)
                else RefusalCode.INVALID_TARGET,
                message=str(error),
            )

        concurrency = (
            max_concurrency if max_concurrency is not None else self.max_concurrency
        )

        if concurrency <= 1:
            paper_outcomes: list[IterationOutcome] = []
            for job in plan.jobs:
                assert job.paper is not None
                material = job.paper.source_sha256
                cached = self.resume.get(job.job_id, material)
                if cached is not None:
                    paper_outcomes.append(cached)
                    continue
                outcome = self.run_paper(
                    job.paper.absolute_path,
                    expected_sha256=None,
                    output_root=output_root,
                    max_repairs=max_repairs,
                    use_full_protocol=use_full_protocol,
                    prefer_pilot_profile=prefer_pilot_profile,
                    producer_id=(
                        producer.agent_id if producer else "paper-sweep-producer"
                    ),
                    adversary_id=(
                        adversary.agent_id
                        if adversary
                        else "paper-sweep-adversary-required"
                    ),
                    producer_model_id=(
                        producer.model_id if producer else "local-structural-producer"
                    ),
                    adversary_model_id=(
                        None
                        if adversary is None
                        or adversary.model_id == "adversary-model-required"
                        else adversary.model_id
                    ),
                    producer_provider_id=(
                        producer.provider_id if producer else "local"
                    ),
                    adversary_provider_id=(
                        adversary.provider_id if adversary else "required-external"
                    ),
                )
                outcome = IterationOutcome(
                    kind=outcome.kind,
                    state=outcome.state,
                    job_id=job.job_id,
                    refusal_code=outcome.refusal_code,
                    refusal_message=outcome.refusal_message,
                    paper=outcome.paper,
                )
                paper_outcomes.append(outcome)
            return _aggregate_program(plan, spec, paper_outcomes)

        async def _runner(job: IterationJob) -> IterationOutcome:
            return await self._default_job_runner(
                job,
                output_root=output_root,
                max_repairs=max_repairs,
                use_full_protocol=use_full_protocol,
                prefer_pilot_profile=prefer_pilot_profile,
                producer=producer,
                adversary=adversary,
            )

        paper_outcomes = asyncio.run(
            run_jobs_bounded(
                plan.jobs,
                _runner,
                limits=ConcurrencyLimits(
                    global_max=concurrency,
                    per_provider=self.per_provider_limits,
                ),
                tracker=self.tracker,
            )
        )
        return _aggregate_program(plan, spec, paper_outcomes)

    def accept_landing(self, landing: LandingReceipt) -> IterationOutcome:
        """Enter LANDED only after validating an external landing receipt."""
        paper = self._candidates.get(landing.source_sha256)
        proposal = self._proposal_candidates.get(landing.solution_or_proposal_id)
        code = validate_landing_against_candidate(
            landing, paper=paper, proposal=proposal
        )
        if code is not None:
            return refused(
                kind=OutcomeKind.PAPER if paper is not None else OutcomeKind.PROPOSAL,
                job_id=landing.receipt_sha256,
                code=code,
                message="landing receipt does not bind a pipeline-produced candidate",
            )
        # Candidates and ready-for-review only; never land from refused/blocked alone.
        self.landing_ledger.append_landing(landing)
        self._landed[landing.receipt_sha256] = landing
        detail_paper = paper
        return IterationOutcome(
            kind=OutcomeKind.PAPER if paper is not None else OutcomeKind.PROPOSAL,
            state=IterationState.LANDED,
            job_id=landing.receipt_sha256,
            paper=detail_paper,
            proposal=proposal,
        )

    def run_maintenance(
        self,
        landing: LandingReceipt,
        runner: MaintenanceRunner,
    ) -> tuple[IterationOutcome, MaintenanceReceipt | None]:
        """Invoke maintenance exactly once per unique validated landing.

        Never called for CANDIDATE / BLOCKED / REFUSED / READY_FOR_HUMAN_REVIEW
        without a prior accept_landing. Fail-closed on check/infrastructure failure.
        """
        paper = self._candidates.get(landing.source_sha256)
        proposal = self._proposal_candidates.get(landing.solution_or_proposal_id)
        outcome_kind = (
            OutcomeKind.PROPOSAL
            if proposal is not None and paper is None
            else OutcomeKind.PAPER
        )

        if landing.receipt_sha256 not in self._landed:
            return (
                refused(
                    kind=outcome_kind,
                    job_id=landing.receipt_sha256,
                    code=RefusalCode.MAINTENANCE_NOT_LANDED,
                    message=(
                        "maintenance refused: landing not validated "
                        "(candidates do not trigger maintenance)"
                    ),
                ),
                None,
            )

        prior = self.landing_ledger.maintenance_for(landing.receipt_sha256)
        if prior is not None:
            state = (
                IterationState.COMPLETED
                if prior.status is MaintenanceStatus.PASS
                else IterationState.MAINTENANCE_FAILED
            )
            return (
                IterationOutcome(
                    kind=outcome_kind,
                    state=state,
                    job_id=landing.receipt_sha256,
                    paper=paper,
                    proposal=proposal,
                ),
                prior,
            )

        # Producer/evaluator vs maintenance identity separation
        if paper is not None and runner.identity.agent_id in {
            "paper-sweep-producer",
            "structural-producer",
        }:
            return (
                refused(
                    kind=outcome_kind,
                    job_id=landing.receipt_sha256,
                    code=RefusalCode.SELF_REVIEW,
                    message="maintenance runner identity collides with producer",
                ),
                None,
            )

        self._maintenance_calls += 1
        receipt = runner.run(landing)
        self.landing_ledger.append_maintenance(receipt)
        if receipt.status is MaintenanceStatus.PASS:
            state = IterationState.COMPLETED
        else:
            state = IterationState.MAINTENANCE_FAILED
        return (
            IterationOutcome(
                kind=outcome_kind,
                state=state,
                job_id=landing.receipt_sha256,
                paper=paper,
                proposal=proposal,
            ),
            receipt,
        )

    def bind_prompt_receipt(
        self,
        *,
        job_id: str,
        prompt_receipt_sha256: str,
    ) -> None:
        """Attach a hash-only prompt improvement receipt to an iteration job id.

        Raw prompt text never enters IterationJob / EPK / research ledger.
        """
        from omega_pipelines.research_iteration.types import require_sha256

        require_sha256(prompt_receipt_sha256, "prompt_receipt_sha256")
        self._prompt_receipt_refs[job_id] = prompt_receipt_sha256

    def prompt_receipt_for(self, job_id: str) -> str | None:
        return self._prompt_receipt_refs.get(job_id)

    def load_durable_resume(self, root: str | Path) -> None:
        """Hydrate in-memory resume from a DurableResumeStore root (runtime)."""
        from omega_runtimes.durable_resume_store import DurableResumeStore

        store = DurableResumeStore(root)
        # Store is authoritative for subsequent get/put via adapters in callers.
        self._durable_resume = store  # type: ignore[attr-defined]

    def persist_job_outcome(
        self,
        job_id: str,
        material_sha256: str,
        outcome: IterationOutcome,
    ) -> None:
        store = getattr(self, "_durable_resume", None)
        if store is None:
            return
        store.put(job_id, material_sha256, outcome.summary_dict())


def make_proposal_envelope(
    seed: ResearchSeedPacket,
    proposal: ResearchProposal,
    evaluator: AgentIdentity,
    external_receipts: Sequence[Any] = (),
) -> ProposalEnvelope:
    """Construct a ProposalEnvelope, mapping seed mismatch to typed ValueError."""
    if proposal.seed_sha256 != seed.packet_sha256:
        raise ValueError(
            f"{RefusalCode.SEED_MISMATCH.value}: proposal.seed_sha256 does not match seed.packet_sha256"
        )
    return ProposalEnvelope(
        seed=seed,
        proposal=proposal,
        evaluator=evaluator,
        external_receipts=tuple(external_receipts),
    )


__all__ = [
    "OmegaResearchIterationPipeline",
    "make_proposal_envelope",
]
