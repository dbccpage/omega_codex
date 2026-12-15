"""
--- yaml
title: construction
file_name: construction.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/construction.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Research Construction Orchestrator

Orchestrates the construction of research projects through 7 phases:
1. PROPOSAL_TRIAGE - Initial assessment of research proposal
2. LITERATURE_SCOPING - Survey of relevant literature
3. METHODOLOGY_DESIGN - Design research methodology
4. TEAM_ASSEMBLY - Assemble research team
5. RESOURCE_PLANNING - Plan resources and timeline
6. ETHICS_REVIEW - Ethics and compliance review
7. CHARTER_APPROVAL - Final approval to proceed

Based on the shared orchestration infrastructure.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Optional

from backend.logging_config import get_logger
from anomalon_kernel.application.services.research.phases import (
    CONSTRUCTION_PHASE_ORDER,
    ResearchConstructionPhase,
)
from anomalon_kernel.application.services.sdlc.shared import (
    MetricsCollector,
    PhaseConfig,
    PhaseExecutor,
    PhaseResult,
    PhaseStatus,
)
from anomalon_kernel.application.services.sdlc.shared.state_machine import LinearStateMachine

log = get_logger(__name__)


# Phase configurations for research construction
CONSTRUCTION_PHASE_CONFIGS: dict[ResearchConstructionPhase, PhaseConfig] = {
    ResearchConstructionPhase.PROPOSAL_TRIAGE: PhaseConfig(
        phase_id="proposal_triage",
        phase_name="Proposal Triage",
        agent_code="professor_bayesian",
        model_tier=2,
        output_file="01_proposal_assessment.json",
        description="Initial assessment of research proposal viability",
        inputs=["proposal.md"],
        timeout_seconds=300,
    ),
    ResearchConstructionPhase.LITERATURE_SCOPING: PhaseConfig(
        phase_id="literature_scoping",
        phase_name="Literature Scoping",
        agent_code="dr_dimensia",
        model_tier=2,
        output_file="02_literature_scope.json",
        description="Survey existing literature and identify gaps",
        inputs=["01_proposal_assessment.json"],
        timeout_seconds=600,
        dependencies=["proposal_triage"],
    ),
    ResearchConstructionPhase.METHODOLOGY_DESIGN: PhaseConfig(
        phase_id="methodology_design",
        phase_name="Methodology Design",
        agent_code="professor_hilbert",
        model_tier=2,
        output_file="03_methodology.json",
        description="Design research methodology and approach",
        inputs=["02_literature_scope.json"],
        timeout_seconds=600,
        dependencies=["literature_scoping"],
    ),
    ResearchConstructionPhase.TEAM_ASSEMBLY: PhaseConfig(
        phase_id="team_assembly",
        phase_name="Team Assembly",
        agent_code="dean_noether",
        model_tier=3,
        output_file="04_team_composition.json",
        description="Assemble research team from available faculty",
        inputs=["03_methodology.json"],
        timeout_seconds=300,
        dependencies=["methodology_design"],
    ),
    ResearchConstructionPhase.RESOURCE_PLANNING: PhaseConfig(
        phase_id="resource_planning",
        phase_name="Resource Planning",
        agent_code="dr_turing",
        model_tier=3,
        output_file="05_resource_plan.json",
        description="Plan computational and other resources",
        inputs=["04_team_composition.json"],
        timeout_seconds=300,
        dependencies=["team_assembly"],
    ),
    ResearchConstructionPhase.ETHICS_REVIEW: PhaseConfig(
        phase_id="ethics_review",
        phase_name="Ethics Review",
        agent_code="professor_rawls",
        model_tier=2,
        output_file="06_ethics_review.json",
        description="Ethics and compliance review",
        inputs=["03_methodology.json", "05_resource_plan.json"],
        timeout_seconds=600,
        dependencies=["resource_planning"],
    ),
    ResearchConstructionPhase.CHARTER_APPROVAL: PhaseConfig(
        phase_id="charter_approval",
        phase_name="Charter Approval",
        agent_code="provost_leibniz",
        model_tier=1,
        output_file="07_charter_approved.json",
        description="Final approval to proceed with research",
        inputs=[
            "01_proposal_assessment.json",
            "03_methodology.json",
            "04_team_composition.json",
            "06_ethics_review.json",
        ],
        timeout_seconds=300,
        dependencies=["ethics_review"],
    ),
}


@dataclass
class ResearchConstructionState:
    """State for a research construction workflow."""

    project_id: str
    title: str
    status: str = "pending"
    current_phase: Optional[ResearchConstructionPhase] = None
    phase_results: dict[str, PhaseResult] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "project_id": self.project_id,
            "title": self.title,
            "status": self.status,
            "current_phase": self.current_phase.value if self.current_phase else None,
            "phase_results": {phase: result.to_dict() for phase, result in self.phase_results.items()},
            "issues": self.issues,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "metadata": self.metadata,
        }


class ResearchConstructionOrchestrator(PhaseExecutor):
    """
    Orchestrates research project construction.

    Manages the 7-phase workflow for building a research project,
    from initial proposal through charter approval.

    Usage:
        orchestrator = ResearchConstructionOrchestrator(
            project_id="PROJ-2025-001",
            title="Bayesian Analysis of Scam Detection",
            output_dir=Path("./output/PROJ-2025-001"),
        )

        # Set callbacks for progress
        orchestrator.on_thinking(lambda msg: print(f"Thinking: {msg}"))

        # Initialize and run
        orchestrator.initialize()
        result = await orchestrator.run()
    """

    def __init__(
        self,
        project_id: str,
        title: str,
        output_dir: Path,
        proposal_path: Optional[Path] = None,
    ):
        super().__init__(
            workflow_id=project_id,
            workflow_type="research_construction",
            output_dir=output_dir,
        )

        self.project_id = project_id
        self.title = title
        self.proposal_path = proposal_path

        # State machine for phase progression
        self.state_machine = LinearStateMachine(
            phases=CONSTRUCTION_PHASE_ORDER,
            advance_event="complete",
        )

        # Metrics collection
        self.metrics = MetricsCollector(
            workflow_id=project_id,
            workflow_type="research_construction",
            phases_total=len(CONSTRUCTION_PHASE_ORDER),
        )

        # Construction-specific state
        self.construction_state = ResearchConstructionState(
            project_id=project_id,
            title=title,
        )

        # Agent invoker (to be injected)
        self._agent_invoker: Optional[Callable] = None

    def get_phase_configs(self) -> list[PhaseConfig]:
        """Get all phase configurations in order."""
        return [CONSTRUCTION_PHASE_CONFIGS[phase] for phase in CONSTRUCTION_PHASE_ORDER]

    def get_initial_phase(self) -> str:
        """Get the initial phase ID."""
        return ResearchConstructionPhase.PROPOSAL_TRIAGE.value

    def set_agent_invoker(self, invoker: Callable) -> "ResearchConstructionOrchestrator":
        """Set the agent invocation function."""
        self._agent_invoker = invoker
        return self

    def initialize(self) -> ResearchConstructionState:  # type: ignore[override]
        """Initialize the construction workflow."""
        super().initialize()

        self.construction_state.status = "in_progress"
        self.construction_state.started_at = datetime.utcnow()
        self.construction_state.current_phase = ResearchConstructionPhase.PROPOSAL_TRIAGE

        log.info(
            "Research construction initialized",
            project_id=self.project_id,
            title=self.title,
        )

        return self.construction_state

    async def run_phase(
        self,
        phase: ResearchConstructionPhase,
    ) -> PhaseResult:
        """
        Execute a single construction phase.

        Args:
            phase: The phase to execute

        Returns:
            PhaseResult with execution details
        """
        config = CONSTRUCTION_PHASE_CONFIGS[phase]

        # Start phase
        result = self.start_phase(config)
        self.construction_state.current_phase = phase
        self.metrics.start_phase(config.phase_id, config.agent_code, config.model_tier)

        self.add_thinking(f"Starting {config.phase_name} phase")

        try:
            # Collect inputs from previous phases
            inputs = self._collect_inputs(config.inputs)

            # Invoke agent
            if self._agent_invoker:
                agent_result = await self._agent_invoker(
                    agent_code=config.agent_code,
                    phase_id=config.phase_id,
                    inputs=inputs,
                    output_file=config.output_file,
                    timeout=config.timeout_seconds,
                )

                # Record metrics
                self.metrics.record_tokens(
                    config.phase_id,
                    input_tokens=agent_result.get("tokens_input", 0),
                    output_tokens=agent_result.get("tokens_output", 0),
                )

                # Check for issues
                issues = agent_result.get("issues", [])
                for issue in issues:
                    result.add_issue(issue)
                    self.metrics.record_issue(config.phase_id)

                # Mark complete
                result.mark_complete(
                    status=PhaseStatus.COMPLETED,
                    output_file=str(self.output_dir / config.output_file),
                    output_data=agent_result.get("output"),
                    metrics=agent_result.get("metrics", {}),
                    handoff_notes=agent_result.get("handoff_notes"),
                )
            else:
                # No invoker - just mark as complete for testing
                result.mark_complete(
                    status=PhaseStatus.COMPLETED,
                    output_file=str(self.output_dir / config.output_file),
                )

        except Exception as e:
            log.error(
                "Phase execution failed",
                phase_id=config.phase_id,
                error=str(e),
            )
            result.mark_failed(str(e))
            self.metrics.complete_phase(config.phase_id, status="failed")
            raise

        # Complete phase
        self.complete_phase(result)
        self.metrics.complete_phase(
            config.phase_id,
            status="completed",
            quality_score=result.metrics.get("quality_score"),
        )

        # Store in construction state
        self.construction_state.phase_results[config.phase_id] = result

        return result

    async def run(self) -> ResearchConstructionState:
        """
        Run the complete construction workflow.

        Executes all phases in sequence, handling failures gracefully.

        Returns:
            Final construction state
        """
        log.info("Starting research construction", project_id=self.project_id)

        try:
            for phase in CONSTRUCTION_PHASE_ORDER:
                result = await self.run_phase(phase)

                if result.status == PhaseStatus.FAILED:
                    self.construction_state.status = "failed"
                    self.construction_state.issues.append(f"Phase {phase.value} failed: {result.error_message}")
                    break

                # Advance state machine
                if not self.state_machine.is_complete():
                    self.state_machine.advance()

            # Check if all phases completed successfully
            if self.state_machine.is_complete():
                self.construction_state.status = "completed"
                self.construction_state.completed_at = datetime.utcnow()
                self.mark_complete()

                log.info(
                    "Research construction completed",
                    project_id=self.project_id,
                    duration_seconds=self.metrics.metrics.total_duration_seconds,
                )

        except Exception as e:
            log.error(
                "Research construction failed",
                project_id=self.project_id,
                error=str(e),
            )
            self.construction_state.status = "failed"
            self.construction_state.issues.append(str(e))
            self.mark_failed(str(e))

        return self.construction_state

    def _collect_inputs(self, input_files: list[str]) -> dict[str, Any]:
        """Collect input data from previous phase outputs."""
        inputs = {}
        for filename in input_files:
            data = self.read_input(filename)
            if data:
                inputs[filename] = data
        return inputs

    def get_construction_summary(self) -> dict[str, Any]:
        """Get a summary of construction progress."""
        progress = self.get_progress_summary()

        return {
            **progress,
            "project_id": self.project_id,
            "title": self.title,
            "construction_state": self.construction_state.to_dict(),
            "metrics": self.metrics.get_summary(),
        }
