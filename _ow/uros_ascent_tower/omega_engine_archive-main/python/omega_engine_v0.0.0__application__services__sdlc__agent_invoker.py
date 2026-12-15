"""
--- yaml
title: agent_invoker
file_name: agent_invoker.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/agent_invoker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Agent Invoker - Handles agent invocation and handoff protocol

Manages the invocation of agents during sprint construction,
including:
- Loading agent prompts from the Anomalon hierarchy
- Preparing input documents for each phase
- Capturing thinking logs and metrics
- Managing handoffs between agents
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Optional

from backend.logging_config import get_logger
from anomalon_kernel.application.services.sdlc.agent_executor import AgentExecutor
from anomalon_kernel.application.services.sdlc.construction import (
    ConstructionPhase,
    PhaseConfig,
    PhaseResult,
    PhaseStatus,
    SprintConstructionOrchestrator,
)


class AgentExecutionError(Exception):
    """Raised when agent execution fails. No simulation fallback allowed."""


log = get_logger(__name__)


# Base path for Anomalon agent definitions
ANOMALON_BASE = Path(".anomalon/agents/anomalon")

# Agent code to path mapping for SADC agents
# Uses full path: logos_council/software_architecture_development_council
SADC_AGENT_PATHS = {
    "product_owner_sadc": "curious_council/logos_council/software_architecture_development_council/product_owner",
    "sprint_architect_sadc": "curious_council/logos_council/software_architecture_development_council/sprint_architect",
    "team_leader_fullstack": "curious_council/logos_council/software_architecture_development_council/dev/fullstack/team_leader",
    "tester_sadc": "curious_council/logos_council/software_architecture_development_council/qa/tester",
    "reviewer_sadc": "curious_council/logos_council/software_architecture_development_council/qa/reviewer",
    "scrum_master_sadc": "curious_council/logos_council/software_architecture_development_council/scrum_master",
    "blackrod": "curious_council/blackrod",
}


@dataclass
class HandoffPackage:
    """Data package passed between agents during handoff."""

    from_agent: str
    to_agent: str
    phase_completed: ConstructionPhase
    next_phase: ConstructionPhase
    output_document: dict[str, Any]
    notes: str
    issues: list[str] = field(default_factory=list)
    recommendations: list[str] = field(default_factory=list)
    timestamp: datetime = field(default_factory=datetime.utcnow)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dict."""
        return {
            "from_agent": self.from_agent,
            "to_agent": self.to_agent,
            "phase_completed": self.phase_completed.value,
            "next_phase": self.next_phase.value,
            "output_document": self.output_document,
            "notes": self.notes,
            "issues": self.issues,
            "recommendations": self.recommendations,
            "timestamp": self.timestamp.isoformat(),
        }


@dataclass
class AgentMetrics:
    """Metrics collected from an agent's work."""

    agent_code: str
    phase: str
    started_at: datetime
    completed_at: Optional[datetime] = None
    duration_seconds: float = 0.0

    # Performance metrics
    items_processed: int = 0
    tokens_used: int = 0

    # Quality metrics
    completeness_score: float = 0.0
    clarity_score: float = 0.0
    consistency_score: float = 0.0

    # Epistemic metrics
    predictions_made: int = 0
    confidence_avg: float = 0.0
    uncertainty_acknowledged: bool = False
    sources_cited: int = 0

    # Frankfurt alignment
    sincerity_score: float = 0.0
    truth_tracking_score: float = 0.0
    bullshit_indicators: list[str] = field(default_factory=list)
    self_assessment_notes: str = ""

    # S2C-006: Skills tracking
    skills_loaded: list[str] = field(default_factory=list)
    skills_invoked: list[str] = field(default_factory=list)
    skills_source: str = ""  # "database", "phase_defaults", or "none"

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dict for storage."""
        return {
            "agent_code": self.agent_code,
            "phase": self.phase,
            "started_at": self.started_at.isoformat(),
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "duration_seconds": self.duration_seconds,
            "performance": {
                "items_processed": self.items_processed,
                "tokens_used": self.tokens_used,
                "items_per_minute": (
                    self.items_processed / (self.duration_seconds / 60) if self.duration_seconds > 0 else 0
                ),
            },
            "quality": {
                "completeness_score": self.completeness_score,
                "clarity_score": self.clarity_score,
                "consistency_score": self.consistency_score,
            },
            "epistemic": {
                "predictions_made": self.predictions_made,
                "confidence_avg": self.confidence_avg,
                "uncertainty_acknowledged": self.uncertainty_acknowledged,
                "sources_cited": self.sources_cited,
            },
            "frankfurt_alignment": {
                "sincerity_score": self.sincerity_score,
                "truth_tracking_score": self.truth_tracking_score,
                "bullshit_indicators": self.bullshit_indicators,
                "self_assessment_notes": self.self_assessment_notes,
            },
            "skills": {
                "loaded": self.skills_loaded,
                "invoked": self.skills_invoked,
                "source": self.skills_source,
            },
        }


class AgentInvoker:
    """
    Handles invocation of agents during sprint construction.

    Each agent is loaded from the Anomalon hierarchy and invoked
    with the appropriate input documents. The invoker captures
    thinking logs, metrics, and prepares handoff packages.
    """

    def __init__(
        self,
        orchestrator: SprintConstructionOrchestrator,
        anomalon_base: Optional[Path] = None,
        executor: Optional[AgentExecutor] = None,
    ):
        self.orchestrator = orchestrator
        self.anomalon_base = anomalon_base or ANOMALON_BASE
        if executor is None:
            raise AgentExecutionError(
                "AgentExecutor is REQUIRED. Simulation mode has been removed. Pass a real AgentExecutor instance."
            )
        self.executor = executor
        self._current_metrics: Optional[AgentMetrics] = None

    def get_agent_prompt_path(self, agent_code: str) -> Optional[Path]:
        """Get the path to an agent's prompt file."""
        rel_path = SADC_AGENT_PATHS.get(agent_code)
        if not rel_path:
            log.warning(f"No path mapping for agent: {agent_code}")
            return None

        # Look for the agent markdown file
        agent_dir = self.anomalon_base / rel_path
        possible_files = [
            agent_dir / f"{agent_code}.md",
            agent_dir / f"logos_{agent_code}.md",
            agent_dir / "agent.md",
        ]

        for path in possible_files:
            if path.exists():
                return path

        log.warning(f"Agent prompt file not found for: {agent_code}")
        return None

    def load_agent_prompt(self, agent_code: str) -> Optional[str]:
        """Load an agent's system prompt from file."""
        path = self.get_agent_prompt_path(agent_code)
        if not path:
            return None

        try:
            return path.read_text(encoding="utf-8")
        except Exception as e:
            log.error(f"Failed to load agent prompt: {e}")
            return None

    def prepare_phase_input(
        self,
        phase: ConstructionPhase,
        config: PhaseConfig,
        previous_output: Optional[dict[str, Any]] = None,
    ) -> dict[str, Any]:
        """Prepare input document for a phase."""
        input_doc: dict[str, Any] = {
            "phase": phase.value,
            "sprint_code": self.orchestrator.sprint_code,
            "timestamp": datetime.utcnow().isoformat(),
            "config": {
                "agent_code": config.agent_code,
                "model_tier": config.model_tier,
                "description": config.description,
            },
        }

        # Include previous phase output if available
        if previous_output:
            input_doc["previous_phase_output"] = previous_output

        # Load backlog items for triage phase
        if phase == ConstructionPhase.TRIAGE:
            input_doc["backlog_items"] = self._load_backlog_items()

        # Include agent roster for task breakdown phase
        # This tells the team leader what agents are available for assignment
        if phase == ConstructionPhase.TASK_BREAKDOWN:
            input_doc["agent_roster"] = self._load_agent_roster()

        # Include sprint document for estimation phase
        if phase == ConstructionPhase.ESTIMATION:
            input_doc["historical_predictions"] = self._load_historical_predictions()

        return input_doc

    def _load_agent_roster(self) -> dict[str, Any]:
        """Load the full agent roster for task assignment."""
        try:
            from anomalon_kernel.application.services.sdlc.agent_roster import AgentRosterLoader

            loader = AgentRosterLoader(self.anomalon_base)
            return loader.get_roster_for_task_assignment()
        except Exception as e:
            log.error(f"Failed to load agent roster: {e}")
            return {"error": str(e), "available_resources": {}}

    def _load_backlog_items(self) -> list[dict[str, Any]]:
        """Load backlog items from the backlog directory."""
        items: list[dict[str, Any]] = []
        backlog_dir = self.orchestrator.backlog_dir

        if not backlog_dir.exists():
            log.warning(f"Backlog directory not found: {backlog_dir}")
            return items

        # Load markdown files from backlog
        for md_file in backlog_dir.glob("*.md"):
            try:
                content = md_file.read_text(encoding="utf-8")
                items.append(
                    {
                        "file": md_file.name,
                        "content": content,
                    }
                )
            except Exception as e:
                log.error(f"Failed to load backlog item {md_file}: {e}")

        # Load prioritized backlog JSON if exists
        priority_file = backlog_dir / "prioritized_backlog.json"
        if priority_file.exists():
            try:
                with open(priority_file) as f:
                    items.append({"prioritized_backlog": json.load(f)})
            except Exception as e:
                log.error(f"Failed to load prioritized backlog: {e}")

        return items

    def _load_historical_predictions(self) -> dict[str, Any]:
        """Load historical prediction data for Bayesian calibration."""
        # Look for historical predictions file
        predictions_file = self.orchestrator.output_dir.parent / "historical_predictions.json"

        if predictions_file.exists():
            try:
                with open(predictions_file) as f:
                    return json.load(f)
            except Exception as e:
                log.error(f"Failed to load historical predictions: {e}")

        return {"predictions": [], "calibration_factor": 1.0}

    def start_agent_work(
        self,
        phase: ConstructionPhase,
        config: PhaseConfig,
    ) -> AgentMetrics:
        """Start tracking agent work for a phase."""
        self._current_metrics = AgentMetrics(
            agent_code=config.agent_code,
            phase=phase.value,
            started_at=datetime.utcnow(),
        )

        # Start the phase in the orchestrator
        self.orchestrator.start_phase(phase)

        log.info(
            "Agent work started",
            agent_code=config.agent_code,
            phase=phase.value,
        )

        return self._current_metrics

    def record_thinking(self, message: str) -> None:
        """Record a thinking log entry from the agent."""
        self.orchestrator.add_thinking(message)

    def complete_agent_work(
        self,
        phase: ConstructionPhase,
        output_document: dict[str, Any],
        status: PhaseStatus = PhaseStatus.COMPLETED,
        issues: Optional[list[str]] = None,
        handoff_notes: Optional[str] = None,
    ) -> tuple[PhaseResult, AgentMetrics]:
        """Complete agent work for a phase."""
        if not self._current_metrics:
            raise ValueError("No agent work in progress")

        # Update metrics
        self._current_metrics.completed_at = datetime.utcnow()
        self._current_metrics.duration_seconds = (
            self._current_metrics.completed_at - self._current_metrics.started_at
        ).total_seconds()

        # Save output document
        output_file = self.orchestrator.output_dir / self.orchestrator.get_phase_config(phase).output_file
        output_file.parent.mkdir(parents=True, exist_ok=True)

        with open(output_file, "w") as f:
            json.dump(output_document, f, indent=2)

        # Complete the phase in orchestrator
        result = self.orchestrator.complete_phase(
            phase=phase,
            status=status,
            output_file=str(output_file),
            metrics=self._current_metrics.to_dict(),
            issues=issues,
            handoff_notes=handoff_notes,
        )

        log.info(
            "Agent work completed",
            agent_code=self._current_metrics.agent_code,
            phase=phase.value,
            duration_seconds=self._current_metrics.duration_seconds,
        )

        metrics = self._current_metrics
        self._current_metrics = None

        return result, metrics

    def create_handoff(
        self,
        from_config: PhaseConfig,
        to_config: PhaseConfig,
        output_document: dict[str, Any],
        notes: str,
        issues: Optional[list[str]] = None,
        recommendations: Optional[list[str]] = None,
    ) -> HandoffPackage:
        """Create a handoff package between agents."""
        next_phase = self.orchestrator.get_next_phase(from_config.phase)
        if not next_phase:
            next_phase = ConstructionPhase.COMPLETE

        handoff = HandoffPackage(
            from_agent=from_config.agent_code,
            to_agent=to_config.agent_code,
            phase_completed=from_config.phase,
            next_phase=next_phase,
            output_document=output_document,
            notes=notes,
            issues=issues or [],
            recommendations=recommendations or [],
        )

        # Save handoff to file
        handoff_file = self.orchestrator.output_dir / f"handoff_{from_config.phase.value}_to_{next_phase.value}.json"

        with open(handoff_file, "w") as f:
            json.dump(handoff.to_dict(), f, indent=2)

        log.info(
            "Handoff created",
            from_agent=from_config.agent_code,
            to_agent=to_config.agent_code,
            phase_completed=from_config.phase.value,
        )

        return handoff

    def get_agent_roster(self) -> dict[str, dict[str, Any]]:
        """Get the roster of available agents for sprint construction."""
        roster: dict[str, dict[str, Any]] = {}

        for config in [self.orchestrator.get_phase_config(p) for p in self.orchestrator.get_phase_order()]:
            if config.agent_code not in roster:
                roster[config.agent_code] = {
                    "agent_code": config.agent_code,
                    "model_tier": config.model_tier,
                    "phases": [config.phase.value],
                    "prompt_path": str(self.get_agent_prompt_path(config.agent_code) or "not_found"),
                }
            else:
                roster[config.agent_code]["phases"].append(config.phase.value)

        return roster


class PhaseExecutor:
    """
    Executes a construction phase with real agent invocation.

    This is the main integration point for running agents during
    sprint construction. It handles:
    - Loading agent prompts
    - Preparing inputs
    - Invoking the agent via AgentExecutor (NO simulation fallback)
    - Capturing outputs and metrics
    - Managing handoffs

    Sprint 125: Simulation mode removed. Agents must execute or fail loudly.
    """

    def __init__(self, invoker: AgentInvoker):
        self.invoker = invoker

    def execute_phase(
        self,
        phase: ConstructionPhase,
        config: PhaseConfig,
        previous_output: Optional[dict[str, Any]] = None,
        db_session=None,  # Optional DB session for skills lookup
    ) -> tuple[PhaseResult, HandoffPackage | None]:
        """
        Execute a single construction phase via AgentExecutor.

        S2C-006: Skills Integration
        - Loads skills by agent_code for prompt context
        - Falls back to phase-default skills when no DB available
        - Tracks skill usage in execution metrics

        Sprint 125: Raises AgentExecutionError on any failure.
        No simulation fallback exists.
        """
        # Start tracking
        self.invoker.start_agent_work(phase, config)

        # Prepare input
        input_doc = self.invoker.prepare_phase_input(phase, config, previous_output)

        # Load agent skills (S2C-006 Integration)
        skills_context = self._load_agent_skills(db_session, config.agent_code, phase.value)
        if skills_context:
            input_doc["agent_skills"] = skills_context
            self.invoker.record_thinking(f"Loaded {len(skills_context.get('skills', []))} skills for agent")
            # Track skills in metrics
            if self.invoker._current_metrics:
                self.invoker._current_metrics.skills_loaded = [
                    s.get("skill_name", "unknown") for s in skills_context.get("skills", [])
                ]
                self.invoker._current_metrics.skills_source = skills_context.get("source", "unknown")

        # Execute agent work - NO SIMULATION FALLBACK (Sprint 125: Lobotomy)
        agent_prompt = self.invoker.load_agent_prompt(config.agent_code)
        if not agent_prompt:
            raise AgentExecutionError(
                f"CRITICAL: No agent prompt found for {config.agent_code}. "
                f"Real execution required. Cannot proceed without prompt file."
            )

        self.invoker.record_thinking(f"Starting {config.description}")
        self.invoker.record_thinking(f"Agent: {config.agent_code}, Model: {config.model_tier}")

        try:
            execution_result = self.invoker.executor.execute_agent(
                agent_code=config.agent_code,
                agent_prompt=agent_prompt,
                task_input=input_doc,
            )

            # Extract output from execution result
            output_doc = execution_result.output if hasattr(execution_result, "output") else execution_result

            # Record agent thinking if available
            if hasattr(execution_result, "thinking") and execution_result.thinking:
                for thought in execution_result.thinking:
                    self.invoker.record_thinking(thought)

            # Update metrics if available
            if self.invoker._current_metrics and hasattr(execution_result, "tokens_used"):
                self.invoker._current_metrics.tokens_used = execution_result.tokens_used

        except AgentExecutionError:
            raise  # Re-raise our own errors without wrapping
        except Exception as e:
            raise AgentExecutionError(
                f"CRITICAL: Agent {config.agent_code} failed. Real execution required. Error: {e}"
            ) from e

        # Complete the work
        result, metrics = self.invoker.complete_agent_work(
            phase=phase,
            output_document=output_doc,
            status=PhaseStatus.COMPLETED,
            handoff_notes=f"Phase {phase.value} completed successfully",
        )

        # Create handoff for next phase
        handoff = None
        next_phase = self.invoker.orchestrator.get_next_phase(phase)
        if next_phase and next_phase != ConstructionPhase.COMPLETE:
            next_config = self.invoker.orchestrator.get_phase_config(next_phase)
            handoff = self.invoker.create_handoff(
                from_config=config,
                to_config=next_config,
                output_document=output_doc,
                notes=f"Ready for {next_phase.value}",
            )

        return result, handoff

    def _load_agent_skills(
        self,
        db_session,
        agent_code: str,
        phase_name: str,
    ) -> dict[str, Any]:
        """
        Load skills for an agent with fallback to phase defaults.

        S2C-006: Agent Invoker Integration

        Args:
            db_session: Optional database session
            agent_code: Agent code (e.g., "product_owner_sadc")
            phase_name: Current phase name for default skills

        Returns:
            Dict containing skills and formatted context
        """
        skills = []
        source = "none"

        # Try loading from database by agent_code
        if db_session:
            try:
                from backend.skills.service import (
                    format_skills_for_prompt,
                    get_skills_by_agent_code,
                )

                skills = get_skills_by_agent_code(db_session, agent_code)
                source = "database"
                log.debug(f"Loaded {len(skills)} skills from database for {agent_code}")
            except Exception as e:
                log.warning(f"Failed to load skills from database: {e}")

        # Fallback to phase-default skills
        if not skills:
            try:
                from backend.skills.service import get_default_phase_skills

                skills = get_default_phase_skills(phase_name)
                source = "phase_defaults"
                log.debug(f"Using {len(skills)} default skills for phase {phase_name}")
            except Exception as e:
                log.warning(f"Failed to load default skills: {e}")

        if not skills:
            return {}

        # Format skills for prompt context
        try:
            from backend.skills.service import format_skills_for_prompt

            formatted = format_skills_for_prompt(skills)
        except Exception:
            # Simple fallback formatting
            formatted = "\n".join(
                f"- {s.get('skill_name', 'unknown')}: {s.get('description', '')[:100]}" for s in skills
            )

        return {
            "skills": skills,
            "formatted_context": formatted,
            "source": source,
            "count": len(skills),
        }
