"""
--- yaml
title: engine
file_name: engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/development/engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

DevelopmentEngine -- Sprint Workflow Orchestration (Tier 2).

Sprint 118 STORY-118-003: Engine skeleton following ADR-034-001 pattern.
Migrates sprint orchestration from Tier 3 (SKILL.md text) to Tier 2
(deterministic Python with hard gate enforcement).
"""

from __future__ import annotations

import logging
from pathlib import Path
from typing import Any

from anomalon_kernel.application.services.service_lib.events.sprint_events import (
    EventStoreProtocol,
    EventType,
    SprintEvent,
)
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.application.services.sdlc.development.gates import GateViolation, SprintPhase, enforce_gate
from anomalon_kernel.application.services.sdlc.development.workflow_loader import (
    WorkflowDefinition,
    load_workflow,
    workflow_to_phase_configs,
)
from anomalon_kernel.application.services.sdlc.shared.phase_executor import PhaseConfig
from anomalon_kernel.application.services.sdlc.shared.state_machine import LinearStateMachine

logger = logging.getLogger(__name__)

# Maps SprintPhase -> workflow JSON filename (without .json extension)
WORKFLOW_REGISTRY: dict[SprintPhase, str] = {
    SprintPhase.PLANNING: "sprint_planning",
    SprintPhase.REVIEW: "sprint_planning_review",
    SprintPhase.EXECUTION: "sprint_execution",
    SprintPhase.DEVOPS_REVIEW: "sprint_devops_review",
    SprintPhase.RETROSPECTIVE: "sprint_retrospective",
}

# Default sprint directory root
SPRINT_DIR_ROOT = Path(".anomalon/sprints")


class DevelopmentEngine(Engine):
    """Engine for sprint workflow orchestration.

    Subclasses Engine (ADR-034-001) and composes a LinearStateMachine
    for phase progression through SprintPhase values.

    The engine enforces hard gates at phase transitions using Python
    Path.exists() checks instead of SKILL.md text prompts.

    Usage::

        engine = DevelopmentEngine()
        result = await engine.process(EngineInput.create({
            "sprint_id": 118,
            "phase": "execution",
        }))
        if not result.success:
            print(f"Gate blocked: {result.error}")
    """

    name = "development_engine"

    def __init__(
        self,
        sprint_dir_root: Path | None = None,
        workflows_dir: Path | None = None,
        event_store: EventStoreProtocol | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self._sprint_dir_root = sprint_dir_root or SPRINT_DIR_ROOT
        self._workflows_dir = workflows_dir
        self._event_store = event_store
        self._state_machine = LinearStateMachine[SprintPhase](
            phases=list(SprintPhase),
            advance_event="complete",
        )

    def _emit(self, sprint_id: str, phase: str, event_type: EventType, **metadata: object) -> None:
        """Emit a SprintEvent to the event store (if configured)."""
        if self._event_store is None:
            return
        self._event_store.append(
            SprintEvent(
                event_type=event_type,
                sprint_id=str(sprint_id),
                phase=phase,
                step_name=self.name,
                metadata=dict(metadata),
            )
        )

    def _get_sprint_dir(self, sprint_id: int | str) -> Path:
        """Resolve the sprint directory path for a given sprint ID."""
        return self._sprint_dir_root / str(sprint_id)

    def load_workflow_definition(self, phase: SprintPhase) -> WorkflowDefinition | None:
        """Load the workflow JSON for a given phase.

        Args:
            phase: The sprint phase to load workflow for.

        Returns:
            WorkflowDefinition or None if phase has no registered workflow.
        """
        workflow_type = WORKFLOW_REGISTRY.get(phase)
        if workflow_type is None:
            return None

        try:
            return load_workflow(workflow_type, workflows_dir=self._workflows_dir)
        except (FileNotFoundError, KeyError) as e:
            logger.warning("Failed to load workflow for %s: %s", phase.value, e)
            return None

    def get_phase_configs(self, phase: SprintPhase) -> list[PhaseConfig]:
        """Get PhaseConfig objects for a given sprint phase.

        Args:
            phase: The sprint phase.

        Returns:
            List of PhaseConfig objects, or empty list if no workflow found.
        """
        wf = self.load_workflow_definition(phase)
        if wf is None:
            return []
        return workflow_to_phase_configs(wf)

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process a sprint workflow request.

        Expected input.content:
            {"sprint_id": int, "phase": str}

        Gate enforcement:
        - Checks hard gates for the requested phase
        - Returns EngineOutput.failure() on gate violation (no exceptions)

        Args:
            input: EngineInput with sprint_id and phase in content.

        Returns:
            EngineOutput with success/failure and phase configs as result.
        """
        try:
            content = input.content
            if not isinstance(content, dict):
                return EngineOutput.failure(
                    request_id=input.request_id,
                    error="input.content must be a dict with 'sprint_id' and 'phase'",
                )

            sprint_id = content.get("sprint_id")
            phase_str = content.get("phase")

            if sprint_id is None or phase_str is None:
                return EngineOutput.failure(
                    request_id=input.request_id,
                    error="Missing required fields: 'sprint_id' and 'phase'",
                )

            # Parse phase
            try:
                phase = SprintPhase(phase_str)
            except ValueError:
                valid = [p.value for p in SprintPhase]
                return EngineOutput.failure(
                    request_id=input.request_id,
                    error=f"Invalid phase '{phase_str}'. Valid phases: {valid}",
                )

            # Resolve sprint directory
            sprint_dir = self._get_sprint_dir(sprint_id)
            sid = str(sprint_id)

            # Emit phase start
            self._emit(sid, phase.value, EventType.PHASE_START)

            # Enforce hard gate
            try:
                enforce_gate(phase, sprint_dir)
                self._emit(sid, phase.value, EventType.GATE_PASSED)
            except GateViolation as gv:
                self._emit(sid, phase.value, EventType.GATE_FAILED, error=str(gv))
                return EngineOutput.failure(
                    request_id=input.request_id,
                    error=str(gv),
                )

            # Set state machine to requested phase
            self._state_machine.set_state(phase)

            # Load workflow definition and phase configs
            phase_configs = self.get_phase_configs(phase)

            # Emit phase complete
            self._emit(sid, phase.value, EventType.PHASE_COMPLETE)

            return EngineOutput(
                request_id=input.request_id,
                result={
                    "sprint_id": sprint_id,
                    "phase": phase.value,
                    "phase_configs": len(phase_configs),
                    "workflow_loaded": len(phase_configs) > 0,
                },
                success=True,
                metadata={
                    "engine": self.name,
                    "sprint_dir": str(sprint_dir),
                },
            )

        except Exception as e:
            logger.exception("DevelopmentEngine.process() unexpected error: %s", e)
            return EngineOutput.failure(
                request_id=input.request_id,
                error=f"Unexpected error: {e}",
            )
