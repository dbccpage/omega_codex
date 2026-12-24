"""
--- yaml
title: development_engine
file_name: development_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/development_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

DevelopmentEngine -- orchestrates sprint workflows via JSON definitions.

Moves sprint lifecycle control from prompt-based (Tier 3) to engine-based (Tier 2).

ADR-117-001: DevelopmentEngine composes WorkflowExecutor, does NOT extend
Engine base class. The Engine base is a poll-based job-queue processor
mismatched for workflow orchestration.

Sprint 117: STORY-117-001
"""

from __future__ import annotations

import asyncio
import logging
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from anomalon_kernel.application.services.orchestration.workflow_executor import WorkflowExecutor

logger = logging.getLogger(__name__)

# Project root for resolving workflow JSON paths
PROJECT_ROOT = Path(__file__).parent.parent.parent.parent

# Maps sprint phases to workflow JSON filenames (without .json extension).
# These correspond to files in .anomalon/workflows/.
WORKFLOW_REGISTRY: dict[str, str] = {
    "planning": "sprint_planning",
    "review": "sprint_planning_review",
    "execution": "sprint_execution",
    "devops_review": "sprint_devops_review",
    "retrospective": "sprint_retrospective",
}


@dataclass
class WorkflowResult:
    """Result of executing a sprint phase workflow."""

    success: bool
    phase: str
    steps_completed: int
    errors: list[str] = field(default_factory=list)
    context: dict[str, Any] = field(default_factory=dict)


class DevelopmentEngine:
    """Orchestrates sprint workflows by composing WorkflowExecutor.

    Loads JSON workflow definitions from .anomalon/workflows/, runs pre-condition
    gates, and delegates step execution to WorkflowExecutor.

    Example usage::

        engine = DevelopmentEngine()
        result = await engine.start_phase("sprint-117", "planning")
    """

    def __init__(
        self,
        *,
        workflows_dir: Path | None = None,
        gate_registry: dict[str, Callable[..., bool]] | None = None,
        step_handlers: dict[str, Callable[..., Any]] | None = None,
        on_event: Callable[[str, dict[str, Any]], None] | None = None,
    ) -> None:
        """Initialize the DevelopmentEngine.

        Args:
            workflows_dir: Directory containing workflow JSON files.
                Defaults to PROJECT_ROOT / .anomalon / workflows.
            gate_registry: Mapping of gate names to callable predicates.
                Each callable receives the context dict and returns True if
                the gate passes. Gates are optional -- if no registry is
                provided, all gates are skipped.
            step_handlers: Mapping of step names to handler functions,
                forwarded to WorkflowExecutor.
            on_event: Optional callback for event emission.  Called with
                (event_name, event_data) for lifecycle events such as
                ``phase_start`` and ``phase_complete``.
        """
        self._workflows_dir = workflows_dir or (PROJECT_ROOT / "anomalon_kernel" / ".workflows")
        self._gate_registry: dict[str, Callable[..., bool]] = gate_registry or {}
        self._step_handlers: dict[str, Callable[..., Any]] = step_handlers or {}
        self._on_event = on_event
        self._executor = WorkflowExecutor(
            workflows_dir=self._workflows_dir,
            step_handlers=self._step_handlers,
        )

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    async def start_phase(
        self,
        sprint_id: str,
        phase: str,
    ) -> WorkflowResult:
        """Start a sprint phase workflow.

        Loads the JSON workflow for *phase*, runs pre-condition gates,
        then delegates execution to :class:`WorkflowExecutor`.

        Args:
            sprint_id: Identifier for the sprint (e.g. ``"sprint-117"``).
            phase: One of the keys in :data:`WORKFLOW_REGISTRY`.

        Returns:
            A :class:`WorkflowResult` summarising the outcome.
        """
        # --- Validate phase ---
        if phase not in WORKFLOW_REGISTRY:
            valid = ", ".join(sorted(WORKFLOW_REGISTRY))
            return WorkflowResult(
                success=False,
                phase=phase,
                steps_completed=0,
                errors=[f"Invalid phase '{phase}'. Valid phases: {valid}"],
            )

        workflow_name = WORKFLOW_REGISTRY[phase]

        # --- Build context ---
        sprint_dir = PROJECT_ROOT / ".anomalon" / "sprints" / sprint_id
        context: dict[str, Any] = {
            "sprint_id": sprint_id,
            "sprint_dir": sprint_dir,
            "phase": phase,
            "outputs": {},
        }

        # --- Emit phase_start ---
        self._emit_event("phase_start", {"sprint_id": sprint_id, "phase": phase})

        # --- Load workflow definition ---
        try:
            workflow_def = self._executor.load_workflow(workflow_name)
        except FileNotFoundError as exc:
            return WorkflowResult(
                success=False,
                phase=phase,
                steps_completed=0,
                errors=[str(exc)],
                context=context,
            )

        # --- Pre-condition gates ---
        steps = workflow_def.get("steps", [])
        gate_error = self._run_pre_gates(steps, context)
        if gate_error is not None:
            return WorkflowResult(
                success=False,
                phase=phase,
                steps_completed=0,
                errors=[gate_error],
                context=context,
            )

        # --- Execute steps iteratively ---
        steps_completed = 0
        errors: list[str] = []

        for step in steps:
            step_result = await self._execute_step(step, context)
            if step_result is not None:
                errors.append(step_result)
            else:
                steps_completed += 1
                # Accumulate outputs from step handlers
                step_name = step.get("name", "unnamed")
                context["outputs"][step_name] = True

            # Follow transition -- stop if next_step is None
            transition = step.get("transition", {})
            if transition.get("next_step") is None:
                break

        success = len(errors) == 0

        # --- Emit phase_complete ---
        self._emit_event(
            "phase_complete",
            {
                "sprint_id": sprint_id,
                "phase": phase,
                "success": success,
                "steps_completed": steps_completed,
            },
        )

        return WorkflowResult(
            success=success,
            phase=phase,
            steps_completed=steps_completed,
            errors=errors,
            context=context,
        )

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    def _run_pre_gates(
        self,
        steps: list[dict[str, Any]],
        context: dict[str, Any],
    ) -> str | None:
        """Run pre-condition gates for the first step that has a trigger.

        Returns an error message string if a gate fails, or ``None`` if all
        gates pass (or no gates are defined).
        """
        for step in steps:
            trigger = step.get("trigger")
            if trigger is not None:
                error = self._check_gate(trigger, context)
                if error is not None:
                    return error
        return None

    def _check_gate(
        self,
        gate_name: str,
        context: dict[str, Any],
    ) -> str | None:
        """Delegate gate check to the injectable gate registry.

        Args:
            gate_name: Name of the gate to check.
            context: Current workflow context.

        Returns:
            Error message if the gate fails, ``None`` if it passes or
            if no gate handler is registered (gates are optional).
        """
        handler = self._gate_registry.get(gate_name)
        if handler is None:
            # No handler registered -- gate is optional, pass through
            logger.debug("No gate handler for '%s', skipping", gate_name)
            return None

        try:
            result = handler(context)
        except Exception as exc:
            msg = f"Gate '{gate_name}' raised an exception: {exc}"
            logger.warning(msg)
            return msg

        if not result:
            return f"Gate '{gate_name}' failed"
        return None

    async def _execute_step(
        self,
        step: dict[str, Any],
        context: dict[str, Any],
    ) -> str | None:
        """Execute a single workflow step deterministically.

        This is an iterative implementation (called in a for-loop by
        ``start_phase``), NOT recursive.

        Args:
            step: Step definition from the workflow JSON.
            context: Mutable context dict carrying sprint state.

        Returns:
            Error message string if the step failed, ``None`` on success.
        """
        step_name = step.get("name", "unnamed")

        try:
            if "parallel_agents" in step:
                await self._execute_parallel(step["parallel_agents"], context)
            else:
                # Delegate to step handler if available
                handler = self._step_handlers.get(step_name)
                if handler is not None:
                    await handler(step, context)
                else:
                    logger.debug(
                        "No handler for step '%s', marking as simulated",
                        step_name,
                    )
        except Exception as exc:
            msg = f"Step '{step_name}' failed: {exc}"
            logger.warning(msg)
            return msg

        return None

    async def _execute_parallel(
        self,
        parallel_agents: list[dict[str, Any]],
        context: dict[str, Any],
    ) -> None:
        """Execute parallel agent tasks from a workflow step.

        Creates async tasks for each agent in the ``parallel_agents`` list
        and gathers results concurrently.

        Args:
            parallel_agents: List of agent definitions from the workflow JSON.
            context: Mutable context dict carrying sprint state.
        """
        tasks: list[asyncio.Task[dict[str, Any]]] = []
        for agent_def in parallel_agents:
            agent_name = agent_def.get("agent", "unknown")
            handler = self._step_handlers.get(agent_name)
            if handler is not None:
                tasks.append(asyncio.create_task(handler(agent_def, context)))
            else:
                tasks.append(asyncio.create_task(self._noop_agent(agent_name)))

        results = await asyncio.gather(*tasks, return_exceptions=True)

        # Merge agent outputs into context
        for i, agent_def in enumerate(parallel_agents):
            result = results[i]
            if isinstance(result, BaseException):
                logger.warning(
                    "Parallel agent '%s' failed: %s",
                    agent_def.get("agent", "unknown"),
                    result,
                )
                continue
            if isinstance(result, dict):
                for key, value in result.items():
                    context["outputs"][key] = value

    @staticmethod
    async def _noop_agent(agent_name: str) -> dict[str, Any]:
        """No-op placeholder for agents without a registered handler.

        Args:
            agent_name: Name of the agent.

        Returns:
            Dict indicating simulated execution.
        """
        return {"agent": agent_name, "simulated": True}

    def _emit_event(
        self,
        event_name: str,
        event_data: dict[str, Any],
    ) -> None:
        """Emit a lifecycle event via the optional callback.

        Args:
            event_name: Name of the event (e.g. ``"phase_start"``).
            event_data: Payload for the event.
        """
        if self._on_event is not None:
            try:
                self._on_event(event_name, event_data)
            except Exception:
                logger.exception("Event callback failed for event '%s'", event_name)
