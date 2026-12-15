"""
--- yaml
title: workflow_executor
file_name: workflow_executor.py
file_location: ~/anomalon/anomalon_kernel/application/services/orchestration/orchestration/workflow_executor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Workflow Executor for hydrating JSON workflow definitions.

This module implements the WorkflowExecutor class that can load and execute
workflow definitions from JSON files (e.g., .anomalon/workflows/sprint_planning.json).

Sprint 104: STORY-104-001

Key concepts:
- Load workflow JSON from filesystem
- Execute steps sequentially or in parallel
- Create BLOB1 at step start, BLOB2 at step end
- Handle transitions and conditions
- Escalate on error thresholds
"""

from __future__ import annotations

import asyncio
import json
import logging
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Callable

logger = logging.getLogger(__name__)

# Paths
PROJECT_ROOT = Path(__file__).parent.parent.parent
WORKFLOWS_DIR = PROJECT_ROOT / "anomalon_kernel" / ".workflows"
BLOB_OUTPUT_DIR = PROJECT_ROOT / "anomalon" / "2_agent_spawn_despawn_blobs"
EXECUTION_LOG_DIR = PROJECT_ROOT / "anomalon" / "1_execution_logs"


class StepStatus(Enum):
    """Status of a workflow step."""

    PENDING = "pending"
    RUNNING = "running"
    COMPLETE = "complete"
    FAILED = "failed"
    SKIPPED = "skipped"


class WorkflowStatus(Enum):
    """Status of overall workflow."""

    NOT_STARTED = "not_started"
    RUNNING = "running"
    COMPLETE = "complete"
    FAILED = "failed"
    BLOCKED = "blocked"


@dataclass
class StepResult:
    """Result of executing a workflow step."""

    step_id: int
    step_name: str
    status: StepStatus
    outputs: dict[str, Any] = field(default_factory=dict)
    error: str | None = None
    duration_seconds: float = 0.0
    blob_id: str | None = None


@dataclass
class WorkflowResult:
    """Result of executing a complete workflow."""

    workflow_name: str
    status: WorkflowStatus
    steps: list[StepResult] = field(default_factory=list)
    total_duration_seconds: float = 0.0
    error: str | None = None


class WorkflowExecutor:
    """Executes JSON workflow definitions.

    Example usage:
        executor = WorkflowExecutor()
        result = await executor.execute("sprint_planning", inputs={
            "sprint_number": 104,
            "sprint_goal": "Workflow Hydration",
            "sprint_type": "architecture"
        })
    """

    def __init__(
        self,
        workflows_dir: Path = WORKFLOWS_DIR,
        step_handlers: dict[str, Callable] | None = None,
    ) -> None:
        """Initialize the executor.

        Args:
            workflows_dir: Directory containing workflow JSON files.
            step_handlers: Optional mapping of step names to handler functions.
        """
        self.workflows_dir = workflows_dir
        self.step_handlers = step_handlers or {}
        self._state: dict[str, Any] = {}
        self._current_workflow: dict[str, Any] | None = None

    def load_workflow(self, workflow_name: str) -> dict[str, Any]:
        """Load a workflow definition from JSON.

        Args:
            workflow_name: Name of the workflow (without .json extension).

        Returns:
            Parsed workflow dict.

        Raises:
            FileNotFoundError: If workflow file doesn't exist.
        """
        workflow_path = self.workflows_dir / f"{workflow_name}.json"
        if not workflow_path.exists():
            raise FileNotFoundError(f"Workflow not found: {workflow_path}")

        with open(workflow_path, "r") as f:
            return json.load(f)

    def list_workflows(self) -> list[str]:
        """List all available workflows."""
        return [p.stem for p in self.workflows_dir.glob("*.json")]

    async def execute(
        self,
        workflow_name: str,
        inputs: dict[str, Any] | None = None,
    ) -> WorkflowResult:
        """Execute a workflow by name.

        Args:
            workflow_name: Name of the workflow to execute.
            inputs: Initial inputs for the workflow.

        Returns:
            WorkflowResult with all step results.
        """
        start_time = datetime.now(timezone.utc)

        try:
            workflow = self.load_workflow(workflow_name)
            self._current_workflow = workflow
            self._state = inputs or {}

            logger.info(f"Starting workflow: {workflow_name}")
            self._log_execution(f"WORKFLOW_START | {workflow_name}")

            steps = workflow.get("steps", [])
            step_results: list[StepResult] = []

            for step in steps:
                result = await self._execute_step(step)
                step_results.append(result)

                if result.status == StepStatus.FAILED:
                    # Check escalation thresholds
                    error_count = sum(1 for r in step_results if r.status == StepStatus.FAILED)
                    threshold = workflow.get("escalation", {}).get("ci_failure_threshold", 3)

                    if error_count >= threshold:
                        logger.error(f"Workflow {workflow_name} exceeded failure threshold")
                        return WorkflowResult(
                            workflow_name=workflow_name,
                            status=WorkflowStatus.FAILED,
                            steps=step_results,
                            error=f"Exceeded failure threshold: {error_count} failures",
                        )

                # Handle transitions
                transition = step.get("transition", {})
                if transition.get("next_step") is None:
                    break  # End of workflow

            end_time = datetime.now(timezone.utc)
            duration = (end_time - start_time).total_seconds()

            # Determine final status: any failed step means workflow failed
            has_failures = any(r.status == StepStatus.FAILED for r in step_results)
            if has_failures:
                failed_names = [r.step_name for r in step_results if r.status == StepStatus.FAILED]
                self._log_execution(f"WORKFLOW_FAILED | {workflow_name} | failed_steps={failed_names}")
                return WorkflowResult(
                    workflow_name=workflow_name,
                    status=WorkflowStatus.FAILED,
                    steps=step_results,
                    total_duration_seconds=duration,
                    error=f"Steps failed: {', '.join(failed_names)}",
                )

            self._log_execution(f"WORKFLOW_COMPLETE | {workflow_name} | duration={duration:.1f}s")

            return WorkflowResult(
                workflow_name=workflow_name,
                status=WorkflowStatus.COMPLETE,
                steps=step_results,
                total_duration_seconds=duration,
            )

        except Exception as e:
            logger.exception(f"Workflow {workflow_name} failed: {e}")
            return WorkflowResult(
                workflow_name=workflow_name,
                status=WorkflowStatus.FAILED,
                error=str(e),
            )

    async def _execute_step(self, step: dict[str, Any]) -> StepResult:
        """Execute a single workflow step.

        Args:
            step: Step definition from workflow JSON.

        Returns:
            StepResult with outputs and status.
        """
        step_id = step.get("step_id", 0)
        step_name = step.get("name", "unnamed")

        start_time = datetime.now(timezone.utc)

        try:
            # Create BLOB1 for step
            blob_id = self._create_step_blob1(step)

            self._log_execution(f"STEP_START | {step_name} | step_id={step_id}")

            # Check for parallel agents
            if "parallel_agents" in step:
                outputs = await self._execute_parallel(step["parallel_agents"])
            else:
                # Execute single agent step
                handler = self.step_handlers.get(step_name)
                if handler:
                    outputs = await handler(step, self._state)
                else:
                    # Default: simulate step completion
                    outputs = {"simulated": True, "step_name": step_name}

            # Store outputs in state
            for key, value in outputs.items():
                self._state[key] = value

            end_time = datetime.now(timezone.utc)
            duration = (end_time - start_time).total_seconds()

            # Create BLOB2 for step
            self._create_step_blob2(step, blob_id, success=True, outputs=outputs)

            self._log_execution(f"STEP_COMPLETE | {step_name} | duration={duration:.1f}s")

            return StepResult(
                step_id=step_id,
                step_name=step_name,
                status=StepStatus.COMPLETE,
                outputs=outputs,
                duration_seconds=duration,
                blob_id=blob_id,
            )

        except Exception as e:
            end_time = datetime.now(timezone.utc)
            duration = (end_time - start_time).total_seconds()

            self._log_execution(f"STEP_FAILED | {step_name} | error={e}")

            return StepResult(
                step_id=step_id,
                step_name=step_name,
                status=StepStatus.FAILED,
                error=str(e),
                duration_seconds=duration,
            )

    async def _execute_parallel(
        self,
        parallel_agents: list[dict[str, Any]],
    ) -> dict[str, Any]:
        """Execute parallel agent tasks.

        Args:
            parallel_agents: List of agent definitions to run in parallel.

        Returns:
            Combined outputs from all agents.
        """
        tasks = []
        for agent_def in parallel_agents:
            agent_name = agent_def.get("agent", "unknown")
            task = agent_def.get("task", "")

            # Create async task for each agent
            tasks.append(self._simulate_agent_task(agent_name, task))

        results = await asyncio.gather(*tasks, return_exceptions=True)

        # Combine outputs
        combined = {}
        for i, agent_def in enumerate(parallel_agents):
            outputs = agent_def.get("outputs", [])
            result = results[i]
            if isinstance(result, BaseException):
                logger.warning(f"Agent {agent_def.get('agent')} failed: {result}")
                continue
            for output_name in outputs:
                combined[output_name] = result.get(output_name, f"simulated_{output_name}")

        return combined

    async def _simulate_agent_task(
        self,
        agent_name: str,
        task: str,
    ) -> dict[str, Any]:
        """Simulate an agent task (placeholder for real implementation).

        Args:
            agent_name: Name of the agent.
            task: Task description.

        Returns:
            Simulated outputs.
        """
        # TODO: Replace with actual agent invocation
        await asyncio.sleep(0.1)  # Simulate work
        return {
            "agent": agent_name,
            "task": task,
            "result": "simulated",
        }

    def _create_step_blob1(self, step: dict[str, Any]) -> str:
        """Create BLOB1 for step start.

        Args:
            step: Step definition.

        Returns:
            Evaluation ID.
        """
        BLOB_OUTPUT_DIR.mkdir(parents=True, exist_ok=True)

        eval_id = str(uuid.uuid4())
        timestamp = datetime.now(timezone.utc).isoformat()
        step_name = step.get("name", "unnamed")

        blob1 = {
            "blob_type": "BLOB-1",
            "evaluation_id": eval_id,
            "timestamp": timestamp,
            "step_name": step_name,
            "step_id": step.get("step_id"),
            "agent": step.get("agent"),
            "duration_estimate": step.get("duration_minutes"),
            "prediction_source": "workflow",
        }

        filename = f"{timestamp.replace(':', '')}_{step_name}_BLOB1.json"
        with open(BLOB_OUTPUT_DIR / filename, "w") as f:
            json.dump(blob1, f, indent=2)

        return eval_id

    def _create_step_blob2(
        self,
        step: dict[str, Any],
        eval_id: str,
        success: bool,
        outputs: dict[str, Any],
    ) -> None:
        """Create BLOB2 for step completion.

        Args:
            step: Step definition.
            eval_id: Evaluation ID from BLOB1.
            success: Whether step succeeded.
            outputs: Step outputs.
        """
        timestamp = datetime.now(timezone.utc).isoformat()
        step_name = step.get("name", "unnamed")

        blob2 = {
            "blob_type": "BLOB-2",
            "evaluation_id": eval_id,
            "timestamp": timestamp,
            "step_name": step_name,
            "step_id": step.get("step_id"),
            "success": success,
            "outputs": outputs,
        }

        filename = f"{timestamp.replace(':', '')}_{step_name}_BLOB2.json"
        with open(BLOB_OUTPUT_DIR / filename, "w") as f:
            json.dump(blob2, f, indent=2)

    def _log_execution(self, message: str) -> None:
        """Log to execution log file.

        Args:
            message: Log message.
        """
        EXECUTION_LOG_DIR.mkdir(parents=True, exist_ok=True)

        timestamp = datetime.now(timezone.utc).isoformat()
        log_date = datetime.now().strftime("%Y-%m-%d")
        log_path = EXECUTION_LOG_DIR / f"{log_date}_execution.md"

        with open(log_path, "a") as f:
            f.write(f"{timestamp} | {message}\n")
