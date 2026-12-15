"""
--- yaml
title: workflow
file_name: workflow.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/workflow.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Workflow Orchestrator - Agent handoff and task state management

Manages the workflow:
  development -> testing -> review -> done

Each stage is handled by a specific agent type:
- development: developer
- testing: tester
- review: reviewer
- done: task complete
"""

from dataclasses import dataclass
from datetime import datetime
from enum import Enum
from typing import Any, Dict, List, Optional

from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger
from anomalon_kernel.application.services.sdlc.service import SDLCService
from anomalon_kernel.application.services.sprints.models import AgentActivity, SprintTask

log = get_logger(__name__)


class WorkflowStage(str, Enum):
    """Task workflow stages."""

    DEVELOPMENT = "development"
    TESTING = "testing"
    REVIEW = "review"
    DONE = "done"
    BLOCKED = "blocked"


class TaskStatus(str, Enum):
    """Task status values."""

    PENDING = "pending"
    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    BLOCKED = "blocked"
    FAILED = "failed"


@dataclass
class TaskWorkflow:
    """Defines the workflow for a task type."""

    stages: List[WorkflowStage]
    stage_agents: Dict[WorkflowStage, Optional[str]]  # stage -> agent_code (None for terminal stages)
    auto_advance: bool = True  # Automatically advance to next stage on completion


# Default workflow: developer -> tester -> reviewer
DEFAULT_WORKFLOW = TaskWorkflow(
    stages=[
        WorkflowStage.DEVELOPMENT,
        WorkflowStage.TESTING,
        WorkflowStage.REVIEW,
        WorkflowStage.DONE,
    ],
    stage_agents={
        WorkflowStage.DEVELOPMENT: "developer",
        WorkflowStage.TESTING: "tester",
        WorkflowStage.REVIEW: "reviewer",
        WorkflowStage.DONE: None,
    },
    auto_advance=True,
)

# Bug fix workflow: developer -> tester -> done (skip review for hot fixes)
HOTFIX_WORKFLOW = TaskWorkflow(
    stages=[
        WorkflowStage.DEVELOPMENT,
        WorkflowStage.TESTING,
        WorkflowStage.DONE,
    ],
    stage_agents={
        WorkflowStage.DEVELOPMENT: "developer",
        WorkflowStage.TESTING: "tester",
        WorkflowStage.DONE: None,
    },
    auto_advance=True,
)

# Security-critical workflow: developer -> security -> tester -> reviewer
SECURITY_WORKFLOW = TaskWorkflow(
    stages=[
        WorkflowStage.DEVELOPMENT,
        WorkflowStage.TESTING,  # Represents security testing
        WorkflowStage.REVIEW,
        WorkflowStage.DONE,
    ],
    stage_agents={
        WorkflowStage.DEVELOPMENT: "developer",
        WorkflowStage.TESTING: "security",  # Security agent for testing
        WorkflowStage.REVIEW: "reviewer",
        WorkflowStage.DONE: None,
    },
    auto_advance=True,
)


class WorkflowOrchestrator:
    """
    Orchestrates task workflow and agent handoffs.

    Usage:
        orchestrator = WorkflowOrchestrator(db)

        # Start a task
        activity = orchestrator.start_task("TASK-001")

        # Agent completes work and self-evaluates
        orchestrator.complete_stage(
            "TASK-001",
            activity_id=activity.activity_id,
            metrics={"files_modified": 3, "tests_written": 5},
            self_evaluation={
                "understanding": 0.9,
                "confidence": 0.8,
                "quality": 0.85,
                "concerns": ["Need more integration tests"]
            },
            self_score=0.85
        )

        # Task automatically advances to next stage and agent
    """

    def __init__(self, db: Session, workflow: Optional[TaskWorkflow] = None):
        self.db = db
        self.service = SDLCService(db)
        self.workflow = workflow or DEFAULT_WORKFLOW

    def get_current_agent(self, task_code: str) -> Optional[str]:
        """Get the agent code for the task's current stage."""
        task = self.service.get_task(task_code)
        if not task:
            return None

        stage = WorkflowStage(task.workflow_stage)
        return self.workflow.stage_agents.get(stage)

    def get_next_stage(self, current_stage: WorkflowStage) -> Optional[WorkflowStage]:
        """Get the next stage in the workflow."""
        try:
            current_idx = self.workflow.stages.index(current_stage)
            if current_idx < len(self.workflow.stages) - 1:
                return self.workflow.stages[current_idx + 1]
        except ValueError:
            # current_stage is not in the workflow stages; return None to indicate no next stage
            log.warning(f"Current stage '{current_stage}' not found in workflow stages.")
        return None

    def start_task(
        self,
        task_code: str,
        agent_code: Optional[str] = None,
    ) -> AgentActivity:
        """
        Start working on a task.

        If agent_code is not provided, uses the agent for the current workflow stage.
        Returns the created AgentActivity for tracking.
        """
        task = self.service.get_task(task_code)
        if not task:
            raise ValueError(f"Task {task_code} not found")

        # Determine agent
        if not agent_code:
            stage = WorkflowStage(task.workflow_stage)
            agent_code = self.workflow.stage_agents.get(stage)

        if not agent_code:
            raise ValueError(f"No agent defined for stage {task.workflow_stage}")

        # Assign task to agent
        self.service.assign_task(task_code, agent_code)

        # Start activity tracking
        activity = self.service.start_activity(
            agent_code=agent_code,
            task_code=task_code,
        )

        log.info(
            "Task started",
            task_code=task_code,
            agent_code=agent_code,
            workflow_stage=task.workflow_stage,
            activity_id=activity.activity_id,
        )

        return activity

    def complete_stage(
        self,
        task_code: str,
        activity_id: int,
        status: str = "complete",
        metrics: Optional[Dict[str, Any]] = None,
        self_evaluation: Optional[Dict[str, Any]] = None,
        self_score: Optional[float] = None,
        output_summary: Optional[str] = None,
        notes: Optional[str] = None,
        advance_workflow: bool = True,
    ) -> Optional[SprintTask]:
        """
        Complete the current stage for a task.

        Records the agent's metrics and self-evaluation, then
        optionally advances to the next workflow stage.

        Returns:
            The updated SprintTask, or None if not found after update.
        """
        task = self.service.get_task(task_code)
        if not task:
            raise ValueError(f"Task {task_code} not found")

        # Complete the activity with metrics and self-evaluation
        self.service.complete_activity(
            activity_id=activity_id,
            status=status,
            metrics=metrics,
            self_evaluation=self_evaluation,
            self_score=self_score,
            output_summary=output_summary,
            notes=notes,
        )

        # Handle failed or blocked status
        if status == "failed":
            self.service.update_task_status(task_code, TaskStatus.FAILED.value)
            log.warning(
                "Task stage failed",
                task_code=task_code,
                stage=task.workflow_stage,
            )
            return self.service.get_task(task_code)

        if status == "blocked":
            self.service.update_task_status(task_code, TaskStatus.BLOCKED.value)
            log.warning(
                "Task stage blocked",
                task_code=task_code,
                stage=task.workflow_stage,
            )
            return self.service.get_task(task_code)

        # Advance to next stage if enabled
        if advance_workflow and self.workflow.auto_advance:
            current_stage = WorkflowStage(task.workflow_stage)
            next_stage = self.get_next_stage(current_stage)

            if next_stage:
                # Update to next stage
                next_agent = self.workflow.stage_agents.get(next_stage)

                if next_stage == WorkflowStage.DONE:
                    # Task is complete
                    self.service.update_task_status(
                        task_code,
                        TaskStatus.COMPLETED.value,
                        workflow_stage=next_stage.value,
                    )
                    log.info(
                        "Task completed",
                        task_code=task_code,
                    )
                else:
                    # Move to next stage
                    task.workflow_stage = next_stage.value
                    task.assigned_agent_code = next_agent
                    task.status = TaskStatus.PENDING.value
                    task.next_agent_code = next_agent
                    self.db.commit()

                    log.info(
                        "Task advanced to next stage",
                        task_code=task_code,
                        new_stage=next_stage.value,
                        next_agent=next_agent,
                    )

        return self.service.get_task(task_code)

    def get_tasks_for_agent(
        self,
        agent_code: str,
        sprint_code: Optional[str] = None,
    ) -> List[SprintTask]:
        """Get all tasks waiting for a specific agent."""
        # Find stages where this agent is assigned
        agent_stages = [stage.value for stage, agent in self.workflow.stage_agents.items() if agent == agent_code]

        if not agent_stages:
            return []

        from sqlalchemy import select

        query = select(SprintTask).where(
            SprintTask.workflow_stage.in_(agent_stages),
            SprintTask.status.in_([TaskStatus.PENDING.value, TaskStatus.IN_PROGRESS.value]),
        )

        if sprint_code:
            sprint = self.service.get_sprint(sprint_code)
            if sprint:
                query = query.where(SprintTask.sprint_id == sprint.sprint_id)

        return list(self.db.execute(query).scalars())

    def get_workflow_summary(self, sprint_code: str) -> Dict[str, Any]:
        """Get a summary of workflow status for a sprint."""
        tasks = self.service.get_tasks_for_sprint(sprint_code)

        by_stage: Dict[str, int] = {}
        by_status: Dict[str, int] = {}
        by_agent: Dict[str, int] = {}

        for task in tasks:
            # By stage
            stage = task.workflow_stage or "unknown"
            by_stage[stage] = by_stage.get(stage, 0) + 1

            # By status
            status = task.status or "unknown"
            by_status[status] = by_status.get(status, 0) + 1

            # By agent
            agent = task.assigned_agent_code or "unassigned"
            by_agent[agent] = by_agent.get(agent, 0) + 1

        return {
            "total_tasks": len(tasks),
            "by_stage": by_stage,
            "by_status": by_status,
            "by_agent": by_agent,
        }


class AgentSelfEvaluation:
    """
    Standard self-evaluation structure for agents.

    Agents should fill this out when completing tasks.
    """

    @staticmethod
    def create(
        understanding: float,
        confidence: float,
        quality: float,
        completeness: float,
        concerns: Optional[List[str]] = None,
        recommendations: Optional[List[str]] = None,
        blockers: Optional[List[str]] = None,
        files_touched: Optional[List[str]] = None,
        tests_added: Optional[List[str]] = None,
        time_estimate_accuracy: Optional[float] = None,
    ) -> Dict[str, Any]:
        """
        Create a standardized self-evaluation.

        Args:
            understanding: 0.0-1.0 how well the agent understood the task
            confidence: 0.0-1.0 how confident in the solution
            quality: 0.0-1.0 self-assessed quality of work
            completeness: 0.0-1.0 how complete is the implementation
            concerns: List of concerns or risks
            recommendations: Suggestions for next agent/stage
            blockers: Any blockers encountered
            files_touched: Files modified
            tests_added: Tests written
            time_estimate_accuracy: How accurate was the time estimate

        Returns:
            Structured self-evaluation dict
        """
        return {
            "scores": {
                "understanding": understanding,
                "confidence": confidence,
                "quality": quality,
                "completeness": completeness,
            },
            "overall_score": (understanding + confidence + quality + completeness) / 4,
            "concerns": concerns or [],
            "recommendations": recommendations or [],
            "blockers": blockers or [],
            "artifacts": {
                "files_touched": files_touched or [],
                "tests_added": tests_added or [],
            },
            "meta": {
                "time_estimate_accuracy": time_estimate_accuracy,
                "evaluated_at": datetime.utcnow().isoformat(),
            },
        }


# Agent prompt templates for self-evaluation
AGENT_EVALUATION_PROMPT = """
## Self-Evaluation Required

Before completing this task, you MUST provide a self-evaluation by calling the SDLC service.

Evaluate yourself on:
1. **Understanding** (0.0-1.0): How well did you understand the task requirements?
2. **Confidence** (0.0-1.0): How confident are you in your solution?
3. **Quality** (0.0-1.0): Rate the quality of your work
4. **Completeness** (0.0-1.0): How complete is the implementation?

Also provide:
- Any concerns or risks
- Recommendations for the next stage (testing/review)
- Blockers encountered
- List of files modified
- Tests added (if applicable)

Your self-evaluation will be recorded in the SDLC database for sprint tracking.
"""
