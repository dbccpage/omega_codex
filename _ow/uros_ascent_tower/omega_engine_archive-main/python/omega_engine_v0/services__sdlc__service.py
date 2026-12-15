"""
--- yaml
title: service
file_name: service.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/service.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
SDLC Service - Task management and agent coordination

Provides:
- Sprint and task CRUD operations
- Task assignment to agents
- Activity logging and scoring
- Performance aggregation

Database: sdlc database with agents/sprints schemas
"""

import uuid
from datetime import datetime
from decimal import Decimal
from typing import Any, Dict, List, Optional

from sqlalchemy import func, select, update
from sqlalchemy.orm import Session

from anomalon_kernel.application.agents.agents.models import Agent
from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger
from anomalon_kernel.application.services.sprints.models import (
    AgentActivity,
    AgentPerformanceAggregate,
    DefectRegister,
    Escalation,
    Sprint,
    SprintTask,
)

log = get_logger(__name__)


class SDLCService:
    """Service for managing SDLC operations."""

    def __init__(self, db: Session):
        self.db = db

    # =========================================================================
    # AGENT OPERATIONS
    # =========================================================================

    def get_agent(self, agent_slug: str) -> Optional[Agent]:
        """Get agent by slug (uses agent_name as identifier)."""
        return self.db.execute(select(Agent).where(Agent.agent_name == agent_slug)).scalar_one_or_none()

    def get_all_agents(self) -> List[Agent]:
        """Get all agents."""
        return list(self.db.execute(select(Agent)).scalars())

    def get_or_create_agent(
        self,
        agent_slug: str,
        agent_name: str,
    ) -> Agent:
        """Get existing agent or create new one.

        Args:
            agent_slug: Unique identifier for the agent
            agent_name: Display name for the agent

        Returns:
            The existing or newly created Agent
        """
        agent = self.get_agent(agent_slug)
        if agent:
            return agent

        # Create new agent with generated UUID
        # agent_slug is used as agent_name for identification
        agent = Agent(
            agent_id=uuid.uuid4(),
            agent_name=agent_slug,  # Use slug as the name identifier
        )
        self.db.add(agent)
        self.db.commit()
        self.db.refresh(agent)
        log.info("Agent created", agent_name=agent_slug)
        return agent

    # =========================================================================
    # SPRINT OPERATIONS
    # =========================================================================

    def create_sprint(
        self,
        sprint_code: str,
        sprint_name: str,
        goal: Optional[str] = None,
        start_date: Optional[datetime] = None,
        end_date: Optional[datetime] = None,
    ) -> Sprint:
        """Create a new sprint."""
        sprint = Sprint(
            sprint_code=sprint_code,
            sprint_name=sprint_name,
            goal=goal,
            start_date=start_date,
            end_date=end_date,
            status="planned",
        )
        self.db.add(sprint)
        self.db.commit()
        self.db.refresh(sprint)
        log.info(
            "Sprint created",
            sprint_code=sprint_code,
            sprint_name=sprint_name,
        )
        return sprint

    def get_sprint(self, sprint_code: str) -> Optional[Sprint]:
        """Get sprint by code."""
        return self.db.execute(select(Sprint).where(Sprint.sprint_code == sprint_code)).scalar_one_or_none()

    def get_active_sprint(self) -> Optional[Sprint]:
        """Get the currently active sprint."""
        return self.db.execute(select(Sprint).where(Sprint.status == "active")).scalar_one_or_none()

    def list_sprints(self, status: Optional[str] = None) -> List[Sprint]:
        """List all sprints, optionally filtered by status."""
        query = select(Sprint).order_by(Sprint.created_at.desc())
        if status:
            query = query.where(Sprint.status == status)
        return list(self.db.execute(query).scalars())

    def activate_sprint(self, sprint_code: str) -> Optional[Sprint]:
        """Activate a sprint (only one can be active)."""
        # Deactivate any currently active sprint
        self.db.execute(update(Sprint).where(Sprint.status == "active").values(status="completed"))

        # Activate the requested sprint
        sprint = self.get_sprint(sprint_code)
        if sprint:
            sprint.status = "active"
            sprint.start_date = sprint.start_date or datetime.utcnow().date()
            self.db.commit()
            log.info("Sprint activated", sprint_code=sprint_code)

        return sprint

    # =========================================================================
    # TASK OPERATIONS
    # =========================================================================

    def create_task(
        self,
        sprint_code: str,
        task_code: str,
        title: str,
        priority: str = "P1",
        points: int = 1,
        acceptance_criteria: Optional[Dict] = None,
        files_affected: Optional[List[str]] = None,
        dependencies: Optional[List[str]] = None,
    ) -> SprintTask:
        """Create a new task in a sprint."""
        sprint = self.get_sprint(sprint_code)
        if not sprint:
            raise ValueError(f"Sprint {sprint_code} not found")

        task = SprintTask(
            sprint_id=sprint.sprint_id,
            task_code=task_code,
            title=title,
            priority=priority,
            points=points,
            status="pending",
            workflow_stage="development",
            acceptance_criteria=acceptance_criteria,
            files_affected=files_affected,
            dependencies=dependencies,
        )
        self.db.add(task)

        # Update sprint total points
        sprint.total_points = (sprint.total_points or 0) + points

        self.db.commit()
        self.db.refresh(task)
        log.info(
            "Task created",
            task_code=task_code,
            sprint_code=sprint_code,
            priority=priority,
        )
        return task

    def get_task(self, task_code: str) -> Optional[SprintTask]:
        """Get task by code."""
        return self.db.execute(select(SprintTask).where(SprintTask.task_code == task_code)).scalar_one_or_none()

    def get_tasks_for_sprint(
        self,
        sprint_code: str,
        status: Optional[str] = None,
        workflow_stage: Optional[str] = None,
    ) -> List[SprintTask]:
        """Get all tasks for a sprint with optional filtering."""
        sprint = self.get_sprint(sprint_code)
        if not sprint:
            return []

        query = select(SprintTask).where(SprintTask.sprint_id == sprint.sprint_id)

        if status:
            query = query.where(SprintTask.status == status)
        if workflow_stage:
            query = query.where(SprintTask.workflow_stage == workflow_stage)

        return list(self.db.execute(query).scalars())

    def assign_task(self, task_code: str, agent_code: str) -> SprintTask:
        """Assign a task to an agent."""
        task = self.get_task(task_code)
        agent = self.get_agent(agent_code)

        if not task:
            raise ValueError(f"Task {task_code} not found")
        if not agent:
            raise ValueError(f"Agent {agent_code} not found")

        # Note: owner_agent_id (int) doesn't match Agent.agent_id (UUID)
        # Use assigned_agent_code for agent tracking instead
        task.assigned_agent_code = agent_code
        task.status = "in_progress"
        task.updated_at = datetime.utcnow()

        self.db.commit()
        log.info(
            "Task assigned",
            task_code=task_code,
            agent_code=agent_code,
        )
        return task

    def update_task_status(
        self,
        task_code: str,
        status: str,
        workflow_stage: Optional[str] = None,
    ) -> SprintTask:
        """Update task status and workflow stage."""
        task = self.get_task(task_code)
        if not task:
            raise ValueError(f"Task {task_code} not found")

        task.status = status
        if workflow_stage:
            task.workflow_stage = workflow_stage
        task.updated_at = datetime.utcnow()

        if status == "completed":
            task.completed_at = datetime.utcnow()
            # Update sprint completed points
            if task.sprint:
                task.sprint.completed_points = (task.sprint.completed_points or 0) + task.points

        self.db.commit()
        log.info(
            "Task status updated",
            task_code=task_code,
            status=status,
            workflow_stage=workflow_stage,
        )
        return task

    # =========================================================================
    # AGENT ACTIVITY / SCORING
    # =========================================================================

    def start_activity(
        self,
        agent_code: str,
        task_code: Optional[str] = None,
        sprint_code: Optional[str] = None,
    ) -> AgentActivity:
        """Start tracking an agent's activity on a task."""
        agent = self.get_agent(agent_code)
        if not agent:
            raise ValueError(f"Agent {agent_code} not found")

        task = self.get_task(task_code) if task_code else None
        sprint = self.get_sprint(sprint_code) if sprint_code else None

        # If task provided but no sprint, get sprint from task
        if task and not sprint:
            sprint = task.sprint

        activity = AgentActivity(
            agent_id=agent.agent_id,
            task_id=task.task_id if task else None,
            sprint_id=sprint.sprint_id if sprint else None,
            started_at=datetime.utcnow(),
            status="running",
        )
        self.db.add(activity)
        self.db.commit()
        self.db.refresh(activity)

        log.info(
            "Agent activity started",
            activity_id=activity.activity_id,
            agent_code=agent_code,
            task_code=task_code,
        )
        return activity

    def complete_activity(
        self,
        activity_id: int,
        status: str = "complete",
        metrics: Optional[Dict[str, Any]] = None,
        self_evaluation: Optional[Dict[str, Any]] = None,
        self_score: Optional[float] = None,
        output_summary: Optional[str] = None,
        notes: Optional[str] = None,
    ) -> AgentActivity:
        """Complete an agent's activity with metrics and self-evaluation."""
        activity = self.db.get(AgentActivity, activity_id)
        if not activity:
            raise ValueError(f"Activity {activity_id} not found")

        activity.completed_at = datetime.utcnow()
        activity.status = status

        # Calculate duration
        duration = activity.completed_at - activity.started_at
        activity.duration_minutes = int(duration.total_seconds() / 60)

        # Store self-evaluation
        if self_evaluation:
            activity.self_evaluation = self_evaluation
        if self_score is not None:
            activity.self_score = Decimal(str(self_score))
        if output_summary:
            activity.output_summary = output_summary
        if notes:
            activity.notes = notes

        # Store metrics
        if metrics:
            activity.raw_metrics = metrics

            # Extract known metrics
            activity.files_modified = metrics.get("files_modified", 0)
            activity.lines_changed = metrics.get("lines_changed", 0)
            activity.tests_written = metrics.get("tests_written", 0)
            activity.tests_passed = metrics.get("tests_passed", 0)
            activity.lint_errors_before = metrics.get("lint_errors_before", 0)
            activity.lint_errors_after = metrics.get("lint_errors_after", 0)
            activity.security_findings = metrics.get("security_findings", 0)
            activity.defects_introduced = metrics.get("defects_introduced", 0)
            activity.defects_fixed = metrics.get("defects_fixed", 0)
            activity.blockers_encountered = metrics.get("blockers_encountered", 0)
            activity.escalations_made = metrics.get("escalations_made", 0)
            activity.self_check_passed = metrics.get("self_check_passed")

            # Confidence scores
            if "task_understanding" in metrics:
                activity.task_understanding = Decimal(str(metrics["task_understanding"]))
            if "solution_confidence" in metrics:
                activity.solution_confidence = Decimal(str(metrics["solution_confidence"]))
            if "test_coverage_estimate" in metrics:
                activity.test_coverage_estimate = Decimal(str(metrics["test_coverage_estimate"]))

        self.db.commit()
        log.info(
            "Agent activity completed",
            activity_id=activity_id,
            status=status,
            duration_minutes=activity.duration_minutes,
            self_score=float(self_score) if self_score else None,
        )
        return activity

    def get_agent_activities(
        self,
        agent_code: Optional[str] = None,
        sprint_code: Optional[str] = None,
        task_code: Optional[str] = None,
        status: Optional[str] = None,
        limit: int = 50,
    ) -> List[AgentActivity]:
        """Get agent activities with optional filtering."""
        query = select(AgentActivity)

        if agent_code:
            agent = self.get_agent(agent_code)
            if agent:
                query = query.where(AgentActivity.agent_id == agent.agent_id)
        if sprint_code:
            sprint = self.get_sprint(sprint_code)
            if sprint:
                query = query.where(AgentActivity.sprint_id == sprint.sprint_id)
        if task_code:
            task = self.get_task(task_code)
            if task:
                query = query.where(AgentActivity.task_id == task.task_id)
        if status:
            query = query.where(AgentActivity.status == status)

        query = query.order_by(AgentActivity.started_at.desc()).limit(limit)

        return list(self.db.execute(query).scalars())

    def get_activity(self, activity_id: int) -> Optional[AgentActivity]:
        """Get activity by ID."""
        return self.db.get(AgentActivity, activity_id)

    def get_task_activities(self, task_code: str) -> List[AgentActivity]:
        """Get all activities for a task."""
        task = self.get_task(task_code)
        if not task:
            return []
        return list(
            self.db.execute(
                select(AgentActivity)
                .where(AgentActivity.task_id == task.task_id)
                .order_by(AgentActivity.started_at.desc())
            ).scalars()
        )

    # =========================================================================
    # PERFORMANCE AGGREGATION
    # =========================================================================

    def calculate_agent_performance(
        self,
        agent_code: str,
        sprint_code: Optional[str] = None,
    ) -> AgentPerformanceAggregate:
        """Calculate and store aggregate performance for an agent."""
        agent = self.get_agent(agent_code)
        if not agent:
            raise ValueError(f"Agent {agent_code} not found")

        sprint = self.get_sprint(sprint_code) if sprint_code else None

        # Query for aggregate metrics
        query = select(
            func.count(AgentActivity.activity_id).label("total"),
            func.count(AgentActivity.activity_id).filter(AgentActivity.status == "complete").label("completed"),
            func.count(AgentActivity.activity_id).filter(AgentActivity.status == "failed").label("failed"),
            func.count(AgentActivity.activity_id).filter(AgentActivity.status == "blocked").label("blocked"),
            func.avg(AgentActivity.duration_minutes).label("avg_duration"),
            func.sum(AgentActivity.defects_introduced).label("defects_introduced"),
            func.sum(AgentActivity.defects_fixed).label("defects_fixed"),
            func.sum(AgentActivity.tests_written).label("tests_written"),
        ).where(AgentActivity.agent_id == agent.agent_id)

        if sprint:
            query = query.where(AgentActivity.sprint_id == sprint.sprint_id)

        result = self.db.execute(query).one()

        # Calculate failure probability using Bayesian estimation
        total = result.total or 0
        failed = result.failed or 0
        prior = Decimal("0.1")  # Default 10% failure prior

        if total > 0:
            posterior = Decimal(str(failed / total))
            # Simple Bayesian update with prior
            posterior = (prior + posterior) / 2
        else:
            posterior = prior

        # Check if aggregate exists
        existing = self.db.execute(
            select(AgentPerformanceAggregate).where(
                AgentPerformanceAggregate.agent_id == agent.agent_id,
                AgentPerformanceAggregate.sprint_id == (sprint.sprint_id if sprint else None),
            )
        ).scalar_one_or_none()

        if existing:
            aggregate = existing
        else:
            aggregate = AgentPerformanceAggregate(
                agent_id=agent.agent_id,
                sprint_id=sprint.sprint_id if sprint else None,
            )
            self.db.add(aggregate)

        aggregate.total_tasks = result.total or 0
        aggregate.completed_tasks = result.completed or 0
        aggregate.failed_tasks = result.failed or 0
        aggregate.blocked_tasks = result.blocked or 0
        aggregate.avg_duration_minutes = result.avg_duration
        aggregate.total_defects_introduced = result.defects_introduced or 0
        aggregate.total_defects_fixed = result.defects_fixed or 0
        aggregate.total_tests_written = result.tests_written or 0
        aggregate.prior_failure_prob = prior
        aggregate.posterior_failure_prob = posterior
        aggregate.calculated_at = datetime.utcnow()

        # Determine recommended intervention
        if posterior > Decimal("0.3"):
            aggregate.recommended_intervention = "supervision_required"
        elif posterior > Decimal("0.2"):
            aggregate.recommended_intervention = "additional_review"
        else:
            aggregate.recommended_intervention = "none"

        self.db.commit()
        self.db.refresh(aggregate)

        log.info(
            "Agent performance calculated",
            agent_code=agent_code,
            sprint_code=sprint_code,
            total_tasks=aggregate.total_tasks,
            failure_prob=float(posterior),
        )
        return aggregate

    # =========================================================================
    # DEFECT TRACKING
    # =========================================================================

    def register_defect(
        self,
        sprint_code: str,
        title: str,
        severity: str,
        task_code: Optional[str] = None,
        introduced_by: Optional[str] = None,
        found_by: Optional[str] = None,
        category: Optional[str] = None,
        description: Optional[str] = None,
    ) -> DefectRegister:
        """Register a new defect."""
        sprint = self.get_sprint(sprint_code)
        if not sprint:
            raise ValueError(f"Sprint {sprint_code} not found")

        task = self.get_task(task_code) if task_code else None
        introduced_agent = self.get_agent(introduced_by) if introduced_by else None
        found_agent = self.get_agent(found_by) if found_by else None

        defect = DefectRegister(
            sprint_id=sprint.sprint_id,
            task_id=task.task_id if task else None,
            introduced_by_agent_id=introduced_agent.agent_id if introduced_agent else None,
            found_by_agent_id=found_agent.agent_id if found_agent else None,
            severity=severity,
            category=category,
            title=title,
            description=description,
        )
        self.db.add(defect)
        self.db.commit()
        self.db.refresh(defect)

        log.info(
            "Defect registered",
            defect_id=defect.defect_id,
            severity=severity,
            title=title,
        )
        return defect

    # Alias for API compatibility
    create_defect = register_defect

    # =========================================================================
    # ESCALATION TRACKING
    # =========================================================================

    def create_escalation(
        self,
        escalated_by: str,
        escalated_to: str,
        reason: str,
        description: Optional[str] = None,
        sprint_code: Optional[str] = None,
        task_code: Optional[str] = None,
        defect_id: Optional[int] = None,
    ) -> Escalation:
        """Create an escalation."""
        by_agent = self.get_agent(escalated_by)
        to_agent = self.get_agent(escalated_to)

        if not by_agent:
            raise ValueError(f"Agent {escalated_by} not found")
        if not to_agent:
            raise ValueError(f"Agent {escalated_to} not found")

        sprint = self.get_sprint(sprint_code) if sprint_code else None
        task = self.get_task(task_code) if task_code else None

        escalation = Escalation(
            sprint_id=sprint.sprint_id if sprint else None,
            task_id=task.task_id if task else None,
            defect_id=defect_id,
            escalated_by_agent_id=by_agent.agent_id,
            escalated_to_agent_id=to_agent.agent_id,
            reason=reason,
            description=description,
        )
        self.db.add(escalation)
        self.db.commit()
        self.db.refresh(escalation)

        log.info(
            "Escalation created",
            escalation_id=escalation.escalation_id,
            reason=reason,
            from_agent=escalated_by,
            to_agent=escalated_to,
        )
        return escalation
