"""
SDLC API Router - Sprint orchestration and agent management endpoints.

Provides endpoints for sprint management, task workflow, and agent performance.
"""

from datetime import datetime
from typing import Any, Dict, List, Optional

from fastapi import APIRouter, Depends, HTTPException, status
from pydantic import BaseModel, Field
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.database import get_sdlc_session
from backend.logging_config import get_logger
from anomalon_kernel.application.services.sdlc import SDLCService, WorkflowOrchestrator
from anomalon_kernel.application.services.sdlc.workflow import (
    DEFAULT_WORKFLOW,
    HOTFIX_WORKFLOW,
    SECURITY_WORKFLOW,
    AgentSelfEvaluation,
)

log = get_logger(__name__)
router = APIRouter(prefix="/api/sdlc", tags=["sdlc"])

# Workflow type mapping
WORKFLOWS = {"default": DEFAULT_WORKFLOW, "hotfix": HOTFIX_WORKFLOW, "security": SECURITY_WORKFLOW}


def _parse_date(date_str: Optional[str]) -> Optional[datetime]:
    """Parse YYYY-MM-DD string to datetime, returns None if invalid."""
    if not date_str:
        return None
    try:
        return datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return None


# ============================================================================
# Request/Response Models
# ============================================================================


class SprintCreate(BaseModel):
    """Create a new sprint."""

    sprint_code: str = Field(..., description="Unique sprint identifier (e.g., SPRINT-001)")
    sprint_name: str = Field(..., description="Sprint name/title")
    goal: Optional[str] = Field(None, description="Sprint goal")
    start_date: Optional[str] = Field(None, description="Start date (YYYY-MM-DD)")
    end_date: Optional[str] = Field(None, description="End date (YYYY-MM-DD)")


class TaskCreate(BaseModel):
    """Create a new task in a sprint."""

    sprint_code: str = Field(..., description="Sprint to add task to")
    task_code: str = Field(..., description="Unique task identifier (e.g., S1-001)")
    title: str = Field(..., description="Task title")
    priority: str = Field("P1", description="Priority: P0, P1, P2")
    points: int = Field(1, description="Story points")
    acceptance_criteria: Optional[List[str]] = Field(None, description="Acceptance criteria")
    files_affected: Optional[List[str]] = Field(None, description="Files this task affects")
    dependencies: Optional[List[str]] = Field(None, description="Task dependencies")


class TaskAssign(BaseModel):
    """Assign a task to an agent."""

    agent_code: str = Field(..., description="Agent to assign (developer, tester, reviewer)")


class TaskStart(BaseModel):
    """Start working on a task."""

    agent_code: Optional[str] = Field(None, description="Agent starting work (uses workflow default if not provided)")


class StageComplete(BaseModel):
    """Complete the current workflow stage for a task."""

    activity_id: int = Field(..., description="Activity ID from start_task")
    status: str = Field("complete", description="Status: complete, blocked, failed")
    metrics: Optional[Dict[str, Any]] = Field(None, description="Work metrics (files_modified, tests_written, etc.)")
    self_evaluation: Optional[Dict[str, Any]] = Field(None, description="Agent self-evaluation")
    self_score: Optional[float] = Field(None, ge=0.0, le=1.0, description="Overall self-score (0.0-1.0)")
    output_summary: Optional[str] = Field(None, description="Summary of work done")
    notes: Optional[str] = Field(None, description="Additional notes")
    advance_workflow: bool = Field(True, description="Advance to next workflow stage")


class SelfEvaluationCreate(BaseModel):
    """Create a standardized self-evaluation."""

    understanding: float = Field(..., ge=0.0, le=1.0, description="How well understood the task")
    confidence: float = Field(..., ge=0.0, le=1.0, description="Confidence in solution")
    quality: float = Field(..., ge=0.0, le=1.0, description="Quality of work")
    completeness: float = Field(..., ge=0.0, le=1.0, description="How complete the implementation")
    concerns: Optional[List[str]] = Field(None, description="Concerns or risks")
    recommendations: Optional[List[str]] = Field(None, description="Suggestions for next stage")
    blockers: Optional[List[str]] = Field(None, description="Blockers encountered")
    files_touched: Optional[List[str]] = Field(None, description="Files modified")
    tests_added: Optional[List[str]] = Field(None, description="Tests written")


class AgentCreate(BaseModel):
    """Create a new agent definition."""

    agent_slug: str = Field(..., description="Unique agent identifier (slug)")
    agent_name: str = Field(..., description="Display name")


class DefectCreate(BaseModel):
    """Create a defect record."""

    sprint_code: str = Field(..., description="Sprint the defect belongs to")
    task_code: Optional[str] = Field(None, description="Task the defect relates to")
    severity: str = Field(..., description="CRITICAL, HIGH, MEDIUM, LOW")
    category: Optional[str] = Field(None, description="security, stability, performance, governance")
    title: str = Field(..., description="Defect title")
    description: Optional[str] = Field(None, description="Defect description")
    introduced_by: Optional[str] = Field(None, description="Agent code that introduced it")
    found_by: Optional[str] = Field(None, description="Agent code that found it")


class EscalationCreate(BaseModel):
    """Create an escalation."""

    sprint_code: Optional[str] = Field(None, description="Sprint context")
    task_code: Optional[str] = Field(None, description="Task being escalated")
    escalated_by: str = Field(..., description="Agent escalating")
    escalated_to: str = Field(..., description="Agent receiving escalation")
    reason: str = Field(..., description="blocker, security_finding, agent_refusal, pattern_of_issues")
    description: Optional[str] = Field(None, description="Details")


# ============================================================================
# Sprint Endpoints
# ============================================================================


@router.post("/sprints", status_code=status.HTTP_201_CREATED)
def create_sprint(data: SprintCreate, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Create a new sprint."""
    service = SDLCService(db)
    sprint = service.create_sprint(
        sprint_code=data.sprint_code,
        sprint_name=data.sprint_name,
        goal=data.goal,
        start_date=_parse_date(data.start_date),
        end_date=_parse_date(data.end_date),
    )
    log.info("Sprint created", sprint_code=sprint.sprint_code)
    return {
        "sprint_id": sprint.sprint_id,
        "sprint_code": sprint.sprint_code,
        "sprint_name": sprint.sprint_name,
        "status": sprint.status,
        "goal": sprint.goal,
    }


@router.get("/sprints/{sprint_code}")
def get_sprint(sprint_code: str, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Get sprint details with task summary."""
    service, orchestrator = SDLCService(db), WorkflowOrchestrator(db)
    sprint = service.get_sprint(sprint_code)
    if not sprint:
        raise HTTPException(status_code=404, detail=f"Sprint {sprint_code} not found")
    return {
        "sprint_id": sprint.sprint_id,
        "sprint_code": sprint.sprint_code,
        "sprint_name": sprint.sprint_name,
        "status": sprint.status,
        "goal": sprint.goal,
        "total_points": sprint.total_points,
        "completed_points": sprint.completed_points,
        "workflow_summary": orchestrator.get_workflow_summary(sprint_code),
        "start_date": str(sprint.start_date) if sprint.start_date else None,
        "end_date": str(sprint.end_date) if sprint.end_date else None,
    }


@router.post("/sprints/{sprint_code}/activate")
def activate_sprint(sprint_code: str, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Activate a sprint (set status to active)."""
    sprint = SDLCService(db).activate_sprint(sprint_code)
    if not sprint:
        raise HTTPException(status_code=404, detail=f"Sprint {sprint_code} not found")
    log.info("Sprint activated", sprint_code=sprint_code)
    return {"sprint_code": sprint.sprint_code, "status": sprint.status}


@router.get("/sprints")
def list_sprints(status: Optional[str] = None, db: Session = Depends(get_sdlc_session)) -> List[Dict[str, Any]]:
    """List all sprints, optionally filtered by status."""
    return [
        {
            "sprint_id": s.sprint_id,
            "sprint_code": s.sprint_code,
            "sprint_name": s.sprint_name,
            "status": s.status,
            "total_points": s.total_points,
            "completed_points": s.completed_points,
        }
        for s in SDLCService(db).list_sprints(status=status)
    ]


# === Task Endpoints ===


@router.post("/tasks", status_code=status.HTTP_201_CREATED)
def create_task(data: TaskCreate, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Create a new task in a sprint."""
    service = SDLCService(db)
    ac_dict = {f"AC{i + 1}": ac for i, ac in enumerate(data.acceptance_criteria)} if data.acceptance_criteria else None
    task = service.create_task(
        sprint_code=data.sprint_code,
        task_code=data.task_code,
        title=data.title,
        priority=data.priority,
        points=data.points,
        acceptance_criteria=ac_dict,
        files_affected=data.files_affected,
        dependencies=data.dependencies,
    )
    log.info("Task created", task_code=task.task_code, sprint_code=data.sprint_code)
    return {
        "task_id": task.task_id,
        "task_code": task.task_code,
        "title": task.title,
        "status": task.status,
        "workflow_stage": task.workflow_stage,
        "sprint_id": task.sprint_id,
    }


@router.get("/tasks/{task_code}")
def get_task(task_code: str, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Get task details."""
    task = SDLCService(db).get_task(task_code)
    if not task:
        raise HTTPException(status_code=404, detail=f"Task {task_code} not found")
    return {
        "task_id": task.task_id,
        "task_code": task.task_code,
        "title": task.title,
        "priority": task.priority,
        "points": task.points,
        "status": task.status,
        "workflow_stage": task.workflow_stage,
        "assigned_agent_code": task.assigned_agent_code,
        "next_agent_code": task.next_agent_code,
        "acceptance_criteria": task.acceptance_criteria,
        "files_affected": task.files_affected,
        "dependencies": task.dependencies,
        "created_at": task.created_at.isoformat() if task.created_at else None,
        "completed_at": task.completed_at.isoformat() if task.completed_at else None,
    }


@router.post("/tasks/{task_code}/assign")
def assign_task(task_code: str, data: TaskAssign, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Assign a task to an agent."""
    task = SDLCService(db).assign_task(task_code, data.agent_code)
    if not task:
        raise HTTPException(status_code=404, detail=f"Task {task_code} not found")
    log.info("Task assigned", task_code=task_code, agent_code=data.agent_code)
    return {"task_code": task.task_code, "assigned_agent_code": task.assigned_agent_code, "status": task.status}


@router.post("/tasks/{task_code}/start")
def start_task(
    task_code: str,
    data: TaskStart,
    workflow_type: str = "default",
    db: Session = Depends(get_sdlc_session),
) -> Dict[str, Any]:
    """Start working on a task. Returns activity_id for completing the stage."""
    orchestrator = WorkflowOrchestrator(db, workflow=WORKFLOWS.get(workflow_type, DEFAULT_WORKFLOW))
    try:
        activity = orchestrator.start_task(task_code, agent_code=data.agent_code)
    except ValueError as e:
        raise HTTPException(status_code=400, detail=str(e)) from e
    log.info("Task started", task_code=task_code, activity_id=activity.activity_id, agent_code=data.agent_code)
    return {
        "task_code": task_code,
        "activity_id": activity.activity_id,
        "agent_id": activity.agent_id,
        "started_at": activity.started_at.isoformat() if activity.started_at else None,
        "status": activity.status,
    }


@router.post("/tasks/{task_code}/complete")
def complete_stage(
    task_code: str,
    data: StageComplete,
    workflow_type: str = "default",
    db: Session = Depends(get_sdlc_session),
) -> Dict[str, Any]:
    """Complete the current workflow stage. Records metrics and advances to next stage."""
    orchestrator = WorkflowOrchestrator(db, workflow=WORKFLOWS.get(workflow_type, DEFAULT_WORKFLOW))
    try:
        task = orchestrator.complete_stage(
            task_code=task_code,
            activity_id=data.activity_id,
            status=data.status,
            metrics=data.metrics,
            self_evaluation=data.self_evaluation,
            self_score=data.self_score,
            output_summary=data.output_summary,
            notes=data.notes,
            advance_workflow=data.advance_workflow,
        )
    except ValueError as e:
        raise HTTPException(status_code=400, detail=str(e)) from e
    if task is None:
        raise HTTPException(status_code=404, detail=f"Task {task_code} not found after stage completion")
    log.info("Stage completed", task_code=task_code, new_stage=task.workflow_stage, new_status=task.status)
    return {
        "task_code": task.task_code,
        "status": task.status,
        "workflow_stage": task.workflow_stage,
        "assigned_agent_code": task.assigned_agent_code,
        "next_agent_code": task.next_agent_code,
        "completed": task.status == "completed",
    }


@router.get("/sprints/{sprint_code}/tasks")
def get_sprint_tasks(
    sprint_code: str, status: Optional[str] = None, db: Session = Depends(get_sdlc_session)
) -> List[Dict[str, Any]]:
    """Get all tasks for a sprint."""
    return [
        {
            "task_id": t.task_id,
            "task_code": t.task_code,
            "title": t.title,
            "priority": t.priority,
            "status": t.status,
            "workflow_stage": t.workflow_stage,
            "assigned_agent_code": t.assigned_agent_code,
            "points": t.points,
        }
        for t in SDLCService(db).get_tasks_for_sprint(sprint_code, status=status)
    ]


# === Agent Endpoints ===


@router.post("/agents", status_code=status.HTTP_201_CREATED)
def create_agent(data: AgentCreate, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Create or update an agent definition."""
    agent = SDLCService(db).get_or_create_agent(
        agent_slug=data.agent_slug,
        agent_name=data.agent_name,
    )
    log.info("Agent created/updated", agent_name=agent.agent_name)
    return {
        "agent_id": str(agent.agent_id),
        "agent_slug": agent.agent_name,  # agent_name serves as slug
        "agent_name": agent.agent_name,
    }


@router.get("/agents/{agent_code}/tasks")
def get_agent_tasks(
    agent_code: str, sprint_code: Optional[str] = None, db: Session = Depends(get_sdlc_session)
) -> List[Dict[str, Any]]:
    """Get tasks waiting for a specific agent."""
    return [
        {
            "task_id": t.task_id,
            "task_code": t.task_code,
            "title": t.title,
            "priority": t.priority,
            "status": t.status,
            "workflow_stage": t.workflow_stage,
        }
        for t in WorkflowOrchestrator(db).get_tasks_for_agent(agent_code, sprint_code=sprint_code)
    ]


@router.get("/agents/{agent_code}/performance")
def get_agent_performance(
    agent_code: str, sprint_code: Optional[str] = None, db: Session = Depends(get_sdlc_session)
) -> Dict[str, Any]:
    """Get performance metrics for an agent."""
    p = SDLCService(db).calculate_agent_performance(agent_code, sprint_code=sprint_code)
    if not p:
        raise HTTPException(status_code=404, detail=f"No performance data for agent {agent_code}")
    return {
        "agent_code": agent_code,
        "sprint_code": sprint_code,
        "total_tasks": p.total_tasks,
        "completed_tasks": p.completed_tasks,
        "failed_tasks": p.failed_tasks,
        "blocked_tasks": p.blocked_tasks,
        "avg_duration_minutes": float(p.avg_duration_minutes) if p.avg_duration_minutes else None,
        "total_defects_introduced": p.total_defects_introduced,
        "total_defects_fixed": p.total_defects_fixed,
        "prior_failure_prob": float(p.prior_failure_prob) if p.prior_failure_prob else None,
        "posterior_failure_prob": float(p.posterior_failure_prob) if p.posterior_failure_prob else None,
        "recommended_intervention": p.recommended_intervention,
    }


# === Activity Endpoints ===


@router.get("/activities/{activity_id}")
def get_activity(activity_id: int, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Get activity details including metrics and self-evaluation."""
    a = SDLCService(db).get_activity(activity_id)
    if not a:
        raise HTTPException(status_code=404, detail=f"Activity {activity_id} not found")
    return {
        "activity_id": a.activity_id,
        "agent_id": a.agent_id,
        "task_id": a.task_id,
        "status": a.status,
        "started_at": a.started_at.isoformat() if a.started_at else None,
        "completed_at": a.completed_at.isoformat() if a.completed_at else None,
        "duration_minutes": a.duration_minutes,
        "metrics": {
            "files_modified": a.files_modified,
            "lines_changed": a.lines_changed,
            "tests_written": a.tests_written,
            "tests_passed": a.tests_passed,
            "lint_errors_before": a.lint_errors_before,
            "lint_errors_after": a.lint_errors_after,
            "security_findings": a.security_findings,
        },
        "self_evaluation": a.self_evaluation,
        "self_score": float(a.self_score) if a.self_score else None,
        "output_summary": a.output_summary,
        "notes": a.notes,
    }


@router.get("/tasks/{task_code}/activities")
def get_task_activities(task_code: str, db: Session = Depends(get_sdlc_session)) -> List[Dict[str, Any]]:
    """Get all activities for a task (full history)."""
    service = SDLCService(db)

    task = service.get_task(task_code)
    if not task:
        raise HTTPException(status_code=404, detail=f"Task {task_code} not found")

    activities = service.get_task_activities(task_code)

    return [
        {
            "activity_id": a.activity_id,
            "agent_id": a.agent_id,
            "status": a.status,
            "started_at": a.started_at.isoformat() if a.started_at else None,
            "completed_at": a.completed_at.isoformat() if a.completed_at else None,
            "duration_minutes": a.duration_minutes,
            "self_score": float(a.self_score) if a.self_score else None,
            "output_summary": a.output_summary,
        }
        for a in activities
    ]


# ============================================================================
# Defect & Escalation Endpoints
# ============================================================================


@router.post("/defects", status_code=status.HTTP_201_CREATED)
def create_defect(data: DefectCreate, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Record a defect."""
    service = SDLCService(db)

    defect = service.create_defect(
        sprint_code=data.sprint_code,
        task_code=data.task_code,
        severity=data.severity,
        category=data.category,
        title=data.title,
        description=data.description,
        introduced_by=data.introduced_by,
        found_by=data.found_by,
    )

    log.warning("Defect recorded", defect_id=defect.defect_id, severity=data.severity)

    return {
        "defect_id": defect.defect_id,
        "severity": defect.severity,
        "title": defect.title,
        "status": defect.status,
    }


@router.post("/escalations", status_code=status.HTTP_201_CREATED)
def create_escalation(data: EscalationCreate, db: Session = Depends(get_sdlc_session)) -> Dict[str, Any]:
    """Create an escalation."""
    service = SDLCService(db)

    escalation = service.create_escalation(
        sprint_code=data.sprint_code,
        task_code=data.task_code,
        escalated_by=data.escalated_by,
        escalated_to=data.escalated_to,
        reason=data.reason,
        description=data.description,
    )

    log.warning(
        "Escalation created",
        escalation_id=escalation.escalation_id,
        reason=data.reason,
        from_agent=data.escalated_by,
        to_agent=data.escalated_to,
    )

    return {
        "escalation_id": escalation.escalation_id,
        "reason": escalation.reason,
        "status": escalation.status,
        "escalated_by": data.escalated_by,
        "escalated_to": data.escalated_to,
    }


# ============================================================================
# Utility Endpoints
# ============================================================================


@router.post("/self-evaluation/create")
def create_self_evaluation(data: SelfEvaluationCreate) -> Dict[str, Any]:
    """
    Generate a standardized self-evaluation structure.

    Use this to create the self_evaluation payload for complete_stage.
    """
    evaluation = AgentSelfEvaluation.create(
        understanding=data.understanding,
        confidence=data.confidence,
        quality=data.quality,
        completeness=data.completeness,
        concerns=data.concerns,
        recommendations=data.recommendations,
        blockers=data.blockers,
        files_touched=data.files_touched,
        tests_added=data.tests_added,
    )

    return evaluation


@router.get("/workflow/stages")
def get_workflow_stages(workflow_type: str = "default") -> Dict[str, Any]:
    """Get the stages and agent assignments for a workflow type."""
    workflow = WORKFLOWS.get(workflow_type, DEFAULT_WORKFLOW)
    return {
        "workflow_type": workflow_type,
        "stages": [s.value for s in workflow.stages],
        "stage_agents": {s.value: a for s, a in workflow.stage_agents.items()},
        "auto_advance": workflow.auto_advance,
    }


# ============================================================================
# Agent Roster Endpoints
# ============================================================================

# Lazy-loaded roster (file system scan is expensive)
_agent_roster_cache: Optional[Dict[str, Any]] = None


def _get_agent_roster() -> Dict[str, Any]:
    """Get cached agent roster, loading from filesystem if needed."""
    global _agent_roster_cache
    if _agent_roster_cache is None:
        from anomalon_kernel.application.services.sdlc.agent_roster import AgentRosterLoader

        loader = AgentRosterLoader()
        roster = loader.load_full_roster()
        _agent_roster_cache = roster.to_dict()
    return _agent_roster_cache


@router.get("/agents")
def list_agents(
    council: Optional[str] = None,
    specialty: Optional[str] = None,
    max_tier: Optional[int] = None,
    search: Optional[str] = None,
    page: int = 1,
    page_size: int = 50,
) -> Dict[str, Any]:
    """
    List all agents from the Anomalon hierarchy.

    Filters:
    - council: Filter by council (sadc, university, upper_council, specialists)
    - specialty: Filter by specialty within council
    - max_tier: Filter by model tier (0=Opus most capable, 5=Haiku simplest)
    - search: Search agent code, name, or description

    Pagination:
    - page: Page number (1-indexed)
    - page_size: Results per page (max 100)
    """
    roster = _get_agent_roster()

    # Flatten all agents into a single list
    all_agents: List[Dict[str, Any]] = []

    for council_name in ["sadc", "university", "upper_council", "specialists"]:
        council_data = roster.get(council_name, {})
        if council and council != council_name:
            continue

        for spec_name, agents in council_data.items():
            if specialty and specialty != spec_name:
                continue

            for agent in agents:
                # Apply tier filter
                if max_tier is not None and agent.get("model_tier", 3) > max_tier:
                    continue

                # Apply search filter
                if search:
                    search_lower = search.lower()
                    searchable = (
                        f"{agent.get('agent_code', '')} {agent.get('name', '')} {agent.get('description', '')}".lower()
                    )
                    if search_lower not in searchable:
                        continue

                all_agents.append(agent)

    # Pagination
    page_size = min(page_size, 100)  # Cap at 100
    total = len(all_agents)
    start = (page - 1) * page_size
    end = start + page_size
    paginated = all_agents[start:end]

    return {
        "agents": paginated,
        "pagination": {
            "page": page,
            "page_size": page_size,
            "total": total,
            "total_pages": (total + page_size - 1) // page_size,
        },
        "summary": roster.get("summary", {}),
    }


@router.get("/agents/roster")
def get_full_roster() -> Dict[str, Any]:
    """
    Get the complete agent roster organized by council/category.

    Returns the full hierarchy without pagination - useful for
    building agent selection UIs.
    """
    return _get_agent_roster()


@router.post("/agents/roster/reload")
def reload_roster() -> Dict[str, Any]:
    """
    Force reload the agent roster from filesystem.

    Use after adding/modifying agent prompt files.
    """
    global _agent_roster_cache
    _agent_roster_cache = None
    roster = _get_agent_roster()
    log.info("Agent roster reloaded", total_agents=roster.get("summary", {}).get("total_agents", 0))
    return {
        "status": "reloaded",
        "summary": roster.get("summary", {}),
    }
