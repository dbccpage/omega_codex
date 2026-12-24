"""
SDLC Module - Sprint orchestration and agent management

Provides:
- Task assignment and workflow management
- Agent scoring and self-evaluation storage
- Sprint and task tracking
- Workflow handoff (developer -> tester -> reviewer)
- Sprint construction orchestration (pre-sprint planning)

Note: Agent definitions are stored in the 'agents' schema of the sdlc database.
Sprint/task tracking is in the 'sprints' schema of the sdlc database.
"""

from anomalon_kernel.application.agents.agents.models import Agent
from anomalon_kernel.application.services.sdlc.construction import (
    CONSTRUCTION_PHASES,
    ConstructionPhase,
    ConstructionState,
    PhaseConfig,
    PhaseResult,
    PhaseStatus,
    SprintConstructionOrchestrator,
)
from anomalon_kernel.application.services.sdlc.git_ops import SKILL_FAMILIES, GitError, GitOperations
from anomalon_kernel.application.services.sdlc.service import SDLCService
from anomalon_kernel.application.services.sdlc.workflow import TaskWorkflow, WorkflowOrchestrator
from anomalon_kernel.application.services.sprints.models import (
    AgentActivity,
    AgentPerformanceAggregate,
    DefectRegister,
    Escalation,
    Sprint,
    SprintTask,
)

__all__ = [
    # Models (from agents schema)
    "Agent",
    # Models (from sprints schema)
    "Sprint",
    "SprintTask",
    "AgentActivity",
    "AgentPerformanceAggregate",
    "DefectRegister",
    "Escalation",
    # Git Operations (Sprint 126)
    "GitOperations",
    "GitError",
    "SKILL_FAMILIES",
    # Services
    "SDLCService",
    "WorkflowOrchestrator",
    "TaskWorkflow",
    # Construction
    "SprintConstructionOrchestrator",
    "ConstructionPhase",
    "ConstructionState",
    "PhaseConfig",
    "PhaseResult",
    "PhaseStatus",
    "CONSTRUCTION_PHASES",
]
