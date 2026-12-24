"""
Sprints module - Sprint orchestration and ML tracking.

CRITICAL WARNING - PHANTOM TABLES (Sprint 027 Audit)
====================================================
Most models exported from this module reference PHANTOM TABLES that do not exist.

ACTUAL tables in sprints schema:
- sprints.sprints (EXISTS)
- sprints.agent_evaluations (EXISTS, rarely used)

ALL OTHER TABLES ARE PHANTOM - they were designed but never created.
See backend/sprints/models.py for the full list.

The ACTUAL evaluation system uses agents.evaluations_sprints table.
DO NOT USE the phantom models for new code.
"""

from .db import SCHEMA, get_db, get_sprints_session
from .models import (
    AgentActivity,
    AgentCalibration,
    AgentPerformanceAggregate,
    CapabilityAudit,
    DefectRegister,
    EpistemicState,
    Escalation,
    SolutionEmbedding,
    Sprint,
    SprintTask,
    SubagentInstance,
    ToolUsage,
)

__all__ = [
    # DB
    "SCHEMA",
    "get_sprints_session",
    "get_db",
    # Models
    "Sprint",
    "SprintTask",
    "AgentActivity",
    "AgentPerformanceAggregate",
    "DefectRegister",
    "Escalation",
    "SubagentInstance",
    "EpistemicState",
    "AgentCalibration",
    "SolutionEmbedding",
    "ToolUsage",
    "CapabilityAudit",
]
