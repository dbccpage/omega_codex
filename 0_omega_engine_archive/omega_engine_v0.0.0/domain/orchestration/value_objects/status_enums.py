"""
--- yaml
title: status_enums
file_name: status_enums.py
file_location: ~/anomalon/anomalon_kernel/domain/orchestration/value_objects/status_enums.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Orchestration BC Value Objects.

Sprint 105: STORY-105-003
"""

import enum


class MissionStatus(enum.Enum):
    """Status values for missions."""

    PENDING = "pending"
    QUARANTINE = "quarantine"  # Tentative actions, awaiting corroboration
    ACTIVE = "active"
    COMPLETE = "complete"
    FAILED = "failed"
    BLOCKED = "blocked"


class ReportType(enum.Enum):
    """Types of agent reports."""

    PLAN = "plan"
    EXECUTION = "execution"
    ADVISORY = "advisory"
    CRITICAL = "critical"
