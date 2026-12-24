"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
LOGOS Workflow Engine

Event-sourced workflow orchestration using Command Pattern.
"""

from .domain.aggregates.workflow_instance import WorkflowInstance
from .domain.events import DomainEvent
from .domain.value_objects import CommandStatus, EvalPhase, WorkflowState

__all__ = [
    "WorkflowState",
    "CommandStatus",
    "EvalPhase",
    "DomainEvent",
    "WorkflowInstance",
]
