"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/commands/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Command pattern implementation."""

from .definitions import (
    COMMAND_REGISTRY,
    AssignWorkCommand,
    CollectActivationEvalCommand,
    CollectDeactivationEvalCommand,
    Command,
    CreateUOWCommand,
    ExecuteWorkItemCommand,
    FinalizeWorkflowCommand,
    InitializeWorkflowCommand,
    SpawnManagerCommand,
    SpawnOrchestratorCommand,
    SpawnSubagentCommand,
    TransitionStateCommand,
    ValidateEvalCommand,
    WriteEvalCommand,
    deserialize_command,
)

# Dispatcher components removed to avoid circular dependency
# Import them from .dispatcher or .handlers directly

__all__ = [
    "Command",
    "COMMAND_REGISTRY",
    "deserialize_command",
    "InitializeWorkflowCommand",
    "TransitionStateCommand",
    "FinalizeWorkflowCommand",
    "SpawnOrchestratorCommand",
    "SpawnManagerCommand",
    "SpawnSubagentCommand",
    "CreateUOWCommand",
    "AssignWorkCommand",
    "ExecuteWorkItemCommand",
    "CollectActivationEvalCommand",
    "CollectDeactivationEvalCommand",
    "ValidateEvalCommand",
    "WriteEvalCommand",
]
