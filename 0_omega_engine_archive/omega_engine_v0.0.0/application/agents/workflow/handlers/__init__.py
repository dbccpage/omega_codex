"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/handlers/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Workflow Command Handlers

This module provides the handler infrastructure for workflow command execution.
Each command type has exactly one handler.

Exports:
    - CommandHandler: Base class for all handlers
    - CommandResult: Result of command execution
    - HandlerRegistry: Registry for handler lookup
    - get_default_handlers: Factory for default handler set
    - Lifecycle handlers: Initialize, Transition, Finalize
    - Spawn handlers: Orchestrator, Manager, Subagent
    - UOW handlers: CreateUOW, AssignWork, ExecuteWorkItem
    - Evaluation handlers: CollectActivationEval, CollectDeactivationEval, ValidateEval, WriteEval
"""

from .evaluation import (
    CollectActivationEvalHandler,
    CollectDeactivationEvalHandler,
    ValidateEvalHandler,
    WriteEvalHandler,
)
from .lifecycle import (
    FinalizeWorkflowHandler,
    InitializeWorkflowHandler,
    TransitionStateHandler,
)
from .primitives import CommandHandler, CommandResult
from .registry import HandlerRegistry, get_default_handlers
from .spawn import (
    SpawnManagerHandler,
    SpawnOrchestratorHandler,
    SpawnSubagentHandler,
)
from .uow import (
    AssignWorkHandler,
    CreateUOWHandler,
    ExecuteWorkItemHandler,
)

__all__ = [
    "CommandHandler",
    "CommandResult",
    "HandlerRegistry",
    "get_default_handlers",
    # Lifecycle handlers
    "InitializeWorkflowHandler",
    "TransitionStateHandler",
    "FinalizeWorkflowHandler",
    # Spawn handlers
    "SpawnOrchestratorHandler",
    "SpawnManagerHandler",
    "SpawnSubagentHandler",
    # UOW handlers
    "CreateUOWHandler",
    "AssignWorkHandler",
    "ExecuteWorkItemHandler",
    # Evaluation handlers
    "CollectActivationEvalHandler",
    "CollectDeactivationEvalHandler",
    "ValidateEvalHandler",
    "WriteEvalHandler",
]
