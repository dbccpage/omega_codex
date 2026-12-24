"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Execution Dispatch Module

Multi-tier execution dispatch architecture:
- Tier 1: Deterministic Python (codified patterns, zero LLM cost)
- Tier 2: Claude Code Local (Task tool execution on local machine)
- Tier 3: Anthropic API Cloud (SDK-based, 1000+ parallel agents)

Sprint 028: Multi-Tier Execution Dispatch Architecture
"""

from .anthropic_executor import AnthropicAPIExecutor, get_anthropic_executor
from .deterministic import (
    DeterministicExecutor,
    deterministic_handler,
    get_deterministic_executor,
    register_builtin_handlers,
)
from .execute_handler import (
    DispatchBatchHandler,
    ExecuteWithDispatch,
    ExecuteWithDispatchHandler,
    register_dispatch_handlers,
)
from .governor import GovernorAgent, RoutingDecision, get_governor
from .retry import RateLimiter, RetryConfig, calculate_backoff_delay, with_retry
from .types import (
    ExecutionRequest,
    ExecutionResult,
    ExecutionTier,
    ModelTier,
)

__all__ = [
    # Types
    "ExecutionRequest",
    "ExecutionResult",
    "ExecutionTier",
    "ModelTier",
    # Tier 1: Deterministic
    "DeterministicExecutor",
    "deterministic_handler",
    "get_deterministic_executor",
    "register_builtin_handlers",
    # Tier 3: Cloud API
    "AnthropicAPIExecutor",
    "get_anthropic_executor",
    # Governor
    "GovernorAgent",
    "RoutingDecision",
    "get_governor",
    # Handler Integration
    "ExecuteWithDispatch",
    "ExecuteWithDispatchHandler",
    "DispatchBatchHandler",
    "register_dispatch_handlers",
    # Retry/Rate Limiting
    "RetryConfig",
    "RateLimiter",
    "with_retry",
    "calculate_backoff_delay",
]
