"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/hooks/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Hook Registry for Agent Lifecycle Events.

Sprint 046: Centralized hook execution for auto-BLOB enforcement.

Usage:
    from anomalon_kernel.agents.hooks import (
        get_hook_registry,
        trigger_agent_start,
        trigger_agent_complete,
    )

    # At agent start
    result = await trigger_agent_start(
        agent_name="developers",
        task_description="Fix parser bug",
        sprint_id=46,
    )
    start_request_id = result.get("start_request_id")

    # ... agent work ...

    # At agent complete
    await trigger_agent_complete(
        agent_name="developers",
        start_request_id=start_request_id,
        success=True,
        duration_minutes=15,
    )
"""

from anomalon_kernel.application.agents.hooks.registry import (
    AgentContext,
    HookAssignment,
    HookRegistry,
    HookRegistrySettings,
    HookType,
    get_hook_registry,
    trigger_agent_complete,
    trigger_agent_start,
)

__all__ = [
    # Types
    "HookType",
    # Classes
    "AgentContext",
    "HookAssignment",
    "HookRegistry",
    "HookRegistrySettings",
    # Singleton accessor
    "get_hook_registry",
    # Convenience functions
    "trigger_agent_start",
    "trigger_agent_complete",
]
