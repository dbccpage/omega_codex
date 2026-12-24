"""
--- yaml
title: __init__
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/agents/integrations/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Integrations package for Agents MCP Server.

Contains optional integrations that can be enabled/disabled via feature flags.
All integrations are designed to fail gracefully when their dependencies
are not available.

Sprint 041: Graphiti Integration
Sprint 041-0: Local memory fallback (STORY-041-0-005)
"""

from .feature_flags import FeatureFlags, get_feature_flags, is_graphiti_enabled
from .local_memory_store import (
    LocalEpisode,
    LocalMemoryStore,
    add_local_episode,
    get_local_memory_store,
    is_local_memory_enabled,
)

# Graphiti client - lazy loaded, only import when needed
# Use: from integrations.graphiti_client import get_graphiti_client

__all__ = [
    # Feature flags
    "FeatureFlags",
    "get_feature_flags",
    "is_graphiti_enabled",
    # Local memory storage
    "LocalEpisode",
    "LocalMemoryStore",
    "add_local_episode",
    "get_local_memory_store",
    "is_local_memory_enabled",
]
