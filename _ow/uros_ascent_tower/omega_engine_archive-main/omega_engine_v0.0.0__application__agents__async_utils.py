"""
--- yaml
title: async_utils
file_name: async_utils.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Async utilities for MCP server.

RE-EXPORT SHIM: Canonical implementation now in anomalon_kernel.infrastructure.async_utils.
This module re-exports for backward compatibility during kernel consolidation.
"""

# Re-export from canonical implementation
# pylint: disable=unused-import
from anomalon_kernel.infrastructure.async_utils import (
    DEFAULT_DB_TIMEOUT,
    DEFAULT_POOL_TIMEOUT,
    AsyncTimeoutError,
    timeout_decorator,
    with_db_timeout,
    with_timeout,
)

__all__ = [
    "AsyncTimeoutError",
    "DEFAULT_DB_TIMEOUT",
    "DEFAULT_POOL_TIMEOUT",
    "timeout_decorator",
    "with_db_timeout",
    "with_timeout",
]
