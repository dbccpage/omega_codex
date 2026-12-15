"""
--- yaml
title: result
file_name: result.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Result monad for Railway-Oriented Programming.

RE-EXPORT SHIM: Canonical implementation now in anomalon_kernel.domain.result.
This module re-exports for backward compatibility during kernel consolidation.

Usage:
    from anomalon_kernel.agents.result import Ok, Err, Result, bind, map_result
    # Or preferably:
    from anomalon_kernel.domain import Ok, Err, Result, bind, map_result
"""

# Re-export from canonical implementation
# pylint: disable=unused-import
from anomalon_kernel.domain.primitives.result import (
    Err,
    Ok,
    Result,
    bind,
    collect,
    is_err,
    is_ok,
    map_err,
    map_result,
    pipeline,
    unwrap_or,
)

__all__ = [
    "Err",
    "Ok",
    "Result",
    "bind",
    "collect",
    "is_err",
    "is_ok",
    "map_err",
    "map_result",
    "pipeline",
    "unwrap_or",
]
