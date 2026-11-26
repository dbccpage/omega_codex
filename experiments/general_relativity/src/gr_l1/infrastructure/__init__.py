"""Infrastructure layer (trace recorders, Rust bridge, legacy quarantine).

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.infrastructure.trace_recorder import (
    DDCOperationRecord,
    DDCTraceRecorder,
    DescentOperationRecord,
    DescentTraceRecorder,
    get_global_trace_recorder,
)

__all__ = [
    "DDCOperationRecord",
    "DDCTraceRecorder",
    "DescentOperationRecord",
    "DescentTraceRecorder",
    "get_global_trace_recorder",
]
