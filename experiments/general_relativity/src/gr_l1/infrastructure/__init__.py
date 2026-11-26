"""Infrastructure layer (trace recorders, Rust bridge, legacy quarantine).

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.infrastructure.trace_recorder import (
    DDAOperationRecord,
    DDATraceRecorder,
    DescentOperationRecord,
    DescentTraceRecorder,
    get_global_trace_recorder,
)

__all__ = [
    "DDAOperationRecord",
    "DDATraceRecorder",
    "DescentOperationRecord",
    "DescentTraceRecorder",
    "get_global_trace_recorder",
]
