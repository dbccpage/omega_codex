"""DDC (Discrete Deformation Calculus) Operation & Trace Tape Recorder.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
import tempfile
import time
from collections.abc import Mapping
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional


def _coerce_float(val: object, default: float = 0.0) -> float:
    if isinstance(val, (int, float)) and not isinstance(val, bool):
        return float(val)
    return default


def _atomic_write_json(target: Path, data: Mapping[str, object]) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(data, indent=2)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", suffix=".json", dir=str(target.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(payload)
        os.replace(tmp_name, target)
    except OSError:
        Path(tmp_name).unlink(missing_ok=True)
        raise


@dataclass
class DDCOperationRecord:
    """Single logged DDC (Discrete Deformation Calculus) step record."""

    operation_id: str
    operation_type: str
    tape_token: str
    residual_before: float
    residual_after: float
    delta_residual: float
    authority_effect: str = "None"
    timestamp: float = field(default_factory=time.time)
    metadata: Dict[str, Any] = field(default_factory=dict)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DDCOperationRecord):
            return False
        return (
            self.operation_id,
            self.operation_type,
            self.tape_token,
            self.residual_before,
            self.residual_after,
            self.delta_residual,
            self.authority_effect,
            self.timestamp,
            self.metadata,
        ) == (
            other.operation_id,
            other.operation_type,
            other.tape_token,
            other.residual_before,
            other.residual_after,
            other.delta_residual,
            other.authority_effect,
            other.timestamp,
            other.metadata,
        )


class DDCTraceRecorder:
    """Recorder for logging DDC operations and emitting DAG trace receipts."""

    def __init__(self, trace_dir: Optional[str] = None) -> None:
        if trace_dir is None:
            self.trace_dir = Path(tempfile.gettempdir()) / "gr_l1_ddc_trace"
        else:
            self.trace_dir = Path(trace_dir)

        self.trace_dir.mkdir(parents=True, exist_ok=True)
        self.agents_dir: Optional[Path] = None
        mirror_dir = os.environ.get("CODA_DDC_TRACE_MIRROR_DIR")
        if mirror_dir:
            try:
                workspace_dir = Path(mirror_dir)
                workspace_dir.mkdir(parents=True, exist_ok=True)
                self.agents_dir = workspace_dir
            except OSError:
                self.agents_dir = None

        self.records: List[DDCOperationRecord] = []
        self.tape: List[str] = []

    def emit(self, record: Mapping[str, object]) -> None:
        """Satisfy domain.ports.TraceSink by appending a structured record."""
        op_type = str(record.get("operation_type", "EXTERNAL"))
        tape_token = str(record.get("tape_token", "T"))
        res_before = _coerce_float(record.get("residual_before", 0.0))
        res_after = _coerce_float(record.get("residual_after", 0.0))
        raw_meta = record.get("metadata")
        meta: Optional[Dict[str, Any]] = dict(raw_meta) if isinstance(raw_meta, Mapping) else None
        self.record_step(
            op_type=op_type,
            tape_token=tape_token,
            res_before=res_before,
            res_after=res_after,
            metadata=meta,
        )

    def record_step(
        self,
        op_type: str,
        tape_token: str,
        res_before: float,
        res_after: float,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> DDCOperationRecord:
        """Record an individual DDC step."""
        op_id = f"ddc_op_{len(self.records):04d}_{int(time.time() * 1000)}"
        rec = DDCOperationRecord(
            operation_id=op_id,
            operation_type=op_type,
            tape_token=tape_token,
            residual_before=res_before,
            residual_after=res_after,
            delta_residual=res_before - res_after,
            metadata=metadata or {},
        )
        self.records.append(rec)
        self.tape.append(tape_token)
        self.flush_to_disk()
        return rec

    def flush_to_disk(self) -> None:
        """Write trace record log and DAG trace JSON to disk atomically."""
        data = {
            "tape": self.tape,
            "tape_sequence": "".join(self.tape),
            "total_steps": len(self.records),
            "operations": [asdict(r) for r in self.records],
        }
        trace_file = self.trace_dir / "latest_ddc_trace.json"
        _atomic_write_json(trace_file, data)

        if self.agents_dir is not None:
            agents_file = self.agents_dir / "latest_ddc_trace.json"
            _atomic_write_json(agents_file, data)


_global_recorder: Optional[DDCTraceRecorder] = None


def get_global_trace_recorder() -> DDCTraceRecorder:
    """Retrieve or initialize the global descent trace recorder."""
    global _global_recorder
    if _global_recorder is None:
        _global_recorder = DDCTraceRecorder()
    return _global_recorder


DescentTraceRecorder = DDCTraceRecorder
DescentOperationRecord = DDCOperationRecord

__all__ = [
    "DDCOperationRecord",
    "DDCTraceRecorder",
    "DescentOperationRecord",
    "DescentTraceRecorder",
    "get_global_trace_recorder",
]
