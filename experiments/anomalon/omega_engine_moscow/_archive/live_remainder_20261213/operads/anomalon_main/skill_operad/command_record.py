from __future__ import annotations

import ast
import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Literal, Optional, Sequence, Tuple
from .evidence_receipt_support import OpenObligationKind, compute_normalized_source_sha256


@dataclass(frozen=True)
class CommandRecord:
    """Immutable record of an executed command during gate/verification runs."""

    cmd: Tuple[str, ...]
    cwd: str
    exit_code: int
    stdout_sha256: str
    stderr_sha256: str
    duration_s: float

    @classmethod
    def from_execution(
        cls,
        cmd: Sequence[str],
        cwd: str,
        exit_code: int,
        stdout: str | bytes = "",
        stderr: str | bytes = "",
        duration_s: float = 0.0,
    ) -> CommandRecord:
        stdout_bytes = stdout.encode("utf-8") if isinstance(stdout, str) else stdout
        stderr_bytes = stderr.encode("utf-8") if isinstance(stderr, str) else stderr
        return cls(
            cmd=tuple(cmd),
            cwd=str(cwd),
            exit_code=exit_code,
            stdout_sha256=hashlib.sha256(stdout_bytes).hexdigest(),
            stderr_sha256=hashlib.sha256(stderr_bytes).hexdigest(),
            duration_s=round(float(duration_s), 4),
        )
