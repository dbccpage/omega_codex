from __future__ import annotations

import enum
import hashlib
import json
import math
import re
import tempfile
import uuid
from datetime import datetime, timezone
from pathlib import Path
from types import MappingProxyType, TracebackType
from typing import Any
from typing_extensions import Self

_EXPORTS = [
    "DDCTapeDFA",
    "DDCTapeValidationError",
    "DdcDialect",
    "DdcLetter",
    "DDATapeDFA",
    "DDATapeValidationError",
    "DdaDialect",
    "DdaLetter",
    "TraceLogger",
    "_get_default_trace_dir",
]


def _get_default_trace_dir() -> Path:
    trace_dir = Path(tempfile.gettempdir()) / "coda_ddc_traces"
    trace_dir.mkdir(parents=True, exist_ok=True)
    return trace_dir


def _step_hash(record: dict[str, Any]) -> str:
    payload = {key: value for key, value in record.items() if key != "step_hash"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), default=str)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def _default_effect(letter: str) -> str:
    return {
        "C": "context_exposed",
        "R": "residual_carried",
        "E": "obstruction_eliminated",
        "I": "integration",
        "Λ": "structure_added",
        "Lambda": "structure_added",
        "L": "structure_added",
        "D": "descent",
        "M": "refusal",
        "Z": "refusal",
        "T": "terminalization",
    }.get(letter, "unclassified")
