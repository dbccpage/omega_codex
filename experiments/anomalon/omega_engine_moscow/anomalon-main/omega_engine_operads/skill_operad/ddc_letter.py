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
from .ddc_trace_logger_support import _default_effect, _get_default_trace_dir, _step_hash


class DdcLetter(str, enum.Enum):
    """OE-010 operational alphabet A_DDC = {E, R, C, I, Λ, D, M, T}."""

    E = "E"
    R = "R"
    C = "C"
    I = "I"
    LAMBDA = "Λ"
    D = "D"
    M = "M"
    T = "T"
