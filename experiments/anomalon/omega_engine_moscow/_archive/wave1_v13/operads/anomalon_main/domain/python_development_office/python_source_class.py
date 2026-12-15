from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class PythonSourceClass(str, Enum):
    """Policy-owned lifecycle class for one Python source file."""

    MAINTAINED = "maintained"
    TEST = "test"
    FROZEN = "frozen"
    GENERATED = "generated"
    VENDOR = "vendor"
