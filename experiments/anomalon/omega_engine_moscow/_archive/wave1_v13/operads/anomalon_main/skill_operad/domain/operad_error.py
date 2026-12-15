from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple
from .errors import DomainError
from .evidence import EMPTY, Residual
from .planar_support import (
    Color,
    _is_pure_identity,
    formal_compose,
    identity,
    nullary,
    receipt_to_residual,
)


class OperadError(DomainError):
    def __init__(self, message: str) -> None:
        super().__init__("OPERAD_ERROR", message)
