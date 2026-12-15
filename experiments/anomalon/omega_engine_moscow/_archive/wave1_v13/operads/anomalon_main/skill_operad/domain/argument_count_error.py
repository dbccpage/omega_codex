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
from .operad_error import OperadError


class ArgumentCountError(OperadError, ValueError):
    pass
