from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour, ColourSignature
from .errors import (
    ArityMismatchError,
    DomainError,
    IllTypedCompositionError,
    InvalidColourError,
    MissingUnitError,
    SliceViolationError,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationId, OperationSignature
