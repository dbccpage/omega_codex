"""Typed domain errors and ROP primitives for OEWAS V3."""

from __future__ import annotations

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

from .domain_errors_support import CallableBool
from .domain_errors import (
    AuthorityCeilingExceededError,
    DomainInvariantError,
    InvalidCompositionError,
    OeopDomainError,
    SchemaMismatchError,
    UnresolvedResidualError,
)
from ..domain_error import DomainError

__all__ = [
    "AuthorityCeilingExceededError",
    "CallableBool",
    "DomainError",
    "DomainInvariantError",
    "Err",
    "InvalidCompositionError",
    "OeopDomainError",
    "Ok",
    "Refusal",
    "Result",
    "SchemaMismatchError",
    "UnresolvedResidualError",
]

