"""
Invariant Kernel — Error Hierarchy.

Every error is a frozen dataclass.  No bare ``Exception`` catching
allowed — callers must match specific types.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Optional, Tuple


@dataclass(frozen=True)
class RouterError:
    """Base for all invariant-kernel failures."""

    code: str
    message: str
    context: Optional[Dict[str, str]] = None


@dataclass(frozen=True)
class ConstraintViolation(RouterError):
    """A Tier 0 latch rejected the artifact."""

    proofs: Dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class LoopExhausted(RouterError):
    """Fuel reached zero; execution terminated."""

    fuel_consumed: int = 0


@dataclass(frozen=True)
class TemporalViolation(RouterError):
    """A temporal contract was violated."""

    contract: str = ""
    trace: Tuple[str, ...] = ()


@dataclass(frozen=True)
class WitnessChainBreak(RouterError):
    """Witness hash chain is inconsistent."""

    step_index: int = 0
    expected_hash: str = ""
    actual_hash: str = ""


@dataclass(frozen=True)
class ZombieTransaction(RouterError):
    """Write-ahead witness without completion."""

    pending_step_id: str = ""
    timeout_s: int = 0


@dataclass(frozen=True)
class RegistrySealedError(RouterError):
    """Attempted mutation on a sealed registry."""


@dataclass(frozen=True)
class UnknownTaskError(RouterError):
    """No arrow registered for the requested task type."""

    task_type: str = ""
