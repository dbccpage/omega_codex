"""
--- yaml
title: errors
file_name: errors.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Optional, Tuple


@dataclass(frozen=True)
class RouterError(Exception):
    """Base for all invariant-kernel failures."""

    code: str
    message: str
    context: Optional[Dict[str, str]] = None

    def __post_init__(self) -> None:
        Exception.__init__(self, self.message)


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


@dataclass(frozen=True)
class DaseinisationRejected(RouterError):
    """Caller tier cannot invoke target tier (Law of Ascension violation)."""

    caller_tier: str = ""
    target_tier: str = ""
