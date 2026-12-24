"""Five-stage ``Π_S^#`` typed skeleton (Rust: ``omega_pipelines::pipeline``).

```
Π_S^# := τ^# ∘_K V^# ∘_K D^# ∘_K η^# ∘_K ρ^#   :   P → 𝕋 + F
```

Callers supply the five Kleisli arrows; this module only composes them.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, TypeVar

from omega_types.refusal import Refusal, Result

from .kleisli import then

T = TypeVar("T")


@dataclass(frozen=True)
class Proposal:
    """Stage-domain marker ``P``."""

    value: str


@dataclass(frozen=True)
class Sector:
    """Stage-domain marker after ρ^#."""

    value: str


@dataclass(frozen=True)
class Realized:
    """Stage-domain marker after η^#."""

    value: str


@dataclass(frozen=True)
class DescentAssigned:
    """Stage-domain marker after D^#."""

    value: str


@dataclass(frozen=True)
class VerifiedFiber:
    """Stage-domain marker after V^#."""

    terminal: str


@dataclass(frozen=True)
class TerminalKind:
    """``𝕋`` terminal cosmos marker (authority or scoped-negative label)."""

    kind: str  # "authority" | "scoped_negative"
    label: str


def pi_sharp(
    rho: Callable[[Proposal], Result[Sector]],
    eta: Callable[[Sector], Result[Realized]],
    descent: Callable[[Realized], Result[DescentAssigned]],
    verify: Callable[[DescentAssigned], Result[VerifiedFiber]],
    tau: Callable[[VerifiedFiber], Result[TerminalKind]],
) -> Callable[[Proposal], Result[TerminalKind]]:
    """Compose the five named stages into ``Π_S^#``."""
    re = then(rho, eta)
    red = then(re, descent)
    redv = then(red, verify)
    return then(redv, tau)


def to_outcome(result: Result[TerminalKind]) -> Result[str]:
    """Map monadic terminal result to a simple outcome label."""
    if isinstance(result, Refusal):
        return result
    return f"{result.kind}:{result.label}"


__all__ = [
    "Proposal",
    "Sector",
    "Realized",
    "DescentAssigned",
    "VerifiedFiber",
    "TerminalKind",
    "pi_sharp",
    "to_outcome",
]
