"""Port of ``omega_solvers/src/fixpoint.rs``.

Fixpoint convergence protocol and bounded recursion runner.
"""

from __future__ import annotations

from typing import Protocol, TypeVar

S = TypeVar("S")


class FixpointConverge(Protocol[S]):
    """Trait ``FixpointConverge<S>``: a step map and a convergence predicate."""

    def step(self, state: S) -> S:  # pragma: no cover - protocol
        ...

    def has_converged(self, old: S, new: S) -> bool:  # pragma: no cover - protocol
        ...


def _fixpoint_recursive_runner(solver, state, remaining_steps: int):
    """Tail-recursive-style fixpoint runner (loop-free in Rust).

    Implemented iteratively here to avoid Python recursion-depth limits while
    preserving identical semantics.
    """
    while True:
        if remaining_steps == 0:
            return state
        nxt = solver.step(state)
        if solver.has_converged(state, nxt):
            return nxt
        state = nxt
        remaining_steps -= 1


def fixpoint_bounded_recursion(solver, initial, max_steps: int):
    """Bounded fixpoint runner. Raises ``ValueError`` if the budget is not positive.

    A negative budget never reaches ``remaining_steps == 0`` and would loop
    indefinitely when the solver does not converge.
    """
    if max_steps <= 0:
        raise ValueError("Iteration budget must be positive")
    return _fixpoint_recursive_runner(solver, initial, max_steps)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/fixpoint.rs
# Rust sha256: e899a16b39851a4a7790db8d27842b1bd6edae53ef43f81b2f930e109492ebf0
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any, Protocol  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


FixpointStatus = Enum(
    "FixpointStatus",
    {"Converged": "Converged", "BudgetExhausted": "BudgetExhausted"},
    type=str,
)
FixpointStatus.__doc__ = "Structural mirror of Rust ``FixpointStatus`` variants."


@dataclass(init=False)
class FixpointResult(_RustSurfaceObject):
    """Structural mirror of Rust ``FixpointResult``."""

    state: Any = None
    steps_executed: Any = None
    status: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("state", "steps_executed", "status")
        if len(args) > len(names):
            raise TypeError("FixpointResult received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def fixpoint_bounded(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``fixpoint_bounded``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/fixpoint.rs::fixpoint_bounded"
    )


# END GENERATED RUST SURFACE
