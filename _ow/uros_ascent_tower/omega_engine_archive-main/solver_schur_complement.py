"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/continuous/solver_schur_complement.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/continuous/solver_schur_complement.rs
# Rust sha256: b3447baa5d40c5bfd458dc15b6b59a49dafe14a6b470ef91a965397a975fd0e1
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any, Protocol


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


# The Rust value is intentionally not guessed by the structural mirror.
CONTRACT_ID: Any = None


@dataclass(init=False)
class GraphState(_RustSurfaceObject):
    """Structural mirror of Rust ``GraphState``."""

    adjacency: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("adjacency",)
        if len(args) > len(names):
            raise TypeError("GraphState received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Subcomplex(_RustSurfaceObject):
    """Structural mirror of Rust ``Subcomplex``."""

    adjacency: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("adjacency",)
        if len(args) > len(names):
            raise TypeError("Subcomplex received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class PartitionedComplex(_RustSurfaceObject):
    """Structural mirror of Rust ``PartitionedComplex``."""

    graph: Any = None
    block_a: Any = None
    block_b: Any = None
    block_c: Any = None
    block_d: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("graph", "block_a", "block_b", "block_c", "block_d")
        if len(args) > len(names):
            raise TypeError("PartitionedComplex received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def try_new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_schur_complement.rs::try_new"
    )


@dataclass(init=False)
class SchurEliminationContext(_RustSurfaceObject):
    """Structural mirror of Rust ``SchurEliminationContext``."""

    original: Any = None
    quotient_graph: Any = None
    a_inv_b: Any = None
    a_lu: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("original", "quotient_graph", "a_inv_b", "a_lu")
        if len(args) > len(names):
            raise TypeError(
                "SchurEliminationContext received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


ConvergenceError = Enum(
    "ConvergenceError",
    {
        "SingularInterior": "SingularInterior",
        "DimensionMismatch": "DimensionMismatch",
        "AdjointSolveFailed": "AdjointSolveFailed",
    },
    type=str,
)
ConvergenceError.__doc__ = "Structural mirror of Rust ``ConvergenceError`` variants."


class SchurObservables(Protocol):
    """Structural protocol for Rust trait ``SchurObservables``."""

    pass


@dataclass(init=False)
class SchurEliminationFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``SchurEliminationFunctor``."""

    state: Any = None
    original: Any = None
    quotient_graph: Any = None
    a_lu: Any = None
    context: Any = None
    upstream_gradient: Any = None
    PartitionedComplex: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "state",
            "original",
            "quotient_graph",
            "a_lu",
            "context",
            "upstream_gradient",
            "PartitionedComplex",
        )
        if len(args) > len(names):
            raise TypeError(
                "SchurEliminationFunctor received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def eliminate_interior(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``eliminate_interior``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_schur_complement.rs::eliminate_interior"
    )


def pullback(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``pullback``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_schur_complement.rs::pullback"
    )


# END GENERATED RUST SURFACE
