"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs
# Rust sha256: db5943e16da493032a2b64834ef04d6fafbb9f5e727c4c17f392331bafb14ac1
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from typing import Any, Protocol, TypeAlias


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


C64: TypeAlias = Any


Mat3: TypeAlias = Any


@dataclass(init=False)
class VectorL1(_RustSurfaceObject):
    """Structural mirror of Rust ``VectorL1``."""

    data: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("data",)
        if len(args) > len(names):
            raise TypeError("VectorL1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::new"
    )


def zeros(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``zeros``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::zeros"
    )


def inner_product(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``inner_product``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::inner_product"
    )


def l1_norm_sq(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``l1_norm_sq``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::l1_norm_sq"
    )


def zip_map(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``zip_map``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::zip_map"
    )


@dataclass(init=False)
class StaggeredDiracOperator(_RustSurfaceObject):
    """Structural mirror of Rust ``StaggeredDiracOperator``."""

    graph: Any = None
    mass: Any = None
    mu: Any = None
    gauge_links: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("graph", "mass", "mu", "gauge_links")
        if len(args) > len(names):
            raise TypeError(
                "StaggeredDiracOperator received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def apply(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``apply``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::apply"
    )


def apply_normop(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``apply_normop``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::apply_normop"
    )


@dataclass(init=False)
class AlgebraicMultigridSolver(_RustSurfaceObject):
    """Structural mirror of Rust ``AlgebraicMultigridSolver``."""

    n_cycles: Any = None
    levels: Any = None
    coarse_grid_size: Any = None
    near_null_modes: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("n_cycles", "levels", "coarse_grid_size", "near_null_modes")
        if len(args) > len(names):
            raise TypeError(
                "AlgebraicMultigridSolver received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def apply_preconditioner(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``apply_preconditioner``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::apply_preconditioner"
    )


@dataclass(init=False)
class AmgPcgState(_RustSurfaceObject):
    """Structural mirror of Rust ``AmgPcgState``."""

    graph: Any = None
    x: Any = None
    r: Any = None
    p: Any = None
    r_norm_sq: Any = None
    iteration_depth: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("graph", "x", "r", "p", "r_norm_sq", "iteration_depth")
        if len(args) > len(names):
            raise TypeError("AmgPcgState received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class AmgObservables(Protocol):
    """Structural protocol for Rust trait ``AmgObservables``."""

    pass


@dataclass(init=False)
class AmgPcgStepOperator(_RustSurfaceObject):
    """Structural mirror of Rust ``AmgPcgStepOperator``."""

    dirac_op: Any = None
    amg_preconditioner: Any = None
    tolerance: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("dirac_op", "amg_preconditioner", "tolerance")
        if len(args) > len(names):
            raise TypeError("AmgPcgStepOperator received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def solve_pcg_amg(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``solve_pcg_amg``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_algebraic_multigrid.rs::solve_pcg_amg"
    )


# END GENERATED RUST SURFACE
