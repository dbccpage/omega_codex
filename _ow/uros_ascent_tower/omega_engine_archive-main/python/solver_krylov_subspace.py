"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/spectral/solver_krylov_subspace.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/spectral/solver_krylov_subspace.rs
# Rust sha256: ebe84a524b2804ae08d30da14badd4c58e6c879f0a49beeb8243832ada4de647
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


@dataclass(init=False)
class EigenPair(_RustSurfaceObject):
    """Structural mirror of Rust ``EigenPair``."""

    eigenvalue: Any = None
    eigenvector: Any = None
    multiplicity: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("eigenvalue", "eigenvector", "multiplicity")
        if len(args) > len(names):
            raise TypeError("EigenPair received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


EigenValue = Enum("EigenValue", {"Float": "Float", "Rational": "Rational"}, type=str)
EigenValue.__doc__ = "Structural mirror of Rust ``EigenValue`` variants."


@dataclass(init=False)
class KrylovState(_RustSurfaceObject):
    """Structural mirror of Rust ``KrylovState``."""

    v_cur: Any = None
    v_prev: Any = None
    alpha: Any = None
    beta: Any = None
    residual_norm: Any = None
    depth: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("v_cur", "v_prev", "alpha", "beta", "residual_norm", "depth")
        if len(args) > len(names):
            raise TypeError("KrylovState received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/spectral/solver_krylov_subspace.rs::new"
    )


class KrylovObservables(Protocol):
    """Structural protocol for Rust trait ``KrylovObservables``."""

    pass


@dataclass(init=False)
class KrylovStepOperator(_RustSurfaceObject):
    """Structural mirror of Rust ``KrylovStepOperator``."""

    hermitian_op: Any = None
    tolerance: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("hermitian_op", "tolerance")
        if len(args) > len(names):
            raise TypeError("KrylovStepOperator received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class KrylovSubspaceSolver(_RustSurfaceObject):
    """Structural mirror of Rust ``KrylovSubspaceSolver``."""

    dimension: Any = None
    max_iterations: Any = None
    use_exact_check: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("dimension", "max_iterations", "use_exact_check")
        if len(args) > len(names):
            raise TypeError(
                "KrylovSubspaceSolver received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def compute_eigenpair(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_eigenpair``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/spectral/solver_krylov_subspace.rs::compute_eigenpair"
    )


# END GENERATED RUST SURFACE
