"""Structural Python mirror for ``omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs
# Rust sha256: f340191a4510bde24861b8e7e54e34583b5ae1d3996f23b488250667bcbd2a37
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any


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


NormError = Enum(
    "NormError",
    {
        "NonPositiveWeight": "NonPositiveWeight",
        "NegativeTolerance": "NegativeTolerance",
    },
    type=str,
)
NormError.__doc__ = "Structural mirror of Rust ``NormError`` variants."


@dataclass(init=False)
class WeightProfile(_RustSurfaceObject):
    """Structural mirror of Rust ``WeightProfile``."""

    weights: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("weights",)
        if len(args) > len(names):
            raise TypeError("WeightProfile received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs::new"
    )


def dim(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``dim``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs::dim"
    )


def weights(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``weights``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs::weights"
    )


@dataclass(init=False)
class ToleranceProfile(_RustSurfaceObject):
    """Structural mirror of Rust ``ToleranceProfile``."""

    epsilon: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("epsilon",)
        if len(args) > len(names):
            raise TypeError("ToleranceProfile received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def epsilon(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``epsilon``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/linear_algebra/norm.rs::epsilon"
    )


# END GENERATED RUST SURFACE
