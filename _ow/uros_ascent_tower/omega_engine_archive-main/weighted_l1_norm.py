"""Structural Python mirror for ``omega_engine/crates/omega_homology/src/weighted_l1_norm.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs
# Rust sha256: a7c3de8ab4930e0fffe34d2c18aab948cf20e93968e0ad81a7c76b5e44077d3b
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


@dataclass(init=False)
class L1Weight(_RustSurfaceObject):
    """Structural mirror of Rust ``L1Weight``."""

    weights: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("weights",)
        if len(args) > len(names):
            raise TypeError("L1Weight received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class HilbertLift(_RustSurfaceObject):
    """Structural mirror of Rust ``HilbertLift``."""

    weights: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("weights",)
        if len(args) > len(names):
            raise TypeError("HilbertLift received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class WeightedL1Norm(_RustSurfaceObject):
    """Structural mirror of Rust ``WeightedL1Norm``."""

    weights: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("weights",)
        if len(args) > len(names):
            raise TypeError("WeightedL1Norm received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


WeightedL1NormError = Enum(
    "WeightedL1NormError",
    {
        "Empty": "Empty",
        "NonFinite": "NonFinite",
        "NonPositive": "NonPositive",
        "DimensionMismatch": "DimensionMismatch",
    },
    type=str,
)
WeightedL1NormError.__doc__ = (
    "Structural mirror of Rust ``WeightedL1NormError`` variants."
)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs::new"
    )


def uniform(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``uniform``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs::uniform"
    )


def evaluate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``evaluate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs::evaluate"
    )


def dim(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``dim``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs::dim"
    )


def weights(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``weights``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homology/src/weighted_l1_norm.rs::weights"
    )


# END GENERATED RUST SURFACE
