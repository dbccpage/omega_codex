"""Structural Python mirror for ``omega_engine/crates/omega_homotopy_type_theory/src/difference.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homotopy_type_theory/src/difference.rs
# Rust sha256: 9c3f1009990999c9ea376d708bfc5ab6f2673c2fdd66911e898b2d554e600430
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


class Difference(Protocol):
    """Structural protocol for Rust trait ``Difference``."""

    pass


@dataclass(init=False)
class DifferenceTerm(_RustSurfaceObject):
    """Structural mirror of Rust ``DifferenceTerm``."""

    source_ref: Any = None
    target_ref: Any = None
    difference_ref: Any = None
    computed_by_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("source_ref", "target_ref", "difference_ref", "computed_by_ref")
        if len(args) > len(names):
            raise TypeError("DifferenceTerm received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/difference.rs::validate"
    )


@dataclass(init=False)
class ZeroDifferenceCertificate(_RustSurfaceObject):
    """Structural mirror of Rust ``ZeroDifferenceCertificate``."""

    difference_ref: Any = None
    checker_ref: Any = None
    replay_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("difference_ref", "checker_ref", "replay_ref")
        if len(args) > len(names):
            raise TypeError(
                "ZeroDifferenceCertificate received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class ContextualDifferenceWitness(_RustSurfaceObject):
    """Structural mirror of Rust ``ContextualDifferenceWitness``."""

    left_ref: Any = None
    right_ref: Any = None
    context_ref: Any = None
    before_difference_ref: Any = None
    after_difference_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "left_ref",
            "right_ref",
            "context_ref",
            "before_difference_ref",
            "after_difference_ref",
        )
        if len(args) > len(names):
            raise TypeError(
                "ContextualDifferenceWitness received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def is_failed_transport_witness(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_failed_transport_witness``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/difference.rs::is_failed_transport_witness"
    )


DifferenceError = Enum(
    "DifferenceError",
    {
        "MissingEndpoint": "MissingEndpoint",
        "MissingDifferenceObject": "MissingDifferenceObject",
        "MissingComputationReference": "MissingComputationReference",
        "MissingZeroCertificate": "MissingZeroCertificate",
    },
    type=str,
)
DifferenceError.__doc__ = "Structural mirror of Rust ``DifferenceError`` variants."


# END GENERATED RUST SURFACE
