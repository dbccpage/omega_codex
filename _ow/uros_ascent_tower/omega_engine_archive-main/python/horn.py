"""Structural Python mirror for ``omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs
# Rust sha256: 6b09a57d6a686ba5ac0d353e0229b8db8fc33ad58faa0ddd3c6a68541e0a31ec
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
class HornInclusion(_RustSurfaceObject):
    """Structural mirror of Rust ``HornInclusion``."""

    simplex: Any = None
    missing_face: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("simplex", "missing_face")
        if len(args) > len(names):
            raise TypeError("HornInclusion received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs::new"
    )


def dimension(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``dimension``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs::dimension"
    )


def missing_face(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``missing_face``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs::missing_face"
    )


def included_faces(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``included_faces``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/horn.rs::included_faces"
    )


@dataclass(init=False)
class HornFiller(_RustSurfaceObject):
    """Structural mirror of Rust ``HornFiller``."""

    horn: Any = None
    filler_id: Any = None
    certificate_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("horn", "filler_id", "certificate_ref")
        if len(args) > len(names):
            raise TypeError("HornFiller received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


HornError = Enum(
    "HornError",
    {
        "ZeroSimplexHasNoHorn": "ZeroSimplexHasNoHorn",
        "MissingFaceOutOfRange": "MissingFaceOutOfRange",
        "MissingFillerCertificate": "MissingFillerCertificate",
    },
    type=str,
)
HornError.__doc__ = "Structural mirror of Rust ``HornError`` variants."


# END GENERATED RUST SURFACE
