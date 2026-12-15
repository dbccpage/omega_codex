"""Structural Python mirror for ``omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs
# Rust sha256: 3430c4aa45721feb44831bf16ca164ba40a4b76a9453ed7d44f2f3b2ddecf9c0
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
class DeltaObject(_RustSurfaceObject):
    """Structural mirror of Rust ``DeltaObject``."""

    n: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("n",)
        if len(args) > len(names):
            raise TypeError("DeltaObject received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::new"
    )


def dimension(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``dimension``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::dimension"
    )


def cardinality(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``cardinality``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::cardinality"
    )


@dataclass(init=False)
class DeltaMorphism(_RustSurfaceObject):
    """Structural mirror of Rust ``DeltaMorphism``."""

    source: Any = None
    target: Any = None
    image: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("source", "target", "image")
        if len(args) > len(names):
            raise TypeError("DeltaMorphism received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def identity(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``identity``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::identity"
    )


def coface(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``coface``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::coface"
    )


def source(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``source``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::source"
    )


def target(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``target``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::target"
    )


def image(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``image``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/simplicial/simplex.rs::image"
    )


SimplexError = Enum(
    "SimplexError",
    {
        "WrongImageLength": "WrongImageLength",
        "ImageOutOfRange": "ImageOutOfRange",
        "NotOrderPreserving": "NotOrderPreserving",
        "InvalidFace": "InvalidFace",
    },
    type=str,
)
SimplexError.__doc__ = "Structural mirror of Rust ``SimplexError`` variants."


# END GENERATED RUST SURFACE
