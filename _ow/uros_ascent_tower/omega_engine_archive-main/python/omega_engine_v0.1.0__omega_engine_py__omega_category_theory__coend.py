"""Structural Python mirror for ``omega_engine/crates/omega_category_theory/src/coend.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/coend.rs
# Rust sha256: bd54de1e88b05d63d07639d94617028f21ec40e77c0c30c2052aac29147b4db8
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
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
class DinaturalityWitness(_RustSurfaceObject):
    """Structural mirror of Rust ``DinaturalityWitness``."""

    morphism: Any = None
    source_object: Any = None
    target_object: Any = None
    forward_index: Any = None
    backward_index: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "morphism",
            "source_object",
            "target_object",
            "forward_index",
            "backward_index",
        )
        if len(args) > len(names):
            raise TypeError(
                "DinaturalityWitness received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class TaggedDiagonal(_RustSurfaceObject):
    """Structural mirror of Rust ``TaggedDiagonal``."""

    object: Any = None
    index: Any = None
    value: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("object", "index", "value")
        if len(args) > len(names):
            raise TypeError("TaggedDiagonal received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFiniteCoend(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteCoend``."""

    objects: Any = None
    contributions: Any = None
    classes: Any = None
    class_of: Any = None
    identifications: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("objects", "contributions", "classes", "class_of", "identifications")
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteCoend received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class CoendInput(_RustSurfaceObject):
    """Structural mirror of Rust ``CoendInput``."""

    objects: Any = None
    morphisms: Any = None
    diagonal: Any = None
    forward_action: Any = None
    backward_action: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "objects",
            "morphisms",
            "diagonal",
            "forward_action",
            "backward_action",
        )
        if len(args) > len(names):
            raise TypeError("CoendInput received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def compute(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/coend.rs::compute"
    )


def validate_coend_input(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_coend_input``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/coend.rs::validate_coend_input"
    )


def check_dinaturality(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_dinaturality``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/coend.rs::check_dinaturality"
    )


# END GENERATED RUST SURFACE
