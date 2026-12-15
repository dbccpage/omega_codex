"""Limits and Cones in Categories."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict


@dataclass
class Cone:
    apex: str
    legs: Dict[str, str] = field(default_factory=dict)  # object -> morphism from apex


@dataclass
class Limit:
    cone: Cone
    universal_property: bool = True


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/limits.rs
# Rust sha256: 6de5773b4c19b0ee7fa30db052277165dbef3d54b2453e4db51ede1bb8463f7e
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any  # noqa: E402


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


LimitValidation = Enum(
    "LimitValidation",
    {
        "ConeApex": "ConeApex",
        "ConeLeg": "ConeLeg",
        "ConeCommutativity": "ConeCommutativity",
        "UniversalProperty": "UniversalProperty",
    },
    type=str,
)
LimitValidation.__doc__ = "Structural mirror of Rust ``LimitValidation`` variants."


def morphisms_between(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``morphisms_between``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::morphisms_between"
    )


@dataclass(init=False)
class DeclaredFiniteCone(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteCone``."""

    name: Any = None
    apex: Any = None
    legs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "apex", "legs")
        if len(args) > len(names):
            raise TypeError("DeclaredFiniteCone received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::new"
    )


def set_leg(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``set_leg``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::set_leg"
    )


def validate_cone(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_cone``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::validate_cone"
    )


@dataclass(init=False)
class DeclaredFiniteProduct(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteProduct``."""

    product_object: Any = None
    left_object: Any = None
    right_object: Any = None
    projection_left: Any = None
    projection_right: Any = None
    universal_witnesses: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "product_object",
            "left_object",
            "right_object",
            "projection_left",
            "projection_right",
            "universal_witnesses",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteProduct received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFiniteEqualizer(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteEqualizer``."""

    equalizer_object: Any = None
    source: Any = None
    target: Any = None
    morphism_f: Any = None
    morphism_g: Any = None
    equalizer_morphism: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "equalizer_object",
            "source",
            "target",
            "morphism_f",
            "morphism_g",
            "equalizer_morphism",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteEqualizer received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFinitePullback(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFinitePullback``."""

    pullback_object: Any = None
    left_source: Any = None
    right_source: Any = None
    morphism_f: Any = None
    morphism_g: Any = None
    projection_left: Any = None
    projection_right: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "pullback_object",
            "left_source",
            "right_source",
            "morphism_f",
            "morphism_g",
            "projection_left",
            "projection_right",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFinitePullback received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate_product(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_product``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::validate_product"
    )


def validate_equalizer(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_equalizer``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::validate_equalizer"
    )


def validate_pullback(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_pullback``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::validate_pullback"
    )


def check_terminal(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_terminal``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/limits.rs::check_terminal"
    )


# END GENERATED RUST SURFACE
