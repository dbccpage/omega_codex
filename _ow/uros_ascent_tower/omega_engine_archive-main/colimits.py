"""Colimits and Cocones in Categories."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict


@dataclass
class Cocone:
    coapex: str
    legs: Dict[str, str] = field(default_factory=dict)


@dataclass
class Colimit:
    cocone: Cocone
    universal_property: bool = True


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/colimits.rs
# Rust sha256: d5e04e8e595e8cce4ca2ea2da6deab3e6fca38962245f79de2417185d51b44be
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


ColimitValidation = Enum(
    "ColimitValidation",
    {
        "CoconeNadir": "CoconeNadir",
        "CoconeLeg": "CoconeLeg",
        "CoconeCommutativity": "CoconeCommutativity",
        "CoconeUniversalProperty": "CoconeUniversalProperty",
    },
    type=str,
)
ColimitValidation.__doc__ = "Structural mirror of Rust ``ColimitValidation`` variants."


@dataclass(init=False)
class DeclaredFiniteCocone(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteCocone``."""

    name: Any = None
    nadir: Any = None
    legs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "nadir", "legs")
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteCocone received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::new"
    )


def set_leg(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``set_leg``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::set_leg"
    )


def validate_cocone(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_cocone``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::validate_cocone"
    )


@dataclass(init=False)
class DeclaredFiniteCoproduct(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteCoproduct``."""

    coproduct_object: Any = None
    left_object: Any = None
    right_object: Any = None
    injection_left: Any = None
    injection_right: Any = None
    universal_witnesses: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "coproduct_object",
            "left_object",
            "right_object",
            "injection_left",
            "injection_right",
            "universal_witnesses",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteCoproduct received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFiniteCoequalizer(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFiniteCoequalizer``."""

    coequalizer_object: Any = None
    source: Any = None
    target: Any = None
    morphism_f: Any = None
    morphism_g: Any = None
    coequalizer_morphism: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "coequalizer_object",
            "source",
            "target",
            "morphism_f",
            "morphism_g",
            "coequalizer_morphism",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFiniteCoequalizer received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DeclaredFinitePushout(_RustSurfaceObject):
    """Structural mirror of Rust ``DeclaredFinitePushout``."""

    pushout_object: Any = None
    left_target: Any = None
    right_target: Any = None
    morphism_f: Any = None
    morphism_g: Any = None
    injection_left: Any = None
    injection_right: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "pushout_object",
            "left_target",
            "right_target",
            "morphism_f",
            "morphism_g",
            "injection_left",
            "injection_right",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeclaredFinitePushout received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate_coproduct(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_coproduct``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::validate_coproduct"
    )


def validate_coequalizer(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_coequalizer``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::validate_coequalizer"
    )


def validate_pushout(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_pushout``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::validate_pushout"
    )


def check_initial(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``check_initial``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_category_theory/src/colimits.rs::check_initial"
    )


# END GENERATED RUST SURFACE
