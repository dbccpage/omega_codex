"""Homotopy cofiber sequence."""

from __future__ import annotations
from dataclasses import dataclass


@dataclass
class HomotopyCofiber:
    map_f: str
    cofiber_space: str


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_higher_category_theory/src/infinity_one/cofiber.rs
# Rust sha256: dcb4341f480c9dcb8f2280a7953893d75758428cf36b52e9f3d9e1a34f8fb587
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


ResidualStatus = Enum(
    "ResidualStatus",
    {
        "Exact": "Exact",
        "ClosedResidual": "ClosedResidual",
        "OpenResidual": "OpenResidual",
        "LiftRequired": "LiftRequired",
        "RefusedClosure": "RefusedClosure",
        "NoCofiber": "NoCofiber",
    },
    type=str,
)
ResidualStatus.__doc__ = "Structural mirror of Rust ``ResidualStatus`` variants."


@dataclass(init=False)
class CofiberSequence(_RustSurfaceObject):
    """Structural mirror of Rust ``CofiberSequence``."""

    layer: Any = None
    source: Any = None
    closure: Any = None
    closure_unit: Any = None
    residual: Any = None
    pushout: Any = None
    status: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "layer",
            "source",
            "closure",
            "closure_unit",
            "residual",
            "pushout",
            "status",
        )
        if len(args) > len(names):
            raise TypeError("CofiberSequence received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/infinity_one/cofiber.rs::validate"
    )


CofiberError = Enum(
    "CofiberError",
    {"Pushout": "Pushout", "ResidualStatusOutsideGtta": "ResidualStatusOutsideGtta"},
    type=str,
)
CofiberError.__doc__ = "Structural mirror of Rust ``CofiberError`` variants."


# END GENERATED RUST SURFACE
