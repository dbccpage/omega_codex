"""Homotopy Pushout."""

from __future__ import annotations
from dataclasses import dataclass


@dataclass
class HomotopyPushout:
    top_left: str
    top_right: str
    bottom_left: str
    pushout_object: str


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_higher_category_theory/src/infinity_one/pushout.rs
# Rust sha256: c6d771b9466116fa1df18fede41f057bba1375933d411cb91d71e97e3d10d37c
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


@dataclass(init=False)
class PushoutSquare(_RustSurfaceObject):
    """Structural mirror of Rust ``PushoutSquare``."""

    span_left: Any = None
    span_right: Any = None
    leg_left: Any = None
    leg_right: Any = None
    apex: Any = None
    certificate_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "span_left",
            "span_right",
            "leg_left",
            "leg_right",
            "apex",
            "certificate_ref",
        )
        if len(args) > len(names):
            raise TypeError("PushoutSquare received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/infinity_one/pushout.rs::validate"
    )


PushoutError = Enum(
    "PushoutError", {"MissingPushoutCertificate": "MissingPushoutCertificate"}, type=str
)
PushoutError.__doc__ = "Structural mirror of Rust ``PushoutError`` variants."


# END GENERATED RUST SURFACE
