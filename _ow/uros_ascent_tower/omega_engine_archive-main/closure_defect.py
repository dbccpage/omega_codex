"""Closure defect and boundary metrics in functional spaces."""

from __future__ import annotations
from dataclasses import dataclass


@dataclass
class ClosureDefect:
    defect_id: str
    norm_val: float
    boundary_dimension: int
    is_closed: bool

    def is_admissible(self, max_norm: float = 1e-5) -> bool:
        return self.norm_val <= max_norm


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_functional/src/closure_defect.rs
# Rust sha256: c79d05dcb91a56196cb4d59d064881a7308b5a248b9d3e5e412d9d202a5f0c3f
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
class DisplayScalar(_RustSurfaceObject):
    """Structural mirror of Rust ``DisplayScalar``."""

    exact_string: Any = None
    approx_f64: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("exact_string", "approx_f64")
        if len(args) > len(names):
            raise TypeError("DisplayScalar received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


DisplayConversionError = Enum(
    "DisplayConversionError",
    {"FloatConversionFailed": "FloatConversionFailed"},
    type=str,
)
DisplayConversionError.__doc__ = (
    "Structural mirror of Rust ``DisplayConversionError`` variants."
)


@dataclass(init=False)
class ClosureDefectDisplay(_RustSurfaceObject):
    """Structural mirror of Rust ``ClosureDefectDisplay``."""

    value: Any = None
    coboundary: Any = None
    carrier_hash: Any = None
    replay_hash: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value", "coboundary", "carrier_hash", "replay_hash")
        if len(args) > len(names):
            raise TypeError(
                "ClosureDefectDisplay received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def try_from_verified(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_verified``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_functional/src/closure_defect.rs::try_from_verified"
    )


def value(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``value``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_functional/src/closure_defect.rs::value"
    )


def coboundary(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``coboundary``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_functional/src/closure_defect.rs::coboundary"
    )


@dataclass(init=False)
class UntrustedClosureDefectDto(_RustSurfaceObject):
    """Structural mirror of Rust ``UntrustedClosureDefectDto``."""

    value: Any = None
    coboundary: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value", "coboundary")
        if len(args) > len(names):
            raise TypeError(
                "UntrustedClosureDefectDto received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


# END GENERATED RUST SURFACE
