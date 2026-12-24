"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/sheaf/types.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/sheaf/types.rs
# Rust sha256: e671ac709681fea6370fc2b3ade28e5e774028ce2a6b76d85c8777c22ba715cb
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
class LocalSection(_RustSurfaceObject):
    """Structural mirror of Rust ``LocalSection``."""

    domain_id: Any = None
    assignment: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("domain_id", "assignment")
        if len(args) > len(names):
            raise TypeError("LocalSection received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class RestrictionCheck(_RustSurfaceObject):
    """Structural mirror of Rust ``RestrictionCheck``."""

    overlap_id: Any = None
    compatible: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("overlap_id", "compatible")
        if len(args) > len(names):
            raise TypeError("RestrictionCheck received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


GluingStatus = Enum(
    "GluingStatus",
    {
        "GlobalSectionVerified": "GlobalSectionVerified",
        "CompatibilityDefect": "CompatibilityDefect",
        "Undetermined": "Undetermined",
    },
    type=str,
)
GluingStatus.__doc__ = "Structural mirror of Rust ``GluingStatus`` variants."


@dataclass(init=False)
class OverlapCycle(_RustSurfaceObject):
    """Structural mirror of Rust ``OverlapCycle``."""

    cycle_id: Any = None
    overlap_ids: Any = None
    transition_product: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("cycle_id", "overlap_ids", "transition_product")
        if len(args) > len(names):
            raise TypeError("OverlapCycle received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


ExactnessMode = Enum(
    "ExactnessMode", {"SingleFace": "SingleFace", "FaceChain": "FaceChain"}, type=str
)
ExactnessMode.__doc__ = "Structural mirror of Rust ``ExactnessMode`` variants."


# END GENERATED RUST SURFACE
