"""Homotopy n-Truncation."""

from __future__ import annotations
from dataclasses import dataclass


@dataclass
class TruncatedType:
    raw_type: str
    n: int  # -2: contractible, -1: proposition, 0: set, 1: 1-groupoid, etc.

    def is_contractible(self) -> bool:
        return self.n == -2

    def is_prop(self) -> bool:
        return self.n <= -1

    def is_set(self) -> bool:
        return self.n <= 0


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homotopy_type_theory/src/truncation.rs
# Rust sha256: bc2307054fa18b77938797e47e454cefacf1ab7a4cd3d540d6fb890a7d5c5c6f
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


TruncationLevel = Enum(
    "TruncationLevel",
    {
        "Contractible": "Contractible",
        "Proposition": "Proposition",
        "Set": "Set",
        "Groupoid": "Groupoid",
        "NType": "NType",
        "Untruncated": "Untruncated",
    },
    type=str,
)
TruncationLevel.__doc__ = "Structural mirror of Rust ``TruncationLevel`` variants."


TerminalOutcome = Enum(
    "TerminalOutcome",
    {
        "Authority": "Authority",
        "ScopedNegative": "ScopedNegative",
        "Refusal": "Refusal",
        "BudgetUnknown": "BudgetUnknown",
        "LiftRequired": "LiftRequired",
        "OracleNeeded": "OracleNeeded",
    },
    type=str,
)
TerminalOutcome.__doc__ = "Structural mirror of Rust ``TerminalOutcome`` variants."


def is_authority_bearing(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_authority_bearing``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/truncation.rs::is_authority_bearing"
    )


@dataclass(init=False)
class AuthorityType(_RustSurfaceObject):
    """Structural mirror of Rust ``AuthorityType``."""

    subject_ref: Any = None
    terminal: Any = None
    terminalization_proof_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("subject_ref", "terminal", "terminalization_proof_ref")
        if len(args) > len(names):
            raise TypeError("AuthorityType received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/truncation.rs::validate"
    )


@dataclass(init=False)
class RefusalType(_RustSurfaceObject):
    """Structural mirror of Rust ``RefusalType``."""

    subject_ref: Any = None
    terminal: Any = None
    terminalization_proof_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("subject_ref", "terminal", "terminalization_proof_ref")
        if len(args) > len(names):
            raise TypeError("RefusalType received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class DependentPacket(_RustSurfaceObject):
    """Structural mirror of Rust ``DependentPacket``."""

    layer: Any = None
    carrier_ref: Any = None
    candidate_family_ref: Any = None
    verifier_ref: Any = None
    terminalizer_ref: Any = None
    lift_discipline_ref: Any = None
    truncation: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "layer",
            "carrier_ref",
            "candidate_family_ref",
            "verifier_ref",
            "terminalizer_ref",
            "lift_discipline_ref",
            "truncation",
        )
        if len(args) > len(names):
            raise TypeError("DependentPacket received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


TruncationError = Enum(
    "TruncationError",
    {
        "MissingAuthorityReference": "MissingAuthorityReference",
        "TerminalIsNotAuthority": "TerminalIsNotAuthority",
        "TerminalIsNotRefusal": "TerminalIsNotRefusal",
        "IncompletePacket": "IncompletePacket",
    },
    type=str,
)
TruncationError.__doc__ = "Structural mirror of Rust ``TruncationError`` variants."


# END GENERATED RUST SURFACE
