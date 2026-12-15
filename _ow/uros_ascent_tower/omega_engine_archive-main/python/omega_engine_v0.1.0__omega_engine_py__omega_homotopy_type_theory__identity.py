"""HoTT Identity Types a =_A b and Path Operations."""

from __future__ import annotations
from dataclasses import dataclass
from typing import Any


@dataclass
class IdentityPath:
    type_A: str
    source_a: Any
    target_b: Any
    is_refl: bool = False


def refl(type_A: str, a: Any) -> IdentityPath:
    """Reflexivity path refl_a : a =_A a."""
    return IdentityPath(type_A=type_A, source_a=a, target_b=a, is_refl=True)


def sym(p: IdentityPath) -> IdentityPath:
    """Symmetry map: a = b -> b = a."""
    return IdentityPath(
        type_A=p.type_A, source_a=p.target_b, target_b=p.source_a, is_refl=p.is_refl
    )


def trans(p: IdentityPath, q: IdentityPath) -> IdentityPath:
    """Transitivity map: a = b and b = c -> a = c."""
    if p.target_b != q.source_a:
        raise ValueError(
            f"Path composition endpoint mismatch: {p.target_b} != {q.source_a}"
        )
    return IdentityPath(
        type_A=p.type_A,
        source_a=p.source_a,
        target_b=q.target_b,
        is_refl=p.is_refl and q.is_refl,
    )


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homotopy_type_theory/src/identity.rs
# Rust sha256: bbf650f3772ceb0f32c9c34998e6d52e2656258f8bb932a763104804336d8afd
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402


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
class TypeId(_RustSurfaceObject):
    """Structural mirror of Rust ``TypeId``."""

    type_id: Any = None
    left: Any = None
    right: Any = None
    difference: Any = None
    zero_certificate: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("type_id", "left", "right", "difference", "zero_certificate")
        if len(args) > len(names):
            raise TypeError("TypeId received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class TermId(_RustSurfaceObject):
    """Structural mirror of Rust ``TermId``."""

    type_id: Any = None
    left: Any = None
    right: Any = None
    difference: Any = None
    zero_certificate: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("type_id", "left", "right", "difference", "zero_certificate")
        if len(args) > len(names):
            raise TypeError("TermId received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class IdentityType(_RustSurfaceObject):
    """Structural mirror of Rust ``IdentityType``."""

    type_id: Any = None
    left: Any = None
    right: Any = None
    difference: Any = None
    zero_certificate: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("type_id", "left", "right", "difference", "zero_certificate")
        if len(args) > len(names):
            raise TypeError("IdentityType received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/identity.rs::validate"
    )


@dataclass(init=False)
class Transport(_RustSurfaceObject):
    """Structural mirror of Rust ``Transport``."""

    path_ref: Any = None
    family_ref: Any = None
    input_term: Any = None
    output_term: Any = None
    transport_certificate_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "path_ref",
            "family_ref",
            "input_term",
            "output_term",
            "transport_certificate_ref",
        )
        if len(args) > len(names):
            raise TypeError("Transport received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class TransportAuth(_RustSurfaceObject):
    """Structural mirror of Rust ``TransportAuth``."""

    morphism_ref: Any = None
    source_identity_ref: Any = None
    target_identity_ref: Any = None
    chi_ref: Any = None
    loss_ledger_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "morphism_ref",
            "source_identity_ref",
            "target_identity_ref",
            "chi_ref",
            "loss_ledger_ref",
        )
        if len(args) > len(names):
            raise TypeError("TransportAuth received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


IdentityError = Enum(
    "IdentityError",
    {
        "MissingTypeOrTerm": "MissingTypeOrTerm",
        "DifferenceCertificateMismatch": "DifferenceCertificateMismatch",
        "MissingTransportReference": "MissingTransportReference",
        "Difference": "Difference",
    },
    type=str,
)
IdentityError.__doc__ = "Structural mirror of Rust ``IdentityError`` variants."


# END GENERATED RUST SURFACE
