"""Structural Python mirror for ``omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs
# Rust sha256: e5bae803520cebb144c215990ebad28b468f4df4bd24376d9797710aa676126d
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any, Protocol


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


MatrixError = Enum(
    "MatrixError",
    {
        "DimensionOverflow": "DimensionOverflow",
        "IndexOverflow": "IndexOverflow",
        "ShapeMismatch": "ShapeMismatch",
        "DimensionMismatch": "DimensionMismatch",
        "IndexOutOfBounds": "IndexOutOfBounds",
        "AllocationLimitExceeded": "AllocationLimitExceeded",
        "InvalidOperation": "InvalidOperation",
    },
    type=str,
)
MatrixError.__doc__ = "Structural mirror of Rust ``MatrixError`` variants."


class Numeric(Protocol):
    """Structural protocol for Rust trait ``Numeric``."""

    pass


class CheckedNumeric(Protocol):
    """Structural protocol for Rust trait ``CheckedNumeric``."""

    pass


CheckedMatrixError = Enum(
    "CheckedMatrixError", {"Matrix": "Matrix", "Scalar": "Scalar"}, type=str
)
CheckedMatrixError.__doc__ = (
    "Structural mirror of Rust ``CheckedMatrixError`` variants."
)


@dataclass(init=False)
class RatioNeverError(_RustSurfaceObject):
    """Structural mirror of Rust ``RatioNeverError``."""

    value: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value",)
        if len(args) > len(names):
            raise TypeError("RatioNeverError received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class BasicMatrix(_RustSurfaceObject):
    """Structural mirror of Rust ``BasicMatrix``."""

    rows: Any = None
    cols: Any = None
    data: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("rows", "cols", "data")
        if len(args) > len(names):
            raise TypeError("BasicMatrix received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def from_row_major(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_row_major``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::from_row_major"
    )


def from_row_major_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_row_major_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::from_row_major_with_limit"
    )


def try_from_fn(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_fn``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_from_fn"
    )


def try_from_fn_result(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_fn_result``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_from_fn_result"
    )


def try_from_fn_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_fn_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_from_fn_with_limit"
    )


def try_from_fn_result_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_fn_result_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_from_fn_result_with_limit"
    )


def shape(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``shape``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::shape"
    )


def rows(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``rows``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::rows"
    )


def cols(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``cols``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::cols"
    )


def as_slice(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``as_slice``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::as_slice"
    )


def to_nalgebra(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``to_nalgebra``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::to_nalgebra"
    )


def from_nalgebra(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_nalgebra``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::from_nalgebra"
    )


def get(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``get``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::get"
    )


def set(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``set``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::set"
    )


def try_transpose(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_transpose``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_transpose"
    )


def map(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``map``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::map"
    )


def try_map(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_map``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::try_map"
    )


def zero(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``zero``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::zero"
    )


def mul(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``mul``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::mul"
    )


def mul_vec(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``mul_vec``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::mul_vec"
    )


def add(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::add"
    )


def sub(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``sub``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::sub"
    )


def checked_add(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_add``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_add"
    )


def checked_sub(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_sub``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_sub"
    )


def checked_mul(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_mul``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_mul"
    )


def checked_mul_vec(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_mul_vec``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_mul_vec"
    )


def checked_add_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_add_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_add_with_limit"
    )


def checked_sub_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_sub_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_sub_with_limit"
    )


def checked_mul_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_mul_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_mul_with_limit"
    )


def checked_mul_vec_with_limit(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``checked_mul_vec_with_limit``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_linear_algebra/src/backend/basic_matrix.rs::checked_mul_vec_with_limit"
    )


# END GENERATED RUST SURFACE
