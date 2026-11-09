"""Core types, exact rational float firewall, and ROP outcomes for WDP.

AuthorityEffect: None; not PROVED; exact rational carrier foundations.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Generic, Sequence, TypeVar, Union

T = TypeVar("T")


class AuthorityEffect(str, Enum):
    """Authority effect annotation."""
    NONE = "None"


class RefusalCode(str, Enum):
    """Categorical refusal codes for Railway-Oriented Programming (ROP)."""
    INVALID_INPUT = "INVALID_INPUT"
    CERTIFICATE_MISMATCH = "CERTIFICATE_MISMATCH"
    BUDGET_EXHAUSTED = "BUDGET_EXHAUSTED"
    UNBOUNDED = "UNBOUNDED"
    NO_RULE = "NO_RULE"
    NOT_RETAINED = "NOT_RETAINED"
    SCOPE_VIOLATION = "SCOPE_VIOLATION"


@dataclass(frozen=True)
class Accepted(Generic[T]):
    """Successful computation carrying result value."""
    value: T

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def authority_effect(self) -> AuthorityEffect:
        return AuthorityEffect.NONE


@dataclass(frozen=True)
class Refused:
    """Refused computation carrying error code and descriptive message."""
    code: RefusalCode
    message: str

    @property
    def is_ok(self) -> bool:
        return False



Outcome = Union[Accepted[T], Refused]


def require_int(val: object, role: str = "integer") -> int:
    """Strictly validate that an object is an integer and not a boolean or float."""
    if isinstance(val, bool):
        raise TypeError(f"Boolean rejected in numeric role '{role}': {val!r}")
    if not isinstance(val, int):
        raise TypeError(f"Non-integer rejected in numeric role '{role}': {type(val).__name__}")
    return val


def require_fraction(val: object, role: str = "rational") -> Fraction:
    """Strictly validate that an object is an exact rational or integer.

    Rejects floating-point numbers and booleans at runtime.
    """
    if isinstance(val, bool):
        raise TypeError(f"Boolean rejected in rational role '{role}': {val!r}")
    if isinstance(val, float):
        raise TypeError(f"Float rejected by firewall in rational role '{role}': {val!r}")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, Fraction):
        return val
    raise TypeError(f"Unsupported type for rational role '{role}': {type(val).__name__}")


def require_vector(vals: Sequence[object], role: str = "vector") -> tuple[Fraction, ...]:
    """Strictly validate that a sequence contains only exact rationals."""
    return tuple(require_fraction(v, f"{role}[{i}]") for i, v in enumerate(vals))


def require_matrix(rows: Sequence[Sequence[object]], role: str = "matrix") -> tuple[tuple[Fraction, ...], ...]:
    """Strictly validate that rows form a uniform rectangular matrix of exact rationals."""
    if not isinstance(rows, (list, tuple)):
        raise TypeError(f"Matrix role '{role}' must be a sequence of rows, got {type(rows).__name__}")
    if len(rows) == 0:
        return ()
    first_len = len(rows[0])
    res = []
    for r_idx, row in enumerate(rows):
        if not isinstance(row, (list, tuple)):
            raise TypeError(f"Row {r_idx} in '{role}' must be a sequence, got {type(row).__name__}")
        if len(row) != first_len:
            raise ValueError(f"Non-uniform row length in '{role}': expected {first_len}, got {len(row)} at row {r_idx}")
        res.append(tuple(require_fraction(v, f"{role}[{r_idx}][{c_idx}]") for c_idx, v in enumerate(row)))
    return tuple(res)


@dataclass(frozen=True)
class GaussianRational:
    """Exact Gaussian rational number z = re + i * im in Q(i)."""
    re: Fraction
    im: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "re", require_fraction(self.re, "GaussianRational.re"))
        object.__setattr__(self, "im", require_fraction(self.im, "GaussianRational.im"))

    @classmethod
    def from_parts(cls, re: object, im: object = 0) -> GaussianRational:
        """Construct GaussianRational from integers, fractions, or existing rationals."""
        return cls(require_fraction(re, "re"), require_fraction(im, "im"))

    def norm_sq(self) -> Fraction:
        """Compute exact field norm N(z) = re^2 + im^2 in Q."""
        return self.re * self.re + self.im * self.im

    def conj(self) -> GaussianRational:
        """Complex conjugate z* = re - i * im."""
        return GaussianRational(self.re, -self.im)

    def inverse(self) -> GaussianRational:
        """Field multiplicative inverse z^{-1} = z* / N(z) in Q(i)."""
        n = self.norm_sq()
        if n == 0:
            raise ZeroDivisionError("Cannot invert zero in Q(i)")
        return GaussianRational(self.re / n, -self.im / n)

    def __add__(self, other: GaussianRational | object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            other = GaussianRational.from_parts(other, 0)
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re + other.re, self.im + other.im)

    def __radd__(self, other: object) -> GaussianRational:
        return self.__add__(other)

    def __sub__(self, other: GaussianRational | object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            other = GaussianRational.from_parts(other, 0)
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re - other.re, self.im - other.im)

    def __rsub__(self, other: object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            return GaussianRational.from_parts(other, 0) - self
        return NotImplemented

    def __mul__(self, other: GaussianRational | object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            other = GaussianRational.from_parts(other, 0)
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __rmul__(self, other: object) -> GaussianRational:
        return self.__mul__(other)

    def __truediv__(self, other: GaussianRational | object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            other = GaussianRational.from_parts(other, 0)
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return self * other.inverse()

    def __neg__(self) -> GaussianRational:
        return GaussianRational(-self.re, -self.im)

    def __pos__(self) -> GaussianRational:
        return self

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction)):
            return self.im == 0 and self.re == require_fraction(other, "eq")
        if isinstance(other, GaussianRational):
            return self.re == other.re and self.im == other.im
        return False


def require_gaussian(val: object, role: str = "gaussian") -> GaussianRational:
    """Strictly validate and convert an object to exact GaussianRational."""
    if isinstance(val, bool):
        raise TypeError(f"Boolean rejected in gaussian role '{role}': {val!r}")
    if isinstance(val, float):
        raise TypeError(f"Float rejected in gaussian role '{role}': {val!r}")
    if isinstance(val, (int, Fraction)):
        return GaussianRational.from_parts(val, 0)
    if isinstance(val, GaussianRational):
        return val
    raise TypeError(f"Unsupported type for gaussian role '{role}': {type(val).__name__}")


def require_gaussian_matrix(rows: Sequence[Sequence[object]], role: str = "gmatrix") -> tuple[tuple[GaussianRational, ...], ...]:
    """Strictly validate uniform rectangular matrix of GaussianRational entries."""
    if not isinstance(rows, (list, tuple)):
        raise TypeError(f"GMatrix role '{role}' must be a sequence of rows, got {type(rows).__name__}")
    if len(rows) == 0:
        return ()
    first_len = len(rows[0])
    res = []
    for r_idx, row in enumerate(rows):
        if not isinstance(row, (list, tuple)):
            raise TypeError(f"Row {r_idx} in '{role}' must be a sequence, got {type(row).__name__}")
        if len(row) != first_len:
            raise ValueError(f"Non-uniform row length in '{role}': expected {first_len}, got {len(row)} at row {r_idx}")
        res.append(tuple(require_gaussian(v, f"{role}[{r_idx}][{c_idx}]") for c_idx, v in enumerate(row)))
    return tuple(res)
