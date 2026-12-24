"""Exact carriers for the Everett, slit, and WDP controls.

Stdlib only. Rational entries are ``int`` or ``Fraction``. A ``bool`` is refused
because ``bool`` subclasses ``int``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping, Sequence


def require_rational(value: int | Fraction, label: str = "value") -> Fraction:
    """Return ``value`` as a ``Fraction``. Refuse ``bool`` and every other type."""
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{label} must be int or Fraction, got {type(value).__name__}")
    return Fraction(value)


def require_non_bool_int(value: int, label: str) -> int:
    """Return ``value`` when it is an ``int`` and not a ``bool``."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{label} must be an int (non-bool), got {type(value).__name__}")
    return value


def _nonnegative_quadratic(re: Fraction, sq: Fraction, radicand: int) -> bool:
    """Identity embedding ``re + sq * sqrt(radicand) >= 0`` by comparing squares."""
    if sq == 0:
        return re >= 0
    if re >= 0 and sq >= 0:
        return True
    if re < 0 and sq < 0:
        return False
    left = re * re
    right = Fraction(radicand) * sq * sq
    if re >= 0 and sq < 0:
        return left >= right
    return left <= right


@dataclass(frozen=True)
class QSqrt2:
    """Exact element ``a + b√2`` with rational coordinates."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", require_rational(self.a, "a"))
        object.__setattr__(self, "b", require_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> QSqrt2:
        return cls(require_rational(a, "a"), require_rational(b, "b"))

    def __add__(self, other: object) -> QSqrt2:
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> QSqrt2:
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: object) -> QSqrt2:
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def galois_conjugate(self) -> QSqrt2:
        """Apply ``σ`` with ``σ(√2) = -√2``."""
        return QSqrt2(self.a, -self.b)

    def __truediv__(self, other: object) -> QSqrt2:
        if not isinstance(other, QSqrt2):
            return NotImplemented
        denom = other.a * other.a - 2 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(2))")
        num = self * other.galois_conjugate()
        return QSqrt2(num.a / denom, num.b / denom)

    def is_rational(self) -> bool:
        return self.b == 0


@dataclass(frozen=True)
class QSqrt5:
    """Exact element ``a + b√5`` with rational coordinates."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", require_rational(self.a, "a"))
        object.__setattr__(self, "b", require_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> QSqrt5:
        return cls(require_rational(a, "a"), require_rational(b, "b"))

    def __add__(self, other: object) -> QSqrt5:
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> QSqrt5:
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __neg__(self) -> QSqrt5:
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, other: object) -> QSqrt5:
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def galois_conjugate(self) -> QSqrt5:
        return QSqrt5(self.a, -self.b)

    def __truediv__(self, other: object) -> QSqrt5:
        if not isinstance(other, QSqrt5):
            return NotImplemented
        denom = other.a * other.a - 5 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(5))")
        num = self * other.galois_conjugate()
        return QSqrt5(num.a / denom, num.b / denom)

    def is_rational(self) -> bool:
        return self.b == 0


def in_unit_interval(value: QSqrt2) -> bool:
    """Whether the identity embedding of ``value`` lies in ``[0, 1]``."""
    upper = QSqrt2.of(1) - value
    return _nonnegative_quadratic(value.a, value.b, 2) and _nonnegative_quadratic(upper.a, upper.b, 2)


def rational_root_candidates_5x2_5x_1() -> tuple[tuple[Fraction, Fraction], ...]:
    """Evaluate ``5x² - 5x + 1`` on the rational-root candidates ``±1, ±1/5``."""
    candidates = (Fraction(1), Fraction(-1), Fraction(1, 5), Fraction(-1, 5))
    return tuple((cand, 5 * cand * cand - 5 * cand + 1) for cand in candidates)


@dataclass(frozen=True)
class GaussianRational:
    """Exact element ``re + im·i`` of ``Q(i)``."""

    re: Fraction
    im: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "re", require_rational(self.re, "re"))
        object.__setattr__(self, "im", require_rational(self.im, "im"))

    @classmethod
    def of(cls, re: int | Fraction, im: int | Fraction = 0) -> GaussianRational:
        return cls(require_rational(re, "re"), require_rational(im, "im"))

    def __add__(self, other: object) -> GaussianRational:
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re + other.re, self.im + other.im)

    def __sub__(self, other: object) -> GaussianRational:
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re - other.re, self.im - other.im)

    def __neg__(self) -> GaussianRational:
        return GaussianRational(-self.re, -self.im)

    def __mul__(self, other: object) -> GaussianRational:
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> GaussianRational:
        return GaussianRational(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im


@dataclass(frozen=True)
class TermsRecord:
    """Supplied terms (``holds_on``) and excluded conflations for one stage."""

    stage_id: str
    holds_on: tuple[str, ...]
    supplied_inputs: tuple[str, ...]
    derived_outputs: tuple[str, ...]
    refused_conflations: tuple[str, ...]


@dataclass(frozen=True)
class SignedCompletion:
    """Formal signed completion of a finite multiset, reduced in ``Z^(X)``."""

    pos: Mapping[str, int]
    neg: Mapping[str, int]

    def __post_init__(self) -> None:
        for label, mapping in (("pos", self.pos), ("neg", self.neg)):
            for key, val in mapping.items():
                checked = require_non_bool_int(val, f"{label}[{key!r}]")
                if checked < 0:
                    raise ValueError(f"{label}[{key!r}] must be non-negative, got {checked}")

    def support(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.pos) | set(self.neg)))

    def to_signed_dict(self) -> dict[str, int]:
        result: dict[str, int] = {}
        for key in self.support():
            coeff = self.pos.get(key, 0) - self.neg.get(key, 0)
            if coeff != 0:
                result[key] = coeff
        return result


Mat = tuple[tuple[Fraction, ...], ...]


def _as_matrix(rows: Sequence[Sequence[int | Fraction]], label: str) -> Mat:
    if not rows or not rows[0]:
        raise ValueError(f"{label} must be non-empty")
    width = len(rows[0])
    parsed: list[tuple[Fraction, ...]] = []
    for r_idx, row in enumerate(rows):
        if len(row) != width:
            raise ValueError(f"{label} row {r_idx} width mismatch")
        parsed.append(tuple(require_rational(entry, f"{label}[{r_idx}][{c_idx}]") for c_idx, entry in enumerate(row)))
    return tuple(parsed)


def mat_add(left: Mat, right: Mat) -> Mat:
    if len(left) != len(right) or len(left[0]) != len(right[0]):
        raise ValueError("matrix shapes differ")
    return tuple(
        tuple(left[i][j] + right[i][j] for j in range(len(left[0])))
        for i in range(len(left))
    )


def mat_sub(left: Mat, right: Mat) -> Mat:
    if len(left) != len(right) or len(left[0]) != len(right[0]):
        raise ValueError("matrix shapes differ")
    return tuple(
        tuple(left[i][j] - right[i][j] for j in range(len(left[0])))
        for i in range(len(left))
    )


def mat_mul(left: Mat, right: Mat) -> Mat:
    if len(left[0]) != len(right):
        raise ValueError("inner dimensions differ")
    inner = len(right)
    return tuple(
        tuple(
            sum((left[i][k] * right[k][j] for k in range(inner)), Fraction(0))
            for j in range(len(right[0]))
        )
        for i in range(len(left))
    )


def mat_transpose(matrix: Mat) -> Mat:
    return tuple(tuple(matrix[r][c] for r in range(len(matrix))) for c in range(len(matrix[0])))


def mat_scale(scalar: int | Fraction, matrix: Mat) -> Mat:
    factor = require_rational(scalar, "scalar")
    return tuple(tuple(factor * entry for entry in row) for row in matrix)


def identity(size: int) -> Mat:
    n = require_non_bool_int(size, "size")
    if n <= 0:
        raise ValueError("identity size must be positive")
    return tuple(
        tuple(Fraction(1 if r == c else 0) for c in range(n))
        for r in range(n)
    )


def commutator(generator: Mat, operand: Mat) -> Mat:
    """``δ(A) = HA - AH`` on rational matrices."""
    return mat_sub(mat_mul(generator, operand), mat_mul(operand, generator))
