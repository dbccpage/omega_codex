"""Exact algebraic field arithmetic over Q, Q(i), Q(sqrt(2)), and Q(sqrt(5))."""

from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Sequence, Tuple

def _repo_root() -> Path:
    for parent in Path(__file__).resolve().parents:
        if (parent / "experiments" / "ana_001_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
            return parent
    raise RuntimeError("repository root not found above this file")


_DYN_CODE_ROOT = _repo_root() / "experiments" / "ana_001_to_dynamics" / "code"
if str(_DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_DYN_CODE_ROOT))

from dynamics_derivation.observer_pairing_and_j import GaussianRational  # noqa: E402
from dynamics_derivation.u0_comparison import _require_exact_rational  # noqa: E402


@dataclass(frozen=True)
class QSqrt2:
    """Exact element a + b*sqrt(2) with rational a, b."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _require_exact_rational(self.a, "a"))
        object.__setattr__(self, "b", _require_exact_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> "QSqrt2":
        return cls(_require_exact_rational(a, "a"), _require_exact_rational(b, "b"))

    def __add__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt2":
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __truediv__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        denom = other.a * other.a - 2 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(2))")
        num = self * other.galois_conjugate()
        return QSqrt2(num.a / denom, num.b / denom)

    def galois_conjugate(self) -> "QSqrt2":
        """Apply sigma: sqrt(2) -> -sqrt(2)."""
        return QSqrt2(self.a, -self.b)

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(2.0)


@dataclass(frozen=True)
class QSqrt5:
    """Exact element a + b*sqrt(5) with rational a, b."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _require_exact_rational(self.a, "a"))
        object.__setattr__(self, "b", _require_exact_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> "QSqrt5":
        return cls(_require_exact_rational(a, "a"), _require_exact_rational(b, "b"))

    def __add__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt5":
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def galois_conjugate(self) -> "QSqrt5":
        """Apply sigma: sqrt(5) -> -sqrt(5)."""
        return QSqrt5(self.a, -self.b)

    def __truediv__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        denom = other.a * other.a - 5 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(5))")
        num = self * other.galois_conjugate()
        return QSqrt5(num.a / denom, num.b / denom)

    def is_rational(self) -> bool:
        return self.b == 0

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(5.0)


def rational_root_candidates_5x2_5x_1() -> Tuple[Tuple[Fraction, Fraction], ...]:
    """Evaluate 5x^2 - 5x + 1 on all rational root theorem candidates (+-1, +-1/5)."""
    candidates = (Fraction(1), Fraction(-1), Fraction(1, 5), Fraction(-1, 5))
    return tuple((cand, 5 * cand * cand - 5 * cand + 1) for cand in candidates)


def apply_matrix_qi(
    matrix: Sequence[Sequence[GaussianRational]],
    vec: Sequence[GaussianRational],
) -> Tuple[GaussianRational, ...]:
    """Exact matrix-vector product over Q(i)."""
    return tuple(
        sum((row[j] * vec[j] for j in range(len(vec))), GaussianRational.of(0))
        for row in matrix
    )


def mat_mul_qi(
    left: Sequence[Sequence[GaussianRational]],
    right: Sequence[Sequence[GaussianRational]],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    """Exact matrix-matrix product over Q(i)."""
    n = len(left)
    m = len(right[0])
    inner = len(right)
    return tuple(
        tuple(
            sum((left[i][k] * right[k][j] for k in range(inner)), GaussianRational.of(0))
            for j in range(m)
        )
        for i in range(n)
    )


def inner_product_qi(
    bra: Sequence[GaussianRational],
    ket: Sequence[GaussianRational],
) -> GaussianRational:
    """Hermitian inner product <bra|ket> = sum_i conj(bra_i) * ket_i over Q(i)."""
    if len(bra) != len(ket):
        raise ValueError("vector length mismatch in inner_product_qi")
    return sum((b.conj() * k for b, k in zip(bra, ket)), GaussianRational.of(0))
