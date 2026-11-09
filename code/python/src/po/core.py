"""Core types, exact rational float firewall, and ROP outcomes for Projection Obstruction.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Generic, Sequence, Tuple, TypeVar, Union

T = TypeVar("T")


class AuthorityEffect(str, Enum):
    NONE = "None"


class RefusalCode(str, Enum):
    INVALID_INPUT = "INVALID_INPUT"
    CERTIFICATE_MISMATCH = "CERTIFICATE_MISMATCH"
    BUDGET_EXHAUSTED = "BUDGET_EXHAUSTED"
    UNBOUNDED = "UNBOUNDED"
    NO_RULE = "NO_RULE"
    NOT_RETAINED = "NOT_RETAINED"
    SCOPE_VIOLATION = "SCOPE_VIOLATION"
    SLATER_VIOLATION = "SLATER_VIOLATION"
    NUMERICAL_REFUSAL = "NUMERICAL_REFUSAL"


@dataclass(frozen=True)
class Accepted(Generic[T]):
    value: T
    is_ok: bool = True
    authority_effect: AuthorityEffect = AuthorityEffect.NONE


@dataclass(frozen=True)
class Refused:
    code: RefusalCode
    message: str
    is_ok: bool = False


Outcome = Union[Accepted[T], Refused]


def require_int(val: object, role: str = "integer") -> int:
    """Validate that val is strictly an int and not a bool."""
    if isinstance(val, bool) or type(val).__name__ in ("bool", "bool_"):
        raise TypeError(f"Boolean rejected in numeric role '{role}': {val!r}")
    if not isinstance(val, int):
        raise TypeError(f"Non-integer rejected in numeric role '{role}': {type(val).__name__}")
    return val


def require_fraction(val: object, role: str = "rational") -> Fraction:
    """Validate that val is strictly int or Fraction and not float or bool."""
    if isinstance(val, bool) or type(val).__name__ in ("bool", "bool_"):
        raise TypeError(f"Boolean rejected in rational role '{role}': {val!r}")
    if isinstance(val, float) or type(val).__name__.startswith(("float", "Floating")):
        raise TypeError(f"Float rejected by firewall in rational role '{role}': {val!r}")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, Fraction):
        return val
    raise TypeError(f"Unsupported type for rational role '{role}': {type(val).__name__}")


def require_vector(vals: Sequence[object], role: str = "vector") -> tuple[Fraction, ...]:
    """Validate a sequence of rational values into a tuple of Fractions."""
    return tuple(require_fraction(v, f"{role}[{i}]") for i, v in enumerate(vals))


def require_matrix(rows: Sequence[Sequence[object]], role: str = "matrix") -> tuple[tuple[Fraction, ...], ...]:
    """Validate a 2D sequence of rational values into a tuple of Fraction tuples."""
    return tuple(require_vector(row, f"{role}[{r}]") for r, row in enumerate(rows))


@dataclass(frozen=True)
class GaussianRational:
    """Exact Gaussian rational number a + bi with a, b in Fraction."""

    real: Fraction
    imag: Fraction

    def __init__(self, real: object, imag: object = 0) -> None:
        object.__setattr__(self, "real", require_fraction(real, "real"))
        object.__setattr__(self, "imag", require_fraction(imag, "imag"))

    def __add__(self, other: object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            return GaussianRational(self.real + require_fraction(other), self.imag)
        if isinstance(other, GaussianRational):
            return GaussianRational(self.real + other.real, self.imag + other.imag)
        raise TypeError(f"Unsupported operand for +: GaussianRational and {type(other).__name__}")

    def __sub__(self, other: object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            return GaussianRational(self.real - require_fraction(other), self.imag)
        if isinstance(other, GaussianRational):
            return GaussianRational(self.real - other.real, self.imag - other.imag)
        raise TypeError(f"Unsupported operand for -: GaussianRational and {type(other).__name__}")

    def __mul__(self, other: object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            c = require_fraction(other)
            return GaussianRational(self.real * c, self.imag * c)
        if isinstance(other, GaussianRational):
            return GaussianRational(
                self.real * other.real - self.imag * other.imag,
                self.real * other.imag + self.imag * other.real,
            )
        raise TypeError(f"Unsupported operand for *: GaussianRational and {type(other).__name__}")

    def __truediv__(self, other: object) -> GaussianRational:
        if isinstance(other, (int, Fraction)):
            c = require_fraction(other)
            if c == 0:
                raise ZeroDivisionError("Division by zero rational")
            return GaussianRational(self.real / c, self.imag / c)
        if isinstance(other, GaussianRational):
            denom = other.norm_sq()
            if denom == 0:
                raise ZeroDivisionError("Division by zero Gaussian rational")
            return GaussianRational(
                (self.real * other.real + self.imag * other.imag) / denom,
                (self.imag * other.real - self.real * other.imag) / denom,
            )
        raise TypeError(f"Unsupported operand for /: GaussianRational and {type(other).__name__}")

    def __neg__(self) -> GaussianRational:
        return GaussianRational(-self.real, -self.imag)

    def conj(self) -> GaussianRational:
        return GaussianRational(self.real, -self.imag)

    def norm_sq(self) -> Fraction:
        return self.real * self.real + self.imag * self.imag


@dataclass(frozen=True)
class RationalMatrix:
    """Exact matrix over Fraction supporting Gaussian elimination, rank, and nullspace."""

    rows: int
    cols: int
    data: tuple[tuple[Fraction, ...], ...]

    def __post_init__(self) -> None:
        r = require_int(self.rows, "rows")
        c = require_int(self.cols, "cols")
        if r < 0 or c < 0:
            raise ValueError(f"Matrix dimensions must be non-negative: ({r}, {c})")
        if r != self.rows or c != self.cols:
            object.__setattr__(self, "rows", r)
            object.__setattr__(self, "cols", c)

    @classmethod
    def from_rows(cls, rows: Sequence[Sequence[object]]) -> RationalMatrix:
        grid = require_matrix(rows)
        num_rows = len(grid)
        num_cols = len(grid[0]) if num_rows > 0 else 0
        for r, row in enumerate(grid):
            if len(row) != num_cols:
                raise ValueError(f"Inconsistent column count at row {r}: {len(row)} != {num_cols}")
        return cls(rows=num_rows, cols=num_cols, data=grid)

    @classmethod
    def zeros(cls, rows: int, cols: int) -> RationalMatrix:
        r = require_int(rows, "rows")
        c = require_int(cols, "cols")
        if r < 0 or c < 0:
            raise ValueError(f"Matrix dimensions must be non-negative: ({r}, {c})")
        data = tuple(tuple(Fraction(0) for _ in range(c)) for _ in range(r))
        return cls(rows=r, cols=c, data=data)

    @classmethod
    def identity(cls, n: int) -> RationalMatrix:
        dim = require_int(n, "n")
        if dim < 0:
            raise ValueError(f"Matrix dimension must be non-negative: {dim}")
        data = tuple(
            tuple(Fraction(1) if i == j else Fraction(0) for j in range(dim))
            for i in range(dim)
        )
        return cls(rows=dim, cols=dim, data=data)

    def __getitem__(self, idx: Tuple[int, int]) -> Fraction:
        r, c = idx
        return self.data[r][c]

    def transpose(self) -> RationalMatrix:
        if self.rows == 0 or self.cols == 0:
            return RationalMatrix(self.cols, self.rows, ())
        trans = tuple(
            tuple(self.data[r][c] for r in range(self.rows))
            for c in range(self.cols)
        )
        return RationalMatrix(rows=self.cols, cols=self.rows, data=trans)

    def matmul(self, other: RationalMatrix) -> RationalMatrix:
        if self.cols != other.rows:
            raise ValueError(f"Matrix dimension mismatch: ({self.rows}x{self.cols}) and ({other.rows}x{other.cols})")
        res_data: list[list[Fraction]] = []
        for r in range(self.rows):
            row: list[Fraction] = []
            for c in range(other.cols):
                val = sum(self.data[r][k] * other.data[k][c] for k in range(self.cols))
                row.append(val)
            res_data.append(row)
        return RationalMatrix.from_rows(res_data)

    def matvec(self, vec: Sequence[object]) -> tuple[Fraction, ...]:
        qvec = require_vector(vec)
        if len(qvec) != self.cols:
            raise ValueError(f"Vector dimension mismatch: {len(qvec)} != {self.cols}")
        return tuple(sum(self.data[r][c] * qvec[c] for c in range(self.cols)) for r in range(self.rows))

    def rref(self) -> Tuple[RationalMatrix, int, list[int]]:
        """Compute Reduced Row Echelon Form (RREF), rank, and pivot columns."""
        if self.rows == 0 or self.cols == 0:
            return self, 0, []
        grid = [list(row) for row in self.data]
        pivot_cols: list[int] = []
        r = 0
        for c in range(self.cols):
            pivot_row = -1
            for i in range(r, self.rows):
                if grid[i][c] != 0:
                    pivot_row = i
                    break
            if pivot_row == -1:
                continue
            grid[r], grid[pivot_row] = grid[pivot_row], grid[r]
            pivot_val = grid[r][c]
            grid[r] = [val / pivot_val for val in grid[r]]
            for i in range(self.rows):
                if i != r and grid[i][c] != 0:
                    factor = grid[i][c]
                    grid[i] = [grid[i][k] - factor * grid[r][k] for k in range(self.cols)]
            pivot_cols.append(c)
            r += 1
            if r == self.rows:
                break
        return RationalMatrix.from_rows(grid), len(pivot_cols), pivot_cols

    def rank(self) -> int:
        _, rk, _ = self.rref()
        return rk

    def nullspace(self) -> list[tuple[Fraction, ...]]:
        """Compute exact rational basis for the null space (kernel)."""
        rref_mat, _, pivot_cols = self.rref()
        pivot_set = set(pivot_cols)
        free_cols = [c for c in range(self.cols) if c not in pivot_set]
        basis: list[tuple[Fraction, ...]] = []
        for free in free_cols:
            vec = [Fraction(0)] * self.cols
            vec[free] = Fraction(1)
            for r, piv in enumerate(pivot_cols):
                vec[piv] = -rref_mat.data[r][free]
            basis.append(tuple(vec))
        return basis
