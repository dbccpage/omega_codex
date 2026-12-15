"""Exact rational matrix (row-major Fraction), faithful to the Rust BasicMatrix<Q>.

All arithmetic is exact (Fraction), so rank, products, and the d1.d0 = 0 law are
decided without floating-point error -- matching the Rust nalgebra/rational path.
"""

from __future__ import annotations

from fractions import Fraction
from typing import List, Sequence

from .errors import DimensionMismatch


class QMatrix:
    __slots__ = ("rows", "cols", "data")

    def __init__(self, rows: int, cols: int, data: List[List[Fraction]]):
        self.rows = rows
        self.cols = cols
        self.data = data

    # -- constructors --------------------------------------------------------
    @classmethod
    def zero(cls, rows: int, cols: int) -> "QMatrix":
        return cls(rows, cols, [[Fraction(0)] * cols for _ in range(rows)])

    @classmethod
    def identity(cls, n: int) -> "QMatrix":
        m = cls.zero(n, n)
        for i in range(n):
            m.data[i][i] = Fraction(1)
        return m

    @classmethod
    def from_row_major(cls, rows: int, cols: int, flat: Sequence) -> "QMatrix":
        if len(flat) != rows * cols:
            raise DimensionMismatch(
                f"expected {rows * cols} entries for {rows}x{cols}, got {len(flat)}"
            )
        it = [Fraction(x) for x in flat]
        return cls(rows, cols, [it[r * cols : (r + 1) * cols] for r in range(rows)])

    # -- access --------------------------------------------------------------
    @property
    def shape(self):
        return (self.rows, self.cols)

    def as_flat(self) -> List[Fraction]:
        return [x for row in self.data for x in row]

    # -- algebra -------------------------------------------------------------
    def matmul(self, other: "QMatrix") -> "QMatrix":
        if self.cols != other.rows:
            raise DimensionMismatch(f"cannot multiply {self.shape} by {other.shape}")
        out = QMatrix.zero(self.rows, other.cols)
        for i in range(self.rows):
            ai = self.data[i]
            for k in range(self.cols):
                aik = ai[k]
                if aik == 0:
                    continue
                bk = other.data[k]
                oi = out.data[i]
                for j in range(other.cols):
                    oi[j] += aik * bk[j]
        return out

    def transpose(self) -> "QMatrix":
        return QMatrix(
            self.cols,
            self.rows,
            [[self.data[r][c] for r in range(self.rows)] for c in range(self.cols)],
        )

    def is_zero(self) -> bool:
        return all(x == 0 for row in self.data for x in row)

    def rank(self) -> int:
        """Exact rank via fraction Gaussian elimination."""
        m = [row[:] for row in self.data]
        rows, cols = self.rows, self.cols
        rank = 0
        pivot_row = 0
        for col in range(cols):
            piv = None
            for r in range(pivot_row, rows):
                if m[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            m[pivot_row], m[piv] = m[piv], m[pivot_row]
            pv = m[pivot_row][col]
            inv = Fraction(1) / pv
            m[pivot_row] = [x * inv for x in m[pivot_row]]
            for r in range(rows):
                if r != pivot_row and m[r][col] != 0:
                    factor = m[r][col]
                    m[r] = [a - factor * b for a, b in zip(m[r], m[pivot_row])]
            pivot_row += 1
            rank += 1
            if pivot_row == rows:
                break
        return rank

    def __eq__(self, other) -> bool:
        return (
            isinstance(other, QMatrix)
            and self.shape == other.shape
            and self.data == other.data
        )
