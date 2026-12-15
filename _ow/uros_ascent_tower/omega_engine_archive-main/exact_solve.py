"""Exact image-membership and preimage witness over the rationals.

The one primitive both finite-shadow gates need: given a rational matrix ``M``
and a vector ``z``, decide ``z in im(M)`` *exactly* (no float), and return a
preimage witness ``x`` with ``M x = z`` when it holds.

Decision is by rank: ``z in im(M)  <=>  rank([M | z]) == rank(M)``.
The witness is recovered by reduced-row-echelon back-substitution on ``[M | z]``.

All arithmetic is :class:`fractions.Fraction` via :class:`QMatrix`, matching the
Rust rational path. Reused by ``omega_sheaf_theory/cech_gate.py`` (Cech H^1
coboundary test) and ``omega_higher_category_theory/transport_cone.py``
(``q_F`` transport obstruction).
"""

from __future__ import annotations

from fractions import Fraction
from typing import List, Optional, Sequence, Tuple

from .qmatrix import QMatrix
from .errors import DimensionMismatch


def _column_vector(z: Sequence) -> List[Fraction]:
    return [Fraction(x) for x in z]


def rank_of(m: QMatrix) -> int:
    """Exact rank (delegates to the canonical :meth:`QMatrix.rank`)."""
    return m.rank()


def in_image(m: QMatrix, z: Sequence) -> bool:
    """Exact test ``z in im(M)`` via ``rank([M|z]) == rank(M)``."""
    z = _column_vector(z)
    if len(z) != m.rows:
        raise DimensionMismatch(
            f"target vector length {len(z)} != matrix rows {m.rows}"
        )
    augmented = QMatrix(
        m.rows,
        m.cols + 1,
        [m.data[r][:] + [z[r]] for r in range(m.rows)],
    )
    return augmented.rank() == m.rank()


def solve(m: QMatrix, z: Sequence) -> Optional[List[Fraction]]:
    """Return an exact preimage ``x`` with ``M x = z``, or ``None`` if none.

    When a solution exists it is unique up to ``ker(M)``; this returns the
    particular solution with free variables set to zero (RREF back-substitution).
    """
    z = _column_vector(z)
    if len(z) != m.rows:
        raise DimensionMismatch(
            f"target vector length {len(z)} != matrix rows {m.rows}"
        )
    rows, cols = m.rows, m.cols
    # Augmented working copy [M | z].
    aug: List[List[Fraction]] = [m.data[r][:] + [z[r]] for r in range(rows)]

    pivot_cols: List[int] = []
    pivot_row = 0
    for col in range(cols):
        piv = None
        for r in range(pivot_row, rows):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        aug[pivot_row], aug[piv] = aug[piv], aug[pivot_row]
        inv = Fraction(1) / aug[pivot_row][col]
        aug[pivot_row] = [x * inv for x in aug[pivot_row]]
        for r in range(rows):
            if r != pivot_row and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [a - factor * b for a, b in zip(aug[r], aug[pivot_row])]
        pivot_cols.append(col)
        pivot_row += 1
        if pivot_row == rows:
            break

    # Inconsistency: a pivot in the augmented (z) column means no solution.
    for r in range(rows):
        if all(aug[r][c] == 0 for c in range(cols)) and aug[r][cols] != 0:
            return None

    x = [Fraction(0)] * cols
    for i, col in enumerate(pivot_cols):
        x[col] = aug[i][cols]
    return x


def solve_witness(m: QMatrix, z: Sequence) -> Tuple[bool, Optional[List[Fraction]]]:
    """Convenience: ``(in_image, witness_or_None)`` in one exact pass."""
    x = solve(m, z)
    return (x is not None, x)
