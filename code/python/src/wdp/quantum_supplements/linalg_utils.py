"""Linear algebra utilities over exact Gaussian rationals and rationals for WDP.

AuthorityEffect: None; exact constructive rational operations.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ..core import GaussianRational, require_gaussian, require_gaussian_matrix

GMatrix = tuple[tuple[GaussianRational, ...], ...]


def gmat_zeros(rows: int, cols: int) -> GMatrix:
    zero = GaussianRational.from_parts(0, 0)
    return tuple(tuple(zero for _ in range(cols)) for _ in range(rows))


def gmat_eye(n: int) -> GMatrix:
    zero = GaussianRational.from_parts(0, 0)
    one = GaussianRational.from_parts(1, 0)
    return tuple(tuple(one if i == j else zero for j in range(n)) for i in range(n))


def gmat_dagger(A: Sequence[Sequence[object]]) -> GMatrix:
    mat = require_gaussian_matrix(A, "gmat_dagger")
    if not mat:
        return ()
    rows = len(mat)
    cols = len(mat[0])
    return tuple(tuple(mat[r][c].conj() for r in range(rows)) for c in range(cols))


def gmat_add(A: Sequence[Sequence[object]], B: Sequence[Sequence[object]]) -> GMatrix:
    mat_a = require_gaussian_matrix(A, "A")
    mat_b = require_gaussian_matrix(B, "B")
    if len(mat_a) != len(mat_b) or (mat_a and len(mat_a[0]) != len(mat_b[0])):
        raise ValueError(f"Matrix dimension mismatch in addition: {len(mat_a)}x{len(mat_a[0]) if mat_a else 0} vs {len(mat_b)}x{len(mat_b[0]) if mat_b else 0}")
    return tuple(
        tuple(mat_a[i][j] + mat_b[i][j] for j in range(len(mat_a[0])))
        for i in range(len(mat_a))
    )


def gmat_sub(A: Sequence[Sequence[object]], B: Sequence[Sequence[object]]) -> GMatrix:
    mat_a = require_gaussian_matrix(A, "A")
    mat_b = require_gaussian_matrix(B, "B")
    if len(mat_a) != len(mat_b) or (mat_a and len(mat_a[0]) != len(mat_b[0])):
        raise ValueError("Matrix dimension mismatch in subtraction")
    return tuple(
        tuple(mat_a[i][j] - mat_b[i][j] for j in range(len(mat_a[0])))
        for i in range(len(mat_a))
    )


def gmat_mul(A: Sequence[Sequence[object]], B: Sequence[Sequence[object]]) -> GMatrix:
    mat_a = require_gaussian_matrix(A, "A")
    mat_b = require_gaussian_matrix(B, "B")
    if not mat_a or not mat_b:
        return ()
    rows_a, cols_a = len(mat_a), len(mat_a[0])
    rows_b, cols_b = len(mat_b), len(mat_b[0])
    if cols_a != rows_b:
        raise ValueError(f"Incompatible dimensions for multiplication: ({rows_a}x{cols_a}) * ({rows_b}x{cols_b})")
    
    res = []
    for i in range(rows_a):
        row = []
        for j in range(cols_b):
            val = GaussianRational.from_parts(0, 0)
            for k in range(cols_a):
                val = val + (mat_a[i][k] * mat_b[k][j])
            row.append(val)
        res.append(tuple(row))
    return tuple(res)


def gmat_scale(scalar: object, A: Sequence[Sequence[object]]) -> GMatrix:
    s = require_gaussian(scalar, "scalar")
    mat = require_gaussian_matrix(A, "A")
    return tuple(tuple(s * val for val in row) for row in mat)


def gmat_trace(A: Sequence[Sequence[object]]) -> GaussianRational:
    mat = require_gaussian_matrix(A, "A")
    if not mat:
        return GaussianRational.from_parts(0, 0)
    n = min(len(mat), len(mat[0]))
    tr = GaussianRational.from_parts(0, 0)
    for i in range(n):
        tr = tr + mat[i][i]
    return tr


def gmat_is_hermitian(A: Sequence[Sequence[object]]) -> bool:
    mat = require_gaussian_matrix(A, "A")
    if not mat or len(mat) != len(mat[0]):
        return False
    n = len(mat)
    for i in range(n):
        if mat[i][i].im != 0:
            return False
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i].conj():
                return False
    return True


def gmat_frobenius_sq(A: Sequence[Sequence[object]]) -> Fraction:
    mat = require_gaussian_matrix(A, "A")
    tot = Fraction(0, 1)
    for row in mat:
        for val in row:
            tot += val.norm_sq()
    return tot
