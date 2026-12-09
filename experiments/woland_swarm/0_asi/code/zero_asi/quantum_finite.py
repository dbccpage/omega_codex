"""Exact finite rational quantum-deliberation checks (from experiments/qm_reasoner/code/qr_finite.py)."""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Literal

from .types import require_fraction, require_int

Matrix = list[list[Fraction]]
Vector = list[Fraction]
QrAuthorityEffect = Literal["none", "kernelCertified"]


def zeros(n: int) -> Matrix:
    require_int(n, "n")
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def matmul(left: Matrix, right: Matrix) -> Matrix:
    n = len(left)
    out = zeros(n)
    for i in range(n):
        for k in range(n):
            if left[i][k] == 0:
                continue
            scale = left[i][k]
            for j in range(n):
                out[i][j] += scale * right[k][j]
    return out


def _mat_binop(left: Matrix, right: Matrix, op: Callable[[Fraction, Fraction], Fraction]) -> Matrix:
    n = len(left)
    return [[op(left[i][j], right[i][j]) for j in range(n)] for i in range(n)]


def matsub(left: Matrix, right: Matrix) -> Matrix:
    return _mat_binop(left, right, lambda a, b: a - b)


def matadd(left: Matrix, right: Matrix) -> Matrix:
    return _mat_binop(left, right, lambda a, b: a + b)


def smul(scalar: Fraction, matrix: Matrix) -> Matrix:
    sc = require_fraction(scalar, "scalar")
    return [[sc * entry for entry in row] for row in matrix]


def apply(matrix: Matrix, vector: Vector) -> Vector:
    return [sum((matrix[i][j] * vector[j] for j in range(len(vector))), Fraction(0)) for i in range(len(matrix))]


def dot(left: Vector, right: Vector) -> Fraction:
    return sum((a * b for a, b in zip(left, right)), Fraction(0))


def edge_swap(n: int, i: int, j: int) -> Matrix:
    """Hermitian swap of two basis vectors."""
    require_int(n, "n")
    require_int(i, "i")
    require_int(j, "j")
    if not (0 <= i < n and 0 <= j < n) or i == j:
        raise ValueError("edge swap requires two distinct basis indices inside [0, n)")
    matrix = zeros(n)
    matrix[i][j] = Fraction(1)
    matrix[j][i] = Fraction(1)
    return matrix


def rule_laplacian(rule: Matrix) -> Matrix:
    return matsub(matmul(rule, rule), rule)


def tripotent_identity_holds(rule: Matrix) -> bool:
    """Return True iff r^3 = r and (r^2 - r)^2 = 2(r^2 - r)."""
    square = matmul(rule, rule)
    if matmul(square, rule) != rule:
        return False
    lap = rule_laplacian(rule)
    return matmul(lap, lap) == smul(Fraction(2), lap)


def swap_spectrum() -> tuple[Vector, Vector, Vector, Vector]:
    lap = rule_laplacian(edge_swap(4, 0, 1))
    return (
        apply(lap, [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]),
        apply(lap, [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]),
        apply(lap, [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]),
        apply(lap, [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]),
    )


def path_laplacian() -> Matrix:
    return matadd(rule_laplacian(edge_swap(3, 0, 1)), rule_laplacian(edge_swap(3, 1, 2)))


def squared_uniform_overlap(left: set[int], right: set[int]) -> Fraction:
    if not left or not right:
        raise ValueError("a uniform orbit state needs a nonempty class")
    shared = len(left & right)
    return Fraction(shared * shared, len(left) * len(right))


def class_size_from_flat_state(dimension: int, members: set[int]) -> Fraction:
    require_int(dimension, "dimension")
    if dimension <= 0 or not members or any(isinstance(x, bool) or x < 0 or x >= dimension for x in members):
        raise ValueError("class must sit inside the positive dimension")
    indicator = [1 if idx in members else 0 for idx in range(dimension)]
    inner = sum(indicator)
    return Fraction(dimension * inner * inner, dimension * sum(indicator))


def maxent_qubit(expectation: Fraction) -> tuple[Fraction, Fraction]:
    exp_q = require_fraction(expectation, "expectation")
    if abs(exp_q) > 1:
        raise ValueError("qubit Bloch Z expectation must lie in [-1, 1]")
    return (Fraction(1) + exp_q) / 2, (Fraction(1) - exp_q) / 2


def ridge_weights() -> tuple[Fraction, Fraction]:
    det = Fraction(3) * Fraction(3) - Fraction(1) * Fraction(1)
    return (Fraction(9) - Fraction(3)) / det, (Fraction(9) - Fraction(3)) / det


def authority_envelope(effect: QrAuthorityEffect, payload: str) -> tuple[QrAuthorityEffect, str]:
    if effect not in ("none", "kernelCertified"):
        raise ValueError(f"unsupported authority effect: {effect!r}")
    return effect, payload
