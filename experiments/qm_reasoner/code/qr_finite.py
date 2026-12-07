"""Exact finite checks for the quantum-reasoning note.

The arithmetic is rational. These checks cover the finite examples named in
the claim ledger. They do not certify the general statements.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Literal

Matrix = list[list[Fraction]]
Vector = list[Fraction]
AuthorityEffect = Literal["none", "kernelCertified"]


def zeros(n: int) -> Matrix:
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
    return [[scalar * entry for entry in row] for row in matrix]


def apply(matrix: Matrix, vector: Vector) -> Vector:
    return [sum(matrix[i][j] * vector[j] for j in range(len(vector))) for i in range(len(matrix))]


def dot(left: Vector, right: Vector) -> Fraction:
    return sum(a * b for a, b in zip(left, right))


def edge_swap(n: int, i: int, j: int) -> Matrix:
    """Hermitian swap of two basis vectors. Off that pair the matrix is zero."""
    if not (0 <= i < n and 0 <= j < n) or i == j:
        raise ValueError("edge swap requires two distinct basis indices inside [0, n)")
    matrix = zeros(n)
    matrix[i][j] = Fraction(1)
    matrix[j][i] = Fraction(1)
    return matrix


def rule_laplacian(rule: Matrix) -> Matrix:
    square = matmul(rule, rule)
    return matsub(square, rule)


def tripotent_identity_holds(rule: Matrix) -> bool:
    """Return whether r^3 = r and (r^2 - r)^2 = 2(r^2 - r)."""
    square = matmul(rule, rule)
    cube = matmul(square, rule)
    if cube != rule:
        return False
    laplacian = rule_laplacian(rule)
    return matmul(laplacian, laplacian) == smul(Fraction(2), laplacian)


def swap_spectrum() -> tuple[Vector, Vector, Vector, Vector]:
    """Images of the four eigen-directions of one edge Laplacian in dimension 4.

    The swap of basis vectors 0 and 1 has Laplacian eigenvalues 2, 0, 0, 0.
    """
    laplacian = rule_laplacian(edge_swap(4, 0, 1))
    plus = [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]
    minus = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    rest_one = [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    rest_two = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    return (
        apply(laplacian, plus),
        apply(laplacian, minus),
        apply(laplacian, rest_one),
        apply(laplacian, rest_two),
    )


def path_laplacian() -> Matrix:
    """Sum of the two edge Laplacians on the path 0—1—2."""
    first = rule_laplacian(edge_swap(3, 0, 1))
    second = rule_laplacian(edge_swap(3, 1, 2))
    return matadd(first, second)


def squared_uniform_overlap(left: set[int], right: set[int]) -> Fraction:
    """Squared fidelity of two nonempty uniform superpositions."""
    if not left or not right:
        raise ValueError("a uniform orbit state needs a nonempty class")
    shared = len(left & right)
    return Fraction(shared * shared, len(left) * len(right))


def class_size_from_flat_state(dimension: int, members: set[int]) -> Fraction:
    """Return N |<All | X>|^2 for the uniform state of `members` in dimension N."""
    if dimension <= 0 or not members or any(item < 0 or item >= dimension for item in members):
        raise ValueError("class must sit inside the positive dimension")
    indicator = [1 if index in members else 0 for index in range(dimension)]
    inner = sum(indicator)
    return Fraction(dimension * inner * inner, dimension * sum(indicator))


def maxent_qubit(expectation: Fraction) -> tuple[Fraction, Fraction]:
    """Diagonal of (I + z Z) / 2 in the computational basis, for |z| <= 1."""
    if abs(expectation) > 1:
        raise ValueError("a qubit Bloch coordinate on Z lies in [-1, 1]")
    excited = (Fraction(1) - expectation) / 2
    ground = (Fraction(1) + expectation) / 2
    return ground, excited


def ridge_weights() -> tuple[Fraction, Fraction]:
    """Solve the normal equations for the 3 by 2 example in the note.

    Rows of X are (1, 0), (0, 1), (1, 1). Targets are 1, 1, 2. Ridge weight is 1.
    """
    determinant = Fraction(3) * Fraction(3) - Fraction(1) * Fraction(1)
    first = (Fraction(3) * Fraction(3) - Fraction(1) * Fraction(3)) / determinant
    second = (Fraction(3) * Fraction(3) - Fraction(3) * Fraction(1)) / determinant
    return first, second


def envelope(effect: AuthorityEffect, payload: str) -> tuple[AuthorityEffect, str]:
    if effect not in ("none", "kernelCertified"):
        raise ValueError(f"unsupported authority effect: {effect!r}")
    return effect, payload
