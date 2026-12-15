# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll
# AuthorityEffect: None.
#
# Covariance and contraction shapes follow Erickson Tjoa, FermionicLean
# (Copyright 2026 Erickson Tjoa, Apache-2.0), CONVENTIONS.md.
# Independent calculation. Not a copy of FermionicLean/checks, and not a
# replay of the Lean proofs. Tjoa did not coauthor this file.
# Fock matrices stop at 3 modes: 2^n is the carrier, not a complexity bound.

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction


class NotDerived(Exception):
    def __init__(self, reason: str) -> None:
        self.reason = reason
        super().__init__(reason)


class SingularContraction(Exception):
    def __init__(self) -> None:
        super().__init__("one_minus_D_beta")


@dataclass(frozen=True)
class C:
    re: Fraction
    im: Fraction

    def __add__(self, other: C) -> C:
        return C(self.re + other.re, self.im + other.im)

    def __sub__(self, other: C) -> C:
        return C(self.re - other.re, self.im - other.im)

    def __mul__(self, other: C | Fraction | int) -> C:
        if isinstance(other, C):
            return C(
                self.re * other.re - self.im * other.im,
                self.re * other.im + self.im * other.re,
            )
        factor = Fraction(other)
        return C(self.re * factor, self.im * factor)

    def __neg__(self) -> C:
        return C(-self.re, -self.im)


def c(re: int | Fraction, im: int | Fraction = 0) -> C:
    return C(Fraction(re), Fraction(im))


def _mode_count(n: object) -> int:
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError(f"modes require an int, got {type(n).__name__}")
    if n < 1:
        raise ValueError(f"modes require n >= 1, got {n}")
    if n > 3:
        raise NotDerived("fock_dimension_ceiling_n_3")
    return n


def zeros_c(n: int, m: int | None = None) -> list[list[C]]:
    width = n if m is None else m
    return [[c(0) for _ in range(width)] for _ in range(n)]


def eye_c(n: int) -> list[list[C]]:
    out = zeros_c(n)
    for i in range(n):
        out[i][i] = c(1)
    return out


def zeros_r(n: int) -> list[list[Fraction]]:
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def eye_r(n: int) -> list[list[Fraction]]:
    out = zeros_r(n)
    for i in range(n):
        out[i][i] = Fraction(1)
    return out


def add_c(left: list[list[C]], right: list[list[C]]) -> list[list[C]]:
    return [[a + b for a, b in zip(row, other)] for row, other in zip(left, right)]


def mul_c(left: list[list[C]], right: list[list[C]]) -> list[list[C]]:
    columns = list(zip(*right))
    return [[sum((a * b for a, b in zip(row, col)), c(0)) for col in columns] for row in left]


def scale_c(factor: int, matrix: list[list[C]]) -> list[list[C]]:
    coef = c(factor)
    return [[coef * entry for entry in row] for row in matrix]


def kron(left: list[list[C]], right: list[list[C]]) -> list[list[C]]:
    n, m = len(left), len(left[0])
    p, q = len(right), len(right[0])
    out = zeros_c(n * p, m * q)
    for i in range(n):
        for j in range(m):
            for k in range(p):
                for ell in range(q):
                    out[i * p + k][j * q + ell] = left[i][j] * right[k][ell]
    return out


def pauli_x() -> list[list[C]]:
    return [[c(0), c(1)], [c(1), c(0)]]


def pauli_y() -> list[list[C]]:
    return [[c(0), c(0, -1)], [c(0, 1), c(0)]]


def pauli_z() -> list[list[C]]:
    return [[c(1), c(0)], [c(0), c(-1)]]


def majorana_ops(n: object, order: str = "interleaved") -> list[list[list[C]]]:
    """Jordan–Wigner operators. `block` is (x_1..x_n, y_1..y_n)."""
    modes = _mode_count(n)
    x_op, y_op, z_op, ident = pauli_x(), pauli_y(), pauli_z(), eye_c(2)
    interleaved: list[list[list[C]]] = []
    for mode in range(modes):
        for local in (x_op, y_op):
            factors = []
            for earlier in range(modes):
                if earlier < mode:
                    factors.append(z_op)
                elif earlier == mode:
                    factors.append(local)
                else:
                    factors.append(ident)
            folded = factors[0]
            for factor in factors[1:]:
                folded = kron(folded, factor)
            interleaved.append(folded)
    if order == "interleaved":
        return interleaved
    if order == "block":
        return interleaved[0::2] + interleaved[1::2]
    raise ValueError(order)


def car_holds(ops: list[list[list[C]]]) -> bool:
    dim = len(ops[0])
    two = scale_c(2, eye_c(dim))
    zero = zeros_c(dim)
    for i, left in enumerate(ops):
        for j, right in enumerate(ops):
            anti = add_c(mul_c(left, right), mul_c(right, left))
            if anti != (two if i == j else zero):
                return False
    return True


def commutator(left: list[list[C]], right: list[list[C]]) -> list[list[C]]:
    return [
        [a - b for a, b in zip(row_l, row_r)]
        for row_l, row_r in zip(mul_c(left, right), mul_c(right, left))
    ]


def trace(matrix: list[list[C]]) -> C:
    return sum((matrix[i][i] for i in range(len(matrix))), c(0))


def covariance(rho: list[list[C]], ops: list[list[list[C]]]) -> list[list[Fraction]]:
    """Γ_ab = Re((i/2) Tr(ρ [c_a, c_b]))."""
    dim = len(rho)
    if dim == 0 or not ops:
        raise ValueError("covariance requires a nonempty carrier and operator list")
    _require_shape(rho, dim, dim, "rho")
    for op in ops:
        _require_shape(op, dim, dim, "operator")
    half_i = c(0, 1) * Fraction(1, 2)
    size = len(ops)
    out = zeros_r(size)
    for a, op_a in enumerate(ops):
        for b, op_b in enumerate(ops):
            moment = half_i * trace(mul_c(rho, commutator(op_a, op_b)))
            if moment.im != 0:
                raise ValueError("covariance imaginary part")
            out[a][b] = moment.re
    return out


def ket0() -> list[list[C]]:
    return [[c(1), c(0)], [c(0), c(0)]]


def projector_plus() -> list[list[C]]:
    half = Fraction(1, 2)
    return [[c(half), c(half)], [c(half), c(half)]]


def maximally_mixed_one() -> list[list[C]]:
    half = Fraction(1, 2)
    return [[c(half), c(0)], [c(0), c(half)]]


def omega(n: object) -> list[list[Fraction]]:
    """Block-order Ω_n = [[0, I], [-I, 0]]."""
    modes = _mode_count(n)
    out = zeros_r(2 * modes)
    for i in range(modes):
        out[i][modes + i] = Fraction(1)
        out[modes + i][i] = Fraction(-1)
    return out


def scale_r(factor: int | Fraction, matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    coef = Fraction(factor)
    return [[coef * entry for entry in row] for row in matrix]


def neg_r(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return scale_r(-1, matrix)


def transpose_r(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(column) for column in zip(*matrix)]


def mul_r(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    columns = list(zip(*right))
    return [
        [sum((a * b for a, b in zip(row, col)), Fraction(0)) for col in columns] for row in left
    ]


def add_r(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a + b for a, b in zip(row, other)] for row, other in zip(left, right)]


def sub_r(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a - b for a, b in zip(row, other)] for row, other in zip(left, right)]


def is_antisymmetric(matrix: list[list[Fraction]]) -> bool:
    return matrix == neg_r(transpose_r(matrix))


def squares_to_neg_id(matrix: list[list[Fraction]]) -> bool:
    return mul_r(matrix, matrix) == neg_r(eye_r(len(matrix)))


def _require_shape(matrix: list[list], rows: int, cols: int, name: str) -> None:
    if len(matrix) != rows or any(len(row) != cols for row in matrix):
        raise ValueError(f"{name} requires shape {rows}x{cols}")


def inv_r(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    size = len(matrix)
    if size == 0:
        raise ValueError("inverse requires nonempty square matrix")
    _require_shape(matrix, size, size, "inverse")
    augmented = [[Fraction(entry) for entry in row] + one
                 for row, one in zip(matrix, eye_r(size))]
    for pivot in range(size):
        swap = next((i for i in range(pivot, size) if augmented[i][pivot] != 0), None)
        if swap is None:
            raise SingularContraction
        augmented[pivot], augmented[swap] = augmented[swap], augmented[pivot]
        scale = augmented[pivot][pivot]
        augmented[pivot] = [entry / scale for entry in augmented[pivot]]
        for other in range(size):
            if other != pivot and augmented[other][pivot] != 0:
                factor = augmented[other][pivot]
                augmented[other] = [
                    a - factor * b for a, b in zip(augmented[other], augmented[pivot])
                ]
    return [row[size:] for row in augmented]


def contract(
    block_a: list[list[Fraction]],
    block_b: list[list[Fraction]],
    block_c: list[list[Fraction]],
    block_d: list[list[Fraction]],
    beta: list[list[Fraction]],
) -> list[list[Fraction]]:
    """A + B β (I − D β)^{-1} C. Invertibility is required, not proved away."""
    m, n = len(block_a), len(block_d)
    if m == 0 or n == 0:
        raise ValueError("contraction requires nonempty blocks")
    for matrix, rows, cols, name in (
        (block_a, m, m, "A"), (block_b, m, n, "B"),
        (block_c, n, m, "C"), (block_d, n, n, "D"),
        (beta, n, n, "beta"),
    ):
        _require_shape(matrix, rows, cols, name)
        if any(isinstance(entry, bool) or not isinstance(entry, (int, Fraction))
               for row in matrix for entry in row):
            raise TypeError(f"{name} requires exact rational entries")
    diff = sub_r(eye_r(n), mul_r(block_d, beta))
    resolved = inv_r(diff)
    return add_r(block_a, mul_r(mul_r(mul_r(block_b, beta), resolved), block_c))


def symmetric_2x2_psd(matrix: list[list[Fraction]]) -> bool:
    """Principal-minor test. Refuses every other size."""
    if len(matrix) != 2 or any(len(row) != 2 for row in matrix):
        raise NotDerived("psd_check_only_for_2x2")
    if matrix != transpose_r(matrix):
        raise ValueError("not_symmetric")
    first = matrix[0][0]
    second = matrix[1][1]
    return (
        first >= 0
        and second >= 0
        and first * second - matrix[0][1] * matrix[1][0] >= 0
    )


def admissible_2x2(matrix: list[list[Fraction]]) -> bool:
    if len(matrix) != 2 or any(len(row) != 2 for row in matrix):
        raise NotDerived("psd_check_only_for_2x2")
    if not is_antisymmetric(matrix):
        return False
    gram = sub_r(eye_r(2), mul_r(transpose_r(matrix), matrix))
    return symmetric_2x2_psd(gram)


def partial_trace_last_qubit(rho: list[list[C]]) -> list[list[C]]:
    dim = len(rho)
    if dim % 2 or any(len(row) != dim for row in rho):
        raise ValueError("even square density required")
    half = dim // 2
    out = zeros_c(half)
    for i in range(half):
        for j in range(half):
            out[i][j] = rho[i * 2][j * 2] + rho[i * 2 + 1][j * 2 + 1]
    return out


def permute_r(matrix: list[list[Fraction]], perm: list[int]) -> list[list[Fraction]]:
    return [[matrix[perm[i]][perm[j]] for j in range(len(perm))] for i in range(len(perm))]


def direct_sum_r(*blocks: list[list[Fraction]]) -> list[list[Fraction]]:
    size = sum(len(block) for block in blocks)
    out = zeros_r(size)
    offset = 0
    for block in blocks:
        for i, row in enumerate(block):
            for j, entry in enumerate(row):
                out[offset + i][offset + j] = entry
        offset += len(block)
    return out


def parameter_counts(n: object) -> tuple[int, int]:
    """Antisymmetric entries of a 2n×2n matrix, and real parameters of a trace-1 Hermitian on C^{2^n}.

    The pair is two sizes. It is not a proof that the covariance map fails to be injective:
    R and R^2 have the same cardinality.
    """
    if isinstance(n, bool) or not isinstance(n, int):
        raise TypeError(f"modes require an int, got {type(n).__name__}")
    if n < 0:
        raise ValueError(n)
    majoranas = 2 * n
    cov = majoranas * (majoranas - 1) // 2
    hilbert = 1 << n
    return cov, hilbert * hilbert - 1


def counts_do_not_prove_noninjective(n: object) -> None:
    cov, dens = parameter_counts(n)
    raise NotDerived(f"counts_{cov}_{dens}_are_not_a_noninjectivity_proof")


def retained_blocks(
    gamma: list[list[Fraction]], retained: int
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    size = len(gamma)
    if isinstance(retained, bool) or not isinstance(retained, int) or not 0 < retained < size:
        raise ValueError("retained must be a proper nonempty block size")
    _require_shape(gamma, size, size, "gamma")
    eliminated = size - retained
    a = [row[:retained] for row in gamma[:retained]]
    b = [row[retained:] for row in gamma[:retained]]
    c = [row[:retained] for row in gamma[retained:]]
    d = [row[retained:] for row in gamma[retained:]]
    if len(b[0]) != eliminated:
        raise ValueError("block split")
    return a, b, c, d


def bell_phi_plus() -> list[list[C]]:
    """(|00⟩ + |11⟩)(⟨00| + ⟨11|) / 2, last qubit fastest."""
    out = zeros_c(4)
    half = c(Fraction(1, 2))
    for i, j in ((0, 0), (0, 3), (3, 0), (3, 3)):
        out[i][j] = half
    return out


def contraction_and_partial_trace() -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Φ+ partial-trace covariance, then contraction against Ω and against 0. Neither partner is Tjoa's bond β."""
    rho = bell_phi_plus()
    reduced = partial_trace_last_qubit(rho)
    partial_cov = covariance(reduced, majorana_ops(1))
    full = covariance(rho, majorana_ops(2))
    block_a, block_b, block_c, block_d = retained_blocks(full, 2)
    against_omega = contract(block_a, block_b, block_c, block_d, omega(1))
    against_zero = contract(block_a, block_b, block_c, block_d, zeros_r(2))
    return partial_cov, against_omega, against_zero
