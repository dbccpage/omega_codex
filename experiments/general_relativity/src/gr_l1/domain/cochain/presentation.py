"""Exact linear repair and quotient distance certification for paper 002.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from typing import Any, Sequence

from sympy import Abs, Matrix, Rational, simplify
from sympy.matrices.matrixbase import MatrixBase

from gr_l1.domain.result import DomainError, Err, Ok, Result


def exact_equal(left: MatrixBase, right: MatrixBase) -> bool:
    if left.shape != right.shape:
        return False
    return all(simplify(val) == 0 for val in (left - right))


@dataclass(frozen=True)
class ExactnessCertificate:
    """Exact membership or non-membership witness for omega in im(d0)."""

    is_exact_coboundary: bool
    cochain: Matrix
    repair_map: Matrix
    witness: Matrix | None
    separating_left_kernel_vector: Matrix | None
    separating_pairing: Rational | None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ExactnessCertificate):
            return False
        return (
            self.is_exact_coboundary == other.is_exact_coboundary
            and exact_equal(self.cochain, other.cochain)
            and exact_equal(self.repair_map, other.repair_map)
            and (
                (self.witness is None and other.witness is None)
                or (
                    self.witness is not None
                    and other.witness is not None
                    and exact_equal(self.witness, other.witness)
                )
            )
            and self.separating_pairing == other.separating_pairing
        )

    def verify(self) -> bool:
        if self.is_exact_coboundary:
            return self.witness is not None and exact_equal(
                self.repair_map * self.witness, self.cochain
            )
        if self.separating_left_kernel_vector is None or self.separating_pairing is None:
            return False
        separator = self.separating_left_kernel_vector
        return exact_equal(
            separator.T * self.repair_map, Matrix.zeros(1, self.repair_map.cols)
        ) and (
            simplify((separator.T * self.cochain)[0] - self.separating_pairing) == 0
            and self.separating_pairing != 0
        )


@dataclass(frozen=True)
class QuotientDistanceCertificate:
    """Exact rational l1 distance from omega to im(d0)."""

    distance: Rational
    repair_witness: Matrix
    residual: Matrix
    cochain: Matrix
    dual_witness: Matrix
    dual_pairing: Rational
    repair_map: Matrix

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, QuotientDistanceCertificate):
            return False
        return (
            self.distance == other.distance
            and exact_equal(self.repair_witness, other.repair_witness)
            and exact_equal(self.residual, other.residual)
            and exact_equal(self.cochain, other.cochain)
            and exact_equal(self.dual_witness, other.dual_witness)
            and self.dual_pairing == other.dual_pairing
            and exact_equal(self.repair_map, other.repair_map)
        )

    def verify(self) -> bool:
        return (
            exact_equal(self.residual, self.cochain - self.repair_map * self.repair_witness)
            and simplify(sum(Abs(value) for value in self.residual) - self.distance) == 0
            and self.dual_witness.shape == (self.repair_map.rows, 1)
            and exact_equal(
                self.repair_map.T * self.dual_witness,
                Matrix.zeros(self.repair_map.cols, 1),
            )
            and all(bool(Abs(value) <= 1) for value in self.dual_witness)
            and simplify((self.dual_witness.T * self.cochain)[0] - self.dual_pairing) == 0
            and simplify(self.dual_pairing - self.distance) == 0
            and bool(self.distance >= 0)
            and bool(self.dual_pairing >= 0)
        )


def _independent_column_indices(matrix: Matrix, rank: int) -> tuple[int, ...]:
    for indices in combinations(range(matrix.cols), rank):
        if matrix[:, indices].rank() == rank:
            return indices
    raise ArithmeticError("matrix rank has no matching independent-column witness")


def _exact_l1_primal_vertex(repair_map: Matrix, cochain: Matrix) -> tuple[Matrix, Matrix, Rational]:
    rank = repair_map.rank()
    witness = Matrix.zeros(repair_map.cols, 1)
    if rank == 0:
        residual = cochain
        return witness, residual, simplify(sum(Abs(value) for value in residual))

    basis_columns = _independent_column_indices(repair_map, rank)
    reduced = repair_map[:, basis_columns]
    best: tuple[Rational, Matrix, Matrix] | None = None
    for row_indices in combinations(range(repair_map.rows), rank):
        square = reduced.extract(row_indices, range(rank))
        if square.rank() != rank:
            continue
        target = cochain.extract(row_indices, (0,))
        reduced_witness = square.inv() * target
        candidate = Matrix.zeros(repair_map.cols, 1)
        for local_index, column_index in enumerate(basis_columns):
            candidate[column_index, 0] = reduced_witness[local_index, 0]
        residual = cochain - repair_map * candidate
        distance = simplify(sum(Abs(value) for value in residual))
        if best is None or bool(distance < best[0]):
            best = (distance, candidate, residual)
    if best is None:
        raise ArithmeticError("no primal l1 vertex found despite positive matrix rank")
    return best[1], best[2], best[0]


def _solve_dual_candidate(
    transpose: Matrix,
    cochain: Matrix,
    free_indices: tuple[int, ...],
    fixed_indices: tuple[int, ...],
    row_count: int,
) -> tuple[Rational, Matrix] | None:
    free_matrix = transpose[:, free_indices]
    fixed_matrix = transpose[:, fixed_indices]
    best: tuple[Rational, Matrix] | None = None
    for fixed_signs in product((Rational(-1), Rational(1)), repeat=len(fixed_indices)):
        right_hand_side = -(fixed_matrix * Matrix(fixed_signs))
        try:
            free_vector, parameters = free_matrix.gauss_jordan_solve(right_hand_side)
        except ValueError:
            continue
        if parameters.rows != 0 or any(Abs(value) > 1 for value in free_vector):
            continue
        candidate = Matrix.zeros(row_count, 1)
        for index, value in zip(free_indices, free_vector, strict=True):
            candidate[index, 0] = value
        for index, value in zip(fixed_indices, fixed_signs, strict=True):
            candidate[index, 0] = value
        pairing = simplify((candidate.T * cochain)[0])
        if best is None or bool(pairing > best[0]):
            best = (pairing, candidate)
    return best


def _exact_l1_dual_vertex(repair_map: Matrix, cochain: Matrix) -> tuple[Matrix, Rational]:
    row_count = repair_map.rows
    rank = repair_map.rank()
    transpose = repair_map.T
    if rank == 0:
        witness = Matrix(
            [
                Rational(1) if value > 0 else Rational(-1) if value < 0 else Rational(0)
                for value in cochain
            ]
        )
        return witness, simplify((witness.T * cochain)[0])

    if rank == row_count:
        return Matrix.zeros(row_count, 1), Rational(0)

    best: tuple[Rational, Matrix] | None = None
    for free_indices in combinations(range(row_count), rank):
        if transpose[:, free_indices].rank() != rank:
            continue
        fixed_indices = tuple(i for i in range(row_count) if i not in free_indices)
        candidate = _solve_dual_candidate(
            transpose, cochain, free_indices, fixed_indices, row_count
        )
        if candidate is not None and (best is None or bool(candidate[0] > best[0])):
            best = candidate
    if best is None:
        raise ArithmeticError("no dual l1 vertex found")
    return best[1], best[0]


class LinearRepairProblem:
    """Exact finite linear repair problem d0 : V0 -> V1."""

    def __init__(self, repair_map_d0: MatrixBase) -> None:
        self.d0 = Matrix(repair_map_d0)

    def exactness_certificate(self, cochain: MatrixBase) -> ExactnessCertificate:
        omega = Matrix(cochain)
        if omega.shape != (self.d0.rows, 1):
            raise ValueError(f"cochain has shape {omega.shape}, expected {(self.d0.rows, 1)}")

        if self.d0.rank() == self.d0.row_join(omega).rank():
            solution, _parameters = self.d0.gauss_jordan_solve(omega)
            substitutions = {symbol: Rational(0) for symbol in solution.free_symbols}
            witness = solution.subs(substitutions)
            certificate = ExactnessCertificate(
                is_exact_coboundary=True,
                cochain=omega,
                repair_map=self.d0,
                witness=witness,
                separating_left_kernel_vector=None,
                separating_pairing=None,
            )
        else:
            separator = next(
                vector for vector in self.d0.T.nullspace() if simplify((vector.T * omega)[0]) != 0
            )
            certificate = ExactnessCertificate(
                is_exact_coboundary=False,
                cochain=omega,
                repair_map=self.d0,
                witness=None,
                separating_left_kernel_vector=separator,
                separating_pairing=simplify((separator.T * omega)[0]),
            )

        if not certificate.verify():
            raise ArithmeticError("internal exactness certificate failed self-recheck")
        return certificate

    def quotient_l1_distance(self, cochain: MatrixBase) -> QuotientDistanceCertificate:
        omega = Matrix(cochain)
        if omega.shape != (self.d0.rows, 1):
            raise ValueError(f"cochain has shape {omega.shape}, expected {(self.d0.rows, 1)}")

        repair_vector, residual, optimum = _exact_l1_primal_vertex(self.d0, omega)
        dual_witness, dual_pairing = _exact_l1_dual_vertex(self.d0, omega)
        if simplify(dual_pairing - optimum) != 0:
            raise ArithmeticError("primal and dual quotient optima disagree")

        certificate = QuotientDistanceCertificate(
            distance=simplify(optimum),
            repair_witness=repair_vector,
            residual=residual,
            cochain=omega,
            dual_witness=dual_witness,
            dual_pairing=dual_pairing,
            repair_map=self.d0,
        )
        if not certificate.verify():
            raise ArithmeticError("internal quotient certificate failed self-recheck")
        return certificate


def _to_fraction(val: Any) -> Fraction:
    if isinstance(val, bool) or isinstance(val, float):
        raise TypeError("AdmittedComplexV1 requires exact integer/Fraction entries")
    return Fraction(val)


def _parse_rational_matrix(
    raw: Sequence[Sequence[int | str | Fraction]],
    name: str,
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    try:
        rows = tuple(tuple(_to_fraction(v) for v in row) for row in raw)
    except (TypeError, ValueError, OverflowError, ZeroDivisionError) as exc:
        return Err(DomainError("INVALID_SCALAR", str(exc)), refusal=True)

    if not rows:
        return Ok(())
    width = len(rows[0])
    if width == 0:
        return Err(
            DomainError("EMPTY_DIMENSION", f"{name} must have nonzero column count"),
            refusal=True,
        )
    if any(len(row) != width for row in rows):
        return Err(
            DomainError("RAGGED_MATRIX", f"{name} rows must have uniform length"),
            refusal=True,
        )
    return Ok(rows)


def _verify_nilpotency(
    d0_q: tuple[tuple[Fraction, ...], ...],
    d1_q: tuple[tuple[Fraction, ...], ...],
) -> Result[None, DomainError]:
    n_mid = len(d0_q)
    if len(d1_q[0]) != n_mid:
        return Err(
            DomainError("SHAPE_MISMATCH", "d1 columns must equal d0 rows"),
            refusal=True,
        )
    n_cols = len(d0_q[0])
    for r_idx, d1_row in enumerate(d1_q):
        for c_idx in range(n_cols):
            entry = sum(
                (d1_row[k] * d0_q[k][c_idx] for k in range(n_mid)),
                Fraction(0),
            )
            if entry != 0:
                return Err(
                    DomainError(
                        "NON_NILPOTENT_COMPLEX",
                        f"d1 * d0 nonzero at ({r_idx}, {c_idx}): {entry}",
                    ),
                    refusal=True,
                )
    return Ok(None)


@dataclass(frozen=True)
class AdmittedComplexV1:
    """Exact-rational cochain complex C^0 -> C^1 -> C^2 enforcing d1 * d0 = 0."""

    d0: tuple[tuple[Fraction, ...], ...]
    d1: tuple[tuple[Fraction, ...], ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, AdmittedComplexV1):
            return False
        return (self.d0, self.d1) == (other.d0, other.d1)

    @classmethod
    def try_create(
        cls,
        d0: Sequence[Sequence[int | str | Fraction]],
        d1: Sequence[Sequence[int | str | Fraction]],
    ) -> Result[AdmittedComplexV1, DomainError]:
        d0_res = _parse_rational_matrix(d0, "d0")
        if isinstance(d0_res, Err):
            return d0_res
        d1_res = _parse_rational_matrix(d1, "d1")
        if isinstance(d1_res, Err):
            return d1_res

        d0_q = d0_res.value
        d1_q = d1_res.value
        if not d0_q:
            code = "SHAPE_MISMATCH" if d1_q else "EMPTY_COMPLEX"
            return Err(DomainError(code, "d0 must contain at least one row"), refusal=True)

        if d1_q:
            nil_res = _verify_nilpotency(d0_q, d1_q)
            if isinstance(nil_res, Err):
                return nil_res
        return Ok(cls(d0=d0_q, d1=d1_q))


__all__ = [
    "AdmittedComplexV1",
    "ExactnessCertificate",
    "LinearRepairProblem",
    "QuotientDistanceCertificate",
    "exact_equal",
]
