"""Exact finite-dimensional DensityMatrixCandidate and validated DensityMatrix over Q(i).

Modeled after code/rust/src/linear_algebra/src/linear_algebra/density.rs and
code/rust/src/linear_algebra/src/exact_field/ordered.rs with zero floating-point
representations or tolerances.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt, lcm

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    coerce_exact_fraction,
    hermitian_ldl,
    hermitian_violation,
    hs_inner,
    outer_product,
    trace_gaussian,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result

_MAX_CHARPOLY_DIM = 12
_MAX_RRT_COEFF_HEIGHT = 1_000_000


def _coerce_entry_sequence(
    entries: Sequence[object],
) -> Result[tuple[GaussianRational, ...], DomainError]:
    coerced: list[GaussianRational] = []
    for item in entries:
        res = GaussianRational.try_from(item)
        if isinstance(res, Err):
            return res
        coerced.append(res.value)
    return Ok(tuple(coerced))


def _raise_from_domain_error(err: DomainError) -> ValueError | TypeError:
    if err.code == "FLOAT_FORBIDDEN":
        return TypeError(f"{err.code}: {err.message}")
    return ValueError(f"{err.code}: {err.message}")


@dataclass(frozen=True, slots=True)
class DensityMatrixValidationReport:
    """Exact rational validation certificate for a physical DensityMatrix."""

    trace: Fraction
    purity: Fraction
    ldlt_pivots: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        if type(self.trace) is not Fraction or type(self.purity) is not Fraction:
            raise TypeError("DensityMatrixValidationReport requires exact Fraction scalars")
        if not isinstance(self.ldlt_pivots, Sequence) or isinstance(
            self.ldlt_pivots, (str, bytes)
        ):
            raise TypeError("ldlt_pivots must be a sequence of exact Fraction entries")
        frozen_pivots = tuple(self.ldlt_pivots)
        for piv in frozen_pivots:
            if type(piv) is not Fraction:
                raise TypeError("ldlt_pivots must contain exact Fraction entries")
        object.__setattr__(self, "ldlt_pivots", frozen_pivots)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(
            other, DensityMatrixValidationReport
        ):
            return False
        return (self.trace, self.purity, self.ldlt_pivots) == (
            other.trace,
            other.purity,
            other.ldlt_pivots,
        )

    def __hash__(self) -> int:
        return hash((DensityMatrixValidationReport, self.trace, self.purity, self.ldlt_pivots))


def _compute_validation_report(
    matrix: BasicMatrix[GaussianRational],
) -> Result[DensityMatrixValidationReport, DomainError]:
    if matrix.rows() <= 0 or matrix.rows() != matrix.cols():
        return Err(
            DomainError(
                "INVALID_DIMENSION",
                f"Density matrix must be non-empty square: {matrix.shape()}",
            ),
            refusal=True,
        )
    for item in matrix.as_slice():
        if not isinstance(item, GaussianRational):
            return Err(
                DomainError("INVALID_SCALAR", "Matrix entries must be GaussianRational"),
                refusal=True,
            )
    ldl_res = hermitian_ldl(matrix)
    if isinstance(ldl_res, Err):
        return Err(
            DomainError("INVALID_DENSITY_MATRIX", ldl_res.error.message),
            refusal=True,
        )
    if not ldl_res.value.is_positive_semidefinite():
        return Err(
            DomainError(
                "INVALID_DENSITY_MATRIX",
                f"Matrix is not positive semidefinite ({ldl_res.value.outcome_kind} "
                f"at step {ldl_res.value.step})",
            ),
            refusal=True,
        )
    tr_res = trace_gaussian(matrix)
    if isinstance(tr_res, Err):
        return Err(DomainError("INVALID_DENSITY_MATRIX", tr_res.error.message), refusal=True)
    if tr_res.value != GaussianRational.one():
        return Err(
            DomainError("UNNORMALIZED_STATE", f"Trace must equal 1, got {tr_res.value.re}"),
            refusal=True,
        )
    pur_res = hs_inner(matrix, matrix)
    if isinstance(pur_res, Err):
        return Err(DomainError("INVALID_DENSITY_MATRIX", pur_res.error.message), refusal=True)
    return Ok(
        DensityMatrixValidationReport(
            trace=tr_res.value.re,
            purity=pur_res.value.re,
            ldlt_pivots=ldl_res.value.pivots,
        )
    )


@dataclass(frozen=True, slots=True)
class DensityMatrixCandidate:
    """Unvalidated square matrix over Q(i) for exact Hermitian/PSD/trace admission."""

    matrix: BasicMatrix[GaussianRational]

    def __post_init__(self) -> None:
        if not isinstance(self.matrix, BasicMatrix):
            raise TypeError("DensityMatrixCandidate requires a BasicMatrix instance")
        if self.matrix.rows() <= 0 or self.matrix.rows() != self.matrix.cols():
            raise ValueError(
                f"INVALID_DIMENSION: expected positive square shape, got {self.matrix.shape()}"
            )
        for item in self.matrix.as_slice():
            if not isinstance(item, GaussianRational):
                raise TypeError("INVALID_SCALAR: entries must be GaussianRational")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DensityMatrixCandidate):
            return False
        return self.matrix == other.matrix

    def __hash__(self) -> int:
        return hash((DensityMatrixCandidate, self.matrix))

    @property
    def dim(self) -> int:
        return self.matrix.rows()

    @property
    def data(self) -> tuple[GaussianRational, ...]:
        return self.matrix.as_slice()

    @classmethod
    def try_from_raw(
        cls, dim: int, entries: Sequence[object]
    ) -> Result[DensityMatrixCandidate, DomainError]:
        if isinstance(dim, bool) or not isinstance(dim, int) or dim <= 0:
            return Err(
                DomainError("INVALID_DIMENSION", f"dim must be positive int, got {dim!r}"),
                refusal=True,
            )
        coerced_res = _coerce_entry_sequence(entries)
        if isinstance(coerced_res, Err):
            return coerced_res
        mat_res = BasicMatrix.from_row_major(dim, dim, coerced_res.value)
        if isinstance(mat_res, Err):
            return Err(mat_res.error.to_domain_error(), refusal=True)
        return Ok(cls(matrix=mat_res.value))

    @classmethod
    def from_raw(cls, dim: int, entries: Sequence[object]) -> DensityMatrixCandidate:
        res = cls.try_from_raw(dim, entries)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value

    def entry(self, i: int, j: int) -> GaussianRational:
        return self.matrix.entry(i, j)

    def trace(self) -> GaussianRational:
        res = trace_gaussian(self.matrix)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return res.value

    def purity(self) -> Fraction:
        res = hs_inner(self.matrix, self.matrix)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return res.value.re

    def is_hermitian(self) -> bool:
        viol = hermitian_violation(self.matrix)
        return isinstance(viol, Ok) and viol.value is None

    def is_positive_semidefinite(self) -> bool:
        ldl_res = hermitian_ldl(self.matrix)
        return isinstance(ldl_res, Ok) and ldl_res.value.is_positive_semidefinite()

    def is_valid_state(self) -> bool:
        return self.validate().is_ok()

    def validate(self) -> Result[DensityMatrix, DomainError]:
        """Validate Hermiticity, exact LDL* PSD, and unit trace over Q(i)."""
        report_res = _compute_validation_report(self.matrix)
        if isinstance(report_res, Err):
            return report_res
        return Ok(DensityMatrix(matrix=self.matrix, validation=report_res.value))


@dataclass(frozen=True, slots=True)
class DensityMatrix:
    """Validated physical density operator rho on Q(i)^d (Hermitian, PSD, Tr(rho) == 1)."""

    matrix: BasicMatrix[GaussianRational]
    validation: DensityMatrixValidationReport

    def __post_init__(self) -> None:
        if not isinstance(self.matrix, BasicMatrix) or not isinstance(
            self.validation, DensityMatrixValidationReport
        ):
            raise TypeError(
                "DensityMatrix requires BasicMatrix[GaussianRational] and "
                "DensityMatrixValidationReport; use from_raw/pure_state/maximally_mixed"
            )
        verified = _compute_validation_report(self.matrix)
        if isinstance(verified, Err):
            raise _raise_from_domain_error(verified.error)
        if verified.value != self.validation:
            raise ValueError(
                "INVALID_DENSITY_MATRIX: supplied validation report does not match matrix"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DensityMatrix):
            return False
        return self.matrix == other.matrix and self.validation == other.validation

    def __hash__(self) -> int:
        return hash((DensityMatrix, self.matrix, self.validation))

    @property
    def dim(self) -> int:
        return self.matrix.rows()

    @property
    def data(self) -> tuple[GaussianRational, ...]:
        return self.matrix.as_slice()

    def entry(self, i: int, j: int) -> GaussianRational:
        return self.matrix.entry(i, j)

    def get(self, i: int, j: int) -> Result[GaussianRational, DomainError]:
        res = self.matrix.get(i, j)
        if isinstance(res, Err):
            return Err(res.error.to_domain_error(), refusal=True)
        return Ok(res.value)

    def trace(self) -> Fraction:
        return self.validation.trace

    def purity(self) -> Fraction:
        return self.validation.purity

    def is_pure(self) -> bool:
        return self.validation.purity == Fraction(1, 1)

    def is_hermitian(self) -> bool:
        return True

    def is_positive_semidefinite(self) -> bool:
        return True

    def is_valid_state(self) -> bool:
        return True

    @classmethod
    def try_from_raw(
        cls, dim: int, entries: Sequence[object]
    ) -> Result[DensityMatrix, DomainError]:
        cand_res = DensityMatrixCandidate.try_from_raw(dim, entries)
        if isinstance(cand_res, Err):
            return cand_res
        return cand_res.value.validate()

    @classmethod
    def from_raw(cls, dim: int, entries: Sequence[object]) -> DensityMatrix:
        res = cls.try_from_raw(dim, entries)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value

    @classmethod
    def try_maximally_mixed(cls, dim: int) -> Result[DensityMatrix, DomainError]:
        if isinstance(dim, bool) or not isinstance(dim, int) or dim <= 0:
            return Err(
                DomainError("INVALID_DIMENSION", f"dim must be positive int, got {dim!r}"),
                refusal=True,
            )
        diag_val = GaussianRational(Fraction(1, dim), Fraction(0, 1))
        mat_res = BasicMatrix.identity(dim, GaussianRational.zero(), diag_val)
        if isinstance(mat_res, Err):
            return Err(mat_res.error.to_domain_error(), refusal=True)
        return DensityMatrixCandidate(mat_res.value).validate()

    @classmethod
    def maximally_mixed(cls, dim: int) -> DensityMatrix:
        res = cls.try_maximally_mixed(dim)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value

    @classmethod
    def try_from_amplitudes(
        cls, amplitudes: Sequence[object]
    ) -> Result[DensityMatrix, DomainError]:
        if len(amplitudes) == 0:
            return Err(
                DomainError("INVALID_DIMENSION", "State vector must be non-empty"),
                refusal=True,
            )
        ket_res = _coerce_entry_sequence(amplitudes)
        if isinstance(ket_res, Err):
            return ket_res
        norm_sq = sum((amp.norm_sq() for amp in ket_res.value), Fraction(0, 1))
        if norm_sq != Fraction(1, 1):
            return Err(
                DomainError("UNNORMALIZED_STATE", f"State norm squared must be 1, got {norm_sq}"),
                refusal=True,
            )
        proj_res = outer_product(ket_res.value, ket_res.value)
        if isinstance(proj_res, Err):
            return Err(proj_res.error.to_domain_error(), refusal=True)
        return DensityMatrixCandidate(proj_res.value).validate()

    @classmethod
    def from_amplitudes(cls, amplitudes: Sequence[object]) -> DensityMatrix:
        res = cls.try_from_amplitudes(amplitudes)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value

    @classmethod
    def pure_state(cls, amplitudes: Sequence[object]) -> DensityMatrix:
        return cls.from_amplitudes(amplitudes)

    @classmethod
    def try_from_diagonal_probs(
        cls, probs: Sequence[object]
    ) -> Result[DensityMatrix, DomainError]:
        if len(probs) == 0:
            return Err(
                DomainError("INVALID_DIMENSION", "Probability vector must be non-empty"),
                refusal=True,
            )
        exact_probs: list[Fraction] = []
        for idx, p in enumerate(probs):
            f_res = coerce_exact_fraction(p)
            if isinstance(f_res, Err):
                return f_res
            if f_res.value < 0:
                return Err(
                    DomainError("INVALID_DENSITY_MATRIX", f"Negative probability at index {idx}"),
                    refusal=True,
                )
            exact_probs.append(f_res.value)
        if sum(exact_probs, Fraction(0, 1)) != Fraction(1, 1):
            return Err(
                DomainError("UNNORMALIZED_STATE", "Diagonal probabilities must sum to 1"),
                refusal=True,
            )
        dim = len(exact_probs)
        mat_res = BasicMatrix.try_from_fn(
            dim,
            dim,
            lambda r, c: (
                GaussianRational(exact_probs[r], Fraction(0, 1))
                if r == c
                else GaussianRational.zero()
            ),
        )
        if isinstance(mat_res, Err):
            return Err(mat_res.error.to_domain_error(), refusal=True)
        return DensityMatrixCandidate(mat_res.value).validate()

    @classmethod
    def from_diagonal_probs(cls, probs: Sequence[object]) -> DensityMatrix:
        res = cls.try_from_diagonal_probs(probs)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value

    def try_mixture(
        self, weight: object, other: DensityMatrix
    ) -> Result[DensityMatrix, DomainError]:
        """Construct exact convex mixture w*self + (1 - w)*other for w in [0, 1] intersect Q."""
        w_res = coerce_exact_fraction(weight)
        if isinstance(w_res, Err):
            return w_res
        w = w_res.value
        if w < 0 or w > 1:
            return Err(
                DomainError("INVALID_WEIGHT", f"Mixture weight must lie in [0, 1], got {w}"),
                refusal=True,
            )
        if self.dim != other.dim:
            return Err(
                DomainError("SHAPE_MISMATCH", f"Dimensions differ: {self.dim} != {other.dim}"),
                refusal=True,
            )
        w_g = GaussianRational(w, Fraction(0, 1))
        one_minus_w_g = GaussianRational(Fraction(1, 1) - w, Fraction(0, 1))
        entries = tuple(
            w_g * a_ij + one_minus_w_g * b_ij
            for a_ij, b_ij in zip(self.data, other.data, strict=True)
        )
        return DensityMatrix.try_from_raw(self.dim, entries)

    def partial_trace_a(
        self, dim_a: int, dim_b: int
    ) -> Result[DensityMatrix, DomainError]:
        """Trace out subsystem A in H_A tensor H_B, returning reduced state on H_B."""
        if (
            isinstance(dim_a, bool)
            or isinstance(dim_b, bool)
            or dim_a <= 0
            or dim_b <= 0
        ):
            return Err(
                DomainError(
                    "INVALID_DIMENSION",
                    f"Subsystem dimensions must be positive ints: ({dim_a}, {dim_b})",
                ),
                refusal=True,
            )
        if dim_a * dim_b != self.dim:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"({dim_a} * {dim_b}) != {self.dim}",
                ),
                refusal=True,
            )
        entries: list[GaussianRational] = []
        for j1 in range(dim_b):
            for j2 in range(dim_b):
                acc = GaussianRational.zero()
                for k in range(dim_a):
                    acc = acc + self.entry(k * dim_b + j1, k * dim_b + j2)
                entries.append(acc)
        return DensityMatrix.try_from_raw(dim_b, entries)

    def partial_trace_b(
        self, dim_a: int, dim_b: int
    ) -> Result[DensityMatrix, DomainError]:
        """Trace out subsystem B in H_A tensor H_B, returning reduced state on H_A."""
        if (
            isinstance(dim_a, bool)
            or isinstance(dim_b, bool)
            or dim_a <= 0
            or dim_b <= 0
        ):
            return Err(
                DomainError(
                    "INVALID_DIMENSION",
                    f"Subsystem dimensions must be positive ints: ({dim_a}, {dim_b})",
                ),
                refusal=True,
            )
        if dim_a * dim_b != self.dim:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"({dim_a} * {dim_b}) != {self.dim}",
                ),
                refusal=True,
            )
        entries: list[GaussianRational] = []
        for i1 in range(dim_a):
            for i2 in range(dim_a):
                acc = GaussianRational.zero()
                for k in range(dim_b):
                    acc = acc + self.entry(i1 * dim_b + k, i2 * dim_b + k)
                entries.append(acc)
        return DensityMatrix.try_from_raw(dim_a, entries)

    @staticmethod
    def partial_trace(rho: DensityMatrix, keep_dim: int) -> DensityMatrix:
        res = try_partial_trace(rho, keep_dim)
        if isinstance(res, Err):
            raise _raise_from_domain_error(res.error)
        return res.value


def try_partial_trace(
    rho: DensityMatrix, keep_dim: int
) -> Result[DensityMatrix, DomainError]:
    """Trace out trailing subsystem of dimension rho.dim // keep_dim."""
    if isinstance(keep_dim, bool) or not isinstance(keep_dim, int) or keep_dim <= 0:
        return Err(
            DomainError("INVALID_DIMENSION", f"keep_dim must be positive int, got {keep_dim!r}"),
            refusal=True,
        )
    if rho.dim % keep_dim != 0:
        return Err(
            DomainError(
                "INCOMPATIBLE_DIMENSION",
                f"keep_dim={keep_dim} does not divide dim={rho.dim}",
            ),
            refusal=True,
        )
    return rho.partial_trace_b(keep_dim, rho.dim // keep_dim)


def _validate_unique_int_events(
    events: Sequence[int], label: str
) -> DomainError | None:
    if not events:
        return DomainError("INVALID_DIMENSION", f"{label} must be non-empty")
    for ev in events:
        if isinstance(ev, bool) or not isinstance(ev, int):
            return DomainError("INVALID_LABEL", f"{label} label must be int, got {ev!r}")
    if len(set(events)) != len(events):
        return DomainError("DUPLICATE_EVENT", f"{label} must contain unique labels")
    return None


def _validate_qubit_event_subset(
    dim: int,
    source_events: Sequence[int],
    keep_events: Sequence[int],
) -> Result[tuple[dict[int, int], tuple[int, ...]], DomainError]:
    for events, label in ((source_events, "source_events"), (keep_events, "keep_events")):
        err = _validate_unique_int_events(events, label)
        if err is not None:
            return Err(err, refusal=True)
    expected_dim = 1 << len(source_events)
    if dim != expected_dim:
        return Err(
            DomainError(
                "INCOMPATIBLE_DIMENSION",
                f"DensityMatrix dim={dim} != 2^{len(source_events)}={expected_dim}",
            ),
            refusal=True,
        )
    src_pos = {ev: idx for idx, ev in enumerate(source_events)}
    for ev in keep_events:
        if ev not in src_pos:
            return Err(
                DomainError(
                    "INVALID_SUBSYSTEM_SUBSET",
                    f"Keep event {ev} is not in source_events",
                ),
                refusal=True,
            )
    keep_set = set(keep_events)
    traced = tuple(ev for ev in source_events if ev not in keep_set)
    return Ok((src_pos, traced))


def _pack_bitmask(index: int, shifts: tuple[int, ...]) -> int:
    n_bits = len(shifts)
    mask = 0
    for pos, shift in enumerate(shifts):
        if (index >> (n_bits - 1 - pos)) & 1:
            mask |= 1 << shift
    return mask


def try_partial_trace_qubits(
    rho: DensityMatrix,
    source_events: Sequence[int],
    keep_events: Sequence[int],
) -> Result[DensityMatrix, DomainError]:
    """Trace out source_events not in keep_events, preserving keep_events tensor order."""
    val_res = _validate_qubit_event_subset(rho.dim, source_events, keep_events)
    if isinstance(val_res, Err):
        return val_res
    src_pos, traced = val_res.value
    n_src = len(source_events)
    keep_dim = 1 << len(keep_events)

    keep_shifts = tuple(n_src - 1 - src_pos[ev] for ev in keep_events)
    traced_shifts = tuple(n_src - 1 - src_pos[ev] for ev in traced)
    row_masks = tuple(_pack_bitmask(r, keep_shifts) for r in range(keep_dim))
    trace_masks = tuple(_pack_bitmask(t, traced_shifts) for t in range(1 << len(traced)))

    entries: list[GaussianRational] = []
    for base_r in row_masks:
        for base_c in row_masks:
            acc = GaussianRational.zero()
            for t_bits in trace_masks:
                acc = acc + rho.entry(base_r | t_bits, base_c | t_bits)
            entries.append(acc)
    return DensityMatrix.try_from_raw(keep_dim, entries)


def try_entrywise_l1_distance(
    a: DensityMatrix, b: DensityMatrix
) -> Result[Fraction, DomainError]:
    """Return checked exact rational componentwise L1 distance."""
    if a.dim != b.dim:
        return Err(
            DomainError("SHAPE_MISMATCH", f"Dimension mismatch: {a.dim} vs {b.dim}"),
            refusal=True,
        )
    return Ok(
        sum(
            ((x - y).l1_component_norm() for x, y in zip(a.data, b.data, strict=True)),
            Fraction(0, 1),
        )
    )


def try_hilbert_schmidt_distance_sq(
    a: DensityMatrix, b: DensityMatrix
) -> Result[Fraction, DomainError]:
    """Return checked exact rational (1/2) Tr((a - b)^2)."""
    if a.dim != b.dim:
        return Err(
            DomainError("SHAPE_MISMATCH", f"Dimension mismatch: {a.dim} vs {b.dim}"),
            refusal=True,
        )
    diff_res = a.matrix.sub(b.matrix)
    if isinstance(diff_res, Err):
        return Err(diff_res.error.to_domain_error(), refusal=True)
    sq_res = hs_inner(diff_res.value, diff_res.value)
    if isinstance(sq_res, Err):
        return Err(sq_res.error.to_domain_error(), refusal=True)
    return Ok(Fraction(1, 2) * sq_res.value.re)


def entrywise_l1_distance(a: DensityMatrix, b: DensityMatrix) -> Fraction:
    """Return exact rational componentwise L1 sum_{i,j} (|Re(a-b)| + |Im(a-b)|)."""
    if a.dim != b.dim:
        raise ValueError(f"SHAPE_MISMATCH: {a.dim} vs {b.dim}")
    return sum(
        ((x - y).l1_component_norm() for x, y in zip(a.data, b.data, strict=True)),
        Fraction(0, 1),
    )


def hilbert_schmidt_distance_sq(a: DensityMatrix, b: DensityMatrix) -> Fraction:
    """Return exact rational (1/2) Tr((a - b)^2) in [0, 1] intersect Q."""
    if a.dim != b.dim:
        raise ValueError(f"SHAPE_MISMATCH: {a.dim} vs {b.dim}")
    diff_res = a.matrix.sub(b.matrix)
    if isinstance(diff_res, Err):
        raise ValueError(diff_res.error.message)
    sq_res = hs_inner(diff_res.value, diff_res.value)
    if isinstance(sq_res, Err):
        raise ValueError(sq_res.error.message)
    return Fraction(1, 2) * sq_res.value.re


def _exact_rational_sqrt(val: Fraction) -> Fraction | None:
    if val < 0:
        return None
    prod = val.numerator * val.denominator
    root = isqrt(prod)
    if root * root != prod:
        return None
    return Fraction(root, val.denominator)


def _is_diagonal_matrix(mat: BasicMatrix[GaussianRational]) -> bool:
    n = mat.rows()
    for r in range(n):
        for c in range(n):
            if r != c and not mat.entry(r, c).is_zero():
                return False
    return True


def _irrational_spectrum_refusal() -> Result[Fraction, DomainError]:
    return Err(
        DomainError(
            "IRRATIONAL_SPECTRUM",
            "Exact Schatten-1 distance is irrational over Q; "
            "use hilbert_schmidt_distance_sq or entrywise_l1_distance",
        ),
        refusal=True,
    )


def _unsupported_spectrum_refusal() -> Result[Fraction, DomainError]:
    return Err(
        DomainError(
            "UNSUPPORTED_SPECTRUM",
            "Exact rational Schatten-1 decidability outside supported spectral degree/height; "
            "use hilbert_schmidt_distance_sq or entrywise_l1_distance",
        ),
        refusal=True,
    )


def _try_scalar_or_rank2_schatten1(
    diff: BasicMatrix[GaussianRational], hs_sq: Fraction
) -> Result[Fraction, DomainError] | None:
    dim = diff.rows()
    d2_res = diff.mul(diff, GaussianRational.zero())
    if isinstance(d2_res, Err):
        return Err(d2_res.error.to_domain_error(), refusal=True)
    d2 = d2_res.value

    c_val = (Fraction(2, 1) * hs_sq) / Fraction(dim, 1)
    c_eye_res = BasicMatrix.identity(
        dim, GaussianRational.zero(), GaussianRational(c_val, Fraction(0, 1))
    )
    if isinstance(c_eye_res, Ok) and d2 == c_eye_res.value:
        root_c = _exact_rational_sqrt(c_val)
        if root_c is not None:
            return Ok(Fraction(dim, 2) * root_c)
        return _irrational_spectrum_refusal()

    d3_res = d2.mul(diff, GaussianRational.zero())
    if isinstance(d3_res, Err):
        return Err(d3_res.error.to_domain_error(), refusal=True)
    scale = GaussianRational(hs_sq, Fraction(0, 1))
    scaled_res = diff.map(lambda entry: scale * entry)
    if isinstance(scaled_res, Ok) and d3_res.value == scaled_res.value:
        root_s = _exact_rational_sqrt(hs_sq)
        if root_s is not None:
            return Ok(root_s)
        return _irrational_spectrum_refusal()
    return None


def _hermitian_charpoly_monic(
    diff: BasicMatrix[GaussianRational],
) -> list[Fraction] | None:
    """Compute exact monic characteristic polynomial of Hermitian diff via Faddeev-LeVerrier."""
    dim = diff.rows()
    eye_res = BasicMatrix.identity(dim, GaussianRational.zero(), GaussianRational.one())
    if isinstance(eye_res, Err):
        return None
    m_mat = eye_res.value
    coeffs: list[Fraction] = [Fraction(1, 1)]
    for step in range(1, dim + 1):
        am_res = diff.mul(m_mat, GaussianRational.zero())
        if isinstance(am_res, Err):
            return None
        tr_res = trace_gaussian(am_res.value)
        if isinstance(tr_res, Err):
            return None
        c_k = -tr_res.value.re / Fraction(step, 1)
        coeffs.append(c_k)
        if step < dim:
            shift_res = BasicMatrix.identity(
                dim,
                GaussianRational.zero(),
                GaussianRational(c_k, Fraction(0, 1)),
            )
            if isinstance(shift_res, Err):
                return None
            next_m = am_res.value.add(shift_res.value)
            if isinstance(next_m, Err):
                return None
            m_mat = next_m.value
    return coeffs


def _positive_divisors(num: int) -> list[int]:
    limit = isqrt(num)
    divs: list[int] = []
    for cand in range(1, limit + 1):
        if num % cand == 0:
            divs.append(cand)
            if cand * cand != num:
                divs.append(num // cand)
    divs.sort()
    return divs


def _eval_and_deflate_poly(
    poly: list[Fraction], root: Fraction
) -> list[Fraction] | None:
    quotient: list[Fraction] = [poly[0]]
    for coeff in poly[1:-1]:
        quotient.append(coeff + root * quotient[-1])
    remainder = poly[-1] + root * quotient[-1]
    if remainder != 0:
        return None
    return quotient


def _rational_root_candidates(int_poly: list[int]) -> list[Fraction]:
    lead_divs = _positive_divisors(abs(int_poly[0]))
    tail_divs = _positive_divisors(abs(int_poly[-1]))
    seen: set[Fraction] = set()
    for p_val in tail_divs:
        for q_val in lead_divs:
            if gcd(p_val, q_val) == 1:
                pos = Fraction(p_val, q_val)
                seen.add(pos)
                seen.add(-pos)
    return sorted(seen)


def _deflate_rational_roots(
    coeffs: list[Fraction],
) -> tuple[Fraction, list[Fraction]] | None:
    poly = list(coeffs)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    if len(poly) == 1:
        return (Fraction(0, 1), poly)
    common_den = lcm(*(c.denominator for c in poly))
    int_poly = [int(c * common_den) for c in poly]
    common_div = gcd(*int_poly)
    int_poly = [val // common_div for val in int_poly]
    if abs(int_poly[0]) > _MAX_RRT_COEFF_HEIGHT or abs(int_poly[-1]) > _MAX_RRT_COEFF_HEIGHT:
        return None
    abs_sum = Fraction(0, 1)
    for cand in _rational_root_candidates(int_poly):
        while len(poly) > 1:
            deflated = _eval_and_deflate_poly(poly, cand)
            if deflated is None:
                break
            abs_sum += abs(cand)
            poly = deflated
    return (abs_sum, poly)


def _try_charpoly_schatten1(
    diff: BasicMatrix[GaussianRational],
) -> Result[Fraction, DomainError]:
    if diff.rows() > _MAX_CHARPOLY_DIM:
        return _unsupported_spectrum_refusal()
    coeffs = _hermitian_charpoly_monic(diff)
    if coeffs is None:
        return _unsupported_spectrum_refusal()
    deflated = _deflate_rational_roots(coeffs)
    if deflated is None:
        return _unsupported_spectrum_refusal()
    abs_sum, rem_poly = deflated
    rem_deg = len(rem_poly) - 1
    if rem_deg == 0:
        return Ok(Fraction(1, 2) * abs_sum)
    if rem_deg == 2:
        b1, b0 = rem_poly[1], rem_poly[2]
        if b0 > 0:
            return Ok(Fraction(1, 2) * (abs_sum + abs(b1)))
        if b0 < 0:
            return _irrational_spectrum_refusal()
    return _unsupported_spectrum_refusal()


def try_schatten1_distance(
    a: DensityMatrix, b: DensityMatrix
) -> Result[Fraction, DomainError]:
    """Compute exact rational trace distance (1/2)||a - b||_1 when decidable over Q."""
    if a.dim != b.dim:
        return Err(
            DomainError("SHAPE_MISMATCH", f"Dimension mismatch: {a.dim} vs {b.dim}"),
            refusal=True,
        )
    diff_res = a.matrix.sub(b.matrix)
    if isinstance(diff_res, Err):
        return Err(diff_res.error.to_domain_error(), refusal=True)
    diff = diff_res.value
    if _is_diagonal_matrix(diff):
        half_sum = Fraction(1, 2) * sum(
            (abs(diff.entry(i, i).re) for i in range(diff.rows())),
            Fraction(0, 1),
        )
        return Ok(half_sum)
    hs_sq = hilbert_schmidt_distance_sq(a, b)
    if hs_sq == 0:
        return Ok(Fraction(0, 1))
    fast_res = _try_scalar_or_rank2_schatten1(diff, hs_sq)
    if fast_res is not None:
        return fast_res
    return _try_charpoly_schatten1(diff)


def schatten1_distance(a: DensityMatrix, b: DensityMatrix) -> Fraction:
    """Return exact rational trace distance (1/2)||a - b||_1, raising ValueError on refusal."""
    res = try_schatten1_distance(a, b)
    if isinstance(res, Err):
        raise ValueError(f"{res.error.code}: {res.error.message}")
    return res.value


__all__ = [
    "DensityMatrix",
    "DensityMatrixCandidate",
    "DensityMatrixValidationReport",
    "entrywise_l1_distance",
    "hilbert_schmidt_distance_sq",
    "schatten1_distance",
    "try_entrywise_l1_distance",
    "try_hilbert_schmidt_distance_sq",
    "try_partial_trace",
    "try_partial_trace_qubits",
    "try_schatten1_distance",
]
