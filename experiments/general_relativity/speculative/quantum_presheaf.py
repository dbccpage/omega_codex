"""Quantum presheaf, Cech 0-coboundary norm, and Sorkin decoherence functional over a causal set.

Decomposed and repaired from speculative/quantum_presheaf.py:
- Self-contained CausalEvent and CausalSet (removes missing anomalon_kernel imports).
- DensityMatrix rejects nonfinite entries and nonfinite/negative tolerances before verifying
  Hermiticity, unit trace, and positive semidefiniteness.
- partial_trace_qubits validates unique integer factor labels and permutes surviving ket/bra axes
  into the requested keep_events order.
- DecoherenceFunctional identifies initial subsystems by explicit named event-factor labels (or a
  single common Hilbert dimension when not event-indexed), preserving chain weights under event
  relabeling.
- CechCohomology refuses incomplete covering-edge assignments and provides explicit edge-coverage
  reporting; evaluate_overlap_compatibility separates Hasse-edge agreement from shared-past
  overlap compatibility (needed for joint-state feasibility).
- PresheafMeasureReceipt preserves raw chain weights, marks conditioning undefined when total raw
  weight vanishes, and records NOT_RUN when fewer than 3 chains exist for Sorkin I_3.

AuthorityEffect: None.
"""

from __future__ import annotations

import cmath
import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Literal

import numpy as np

from .core import (
    DomainError,
    Err,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_int,
    guard_nonnegative_float,
)

CechCoverageStatus = Literal["COMPLETE", "INCOMPLETE_ASSIGNMENT", "TRIVIAL_NO_EDGES"]


def _is_finite_complex(val: object) -> bool:
    if isinstance(val, bool) or not isinstance(val, (int, float, complex)):
        return False
    cval = complex(val)
    return math.isfinite(cval.real) and math.isfinite(cval.imag)


def _validate_unique_event_tuple(
    labels: Sequence[int], name: str, *, allow_empty: bool = False
) -> Result[tuple[int, ...], DomainError]:
    if not allow_empty and not labels:
        return Err(DomainError("EMPTY_FACTORS", f"{name} must be non-empty"), refusal=True)
    out: list[int] = []
    for idx, item in enumerate(labels):
        chk = guard_int(item, f"{name}[{idx}]")
        if isinstance(chk, Err):
            return chk
        out.append(chk.value)
    if len(set(out)) != len(out):
        return Err(
            DomainError("DUPLICATE_FACTORS", f"{name} must not contain duplicate labels: {out}"),
            refusal=True,
        )
    return Ok(tuple(out))


@dataclass(frozen=True, slots=True)
class CausalEvent:
    """Discrete event in a causal poset with optional spacetime coordinates."""

    label: int
    coords: tuple[float, ...] = ()

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CausalEvent):
            return False
        return (self.label, self.coords) == (other.label, other.coords)


def _validate_causal_links(
    labels: list[int], covering_links: Sequence[tuple[int, int]]
) -> Result[dict[int, set[int]], DomainError]:
    if len(set(labels)) != len(labels):
        return Err(
            DomainError("DUPLICATE_EVENT", "Event labels must be unique"),
            refusal=True,
        )
    label_set = set(labels)
    adj: dict[int, set[int]] = {lbl: set() for lbl in labels}
    for u, v in covering_links:
        if u not in label_set or v not in label_set:
            return Err(
                DomainError("UNKNOWN_EVENT", f"Edge ({u}, {v}) references unknown event"),
                refusal=True,
            )
        if u == v:
            return Err(
                DomainError("SELF_LOOP", f"Causal link ({u}, {v}) is not irreflexive"),
                refusal=True,
            )
        adj[u].add(v)
    return Ok(adj)


@dataclass(frozen=True, slots=True)
class CausalSet:
    """Locally finite causal poset (C, <=) with transitive closure."""

    events: tuple[CausalEvent, ...]
    relations: tuple[tuple[int, int], ...]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CausalSet):
            return False
        return (self.events, self.relations) == (other.events, other.relations)

    @property
    def size(self) -> int:
        return len(self.events)

    @staticmethod
    def build(
        events: Sequence[CausalEvent],
        covering_links: Sequence[tuple[int, int]],
    ) -> Result[CausalSet, DomainError]:
        """Construct a verified acyclic causal poset with reflexive-transitive closure."""
        labels = [e.label for e in events]
        adj_res = _validate_causal_links(labels, covering_links)
        if isinstance(adj_res, Err):
            return adj_res
        adj = adj_res.value

        closure: dict[int, set[int]] = {lbl: set() for lbl in labels}
        for start in labels:
            stack = list(adj[start])
            visited: set[int] = set()
            while stack:
                curr = stack.pop()
                if curr == start:
                    return Err(
                        DomainError("CAUSAL_CYCLE", f"Cycle detected at event {start}"),
                        refusal=True,
                    )
                if curr not in visited:
                    visited.add(curr)
                    stack.extend(adj[curr])
            closure[start] = visited | {start}

        rels = tuple(sorted((u, v) for u, vs in closure.items() for v in vs))
        sorted_events = tuple(sorted(events, key=lambda e: e.label))
        return Ok(CausalSet(events=sorted_events, relations=rels))

    def precedes(self, a: CausalEvent, b: CausalEvent) -> bool:
        """Return True iff a <= b in the causal order."""
        return (a.label, b.label) in self.relations

    def strictly_precedes(self, a: CausalEvent, b: CausalEvent) -> bool:
        """Return True iff a < b in the causal order."""
        return a.label != b.label and (a.label, b.label) in self.relations

    def causal_past_labels(self, x: CausalEvent) -> tuple[int, ...]:
        """Return sorted tuple of event labels in J^-(x) = {y in C : y <= x}."""
        return tuple(sorted(e.label for e in self.events if self.precedes(e, x)))

    def covering_edges(self) -> tuple[tuple[CausalEvent, CausalEvent], ...]:
        """Return Hasse covering edges (a, b) where a < b and no z satisfies a < z < b."""
        edges: list[tuple[CausalEvent, CausalEvent]] = []
        for a in self.events:
            for b in self.events:
                if self.strictly_precedes(a, b) and not any(
                    self.strictly_precedes(a, z) and self.strictly_precedes(z, b)
                    for z in self.events
                ):
                    edges.append((a, b))
        return tuple(edges)


@dataclass(frozen=True, slots=True)
class DensityMatrix:
    """Finite-dimensional density operator rho in C^{d x d} stored as a row-major tuple."""

    dim: int
    data: tuple[complex, ...]

    def __post_init__(self) -> None:
        chk = guard_int(self.dim, "dim", min_val=1)
        if isinstance(chk, Err):
            raise ValueError(chk.error.message)
        if len(self.data) != self.dim * self.dim:
            raise ValueError(f"Expected {self.dim**2} entries, got {len(self.data)}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DensityMatrix):
            return False
        return (self.dim, self.data) == (other.dim, other.data)

    def has_all_finite_entries(self) -> bool:
        return all(_is_finite_complex(v) for v in self.data)

    def to_matrix(self) -> np.ndarray:
        return np.asarray(self.data, dtype=complex).reshape(self.dim, self.dim)

    def entry(self, i: int, j: int) -> complex:
        return self.data[i * self.dim + j]

    def trace(self) -> float:
        return float(sum(complex(self.data[i * self.dim + i]).real for i in range(self.dim)))

    def purity(self) -> float:
        """Compute Tr(rho^2) in O(d^2) via matrix trace Tr(rho @ rho)."""
        mat = self.to_matrix()
        return float(np.trace(mat @ mat).real)

    def is_pure(self, tol: float = 1e-9) -> bool:
        if isinstance(tol, bool) or not isinstance(tol, (int, float)):
            return False
        ftol = float(tol)
        if not math.isfinite(ftol) or ftol < 0.0 or not self.has_all_finite_entries():
            return False
        return abs(self.purity() - 1.0) <= ftol

    def validate_physical_state(
        self, tol: float = 1e-8
    ) -> Result[DensityMatrix, DomainError]:
        """Verify finite entries, finite tol >= 0, Hermiticity, unit trace, and PSD."""
        tol_res = guard_nonnegative_float(tol, "tol")
        if isinstance(tol_res, Err):
            return tol_res
        ftol = tol_res.value
        if not self.has_all_finite_entries():
            return Err(
                DomainError("NON_FINITE_ENTRY", "DensityMatrix contains NaN or infinite entry"),
                refusal=True,
            )

        mat = self.to_matrix()
        herm_err = float(np.max(np.abs(mat - mat.conj().T)))
        if not (herm_err <= ftol):
            return Err(
                DomainError(
                    "NON_HERMITIAN", f"Max Hermiticity error {herm_err:.2e} > {ftol:.2e}"
                ),
                refusal=True,
            )
        tr_err = abs(float(np.trace(mat).real) - 1.0)
        if not (tr_err <= ftol):
            return Err(
                DomainError("NON_UNIT_TRACE", f"|Tr(rho) - 1| = {tr_err:.2e} > {ftol:.2e}"),
                refusal=True,
            )
        eigvals = np.linalg.eigvalsh(0.5 * (mat + mat.conj().T))
        min_eig = float(np.min(eigvals))
        if not (min_eig >= -ftol):
            return Err(
                DomainError(
                    "NOT_POSITIVE_SEMIDEFINITE",
                    f"Minimum eigenvalue {min_eig:.2e} < -{ftol:.2e}",
                ),
                refusal=True,
            )
        return Ok(self)

    @staticmethod
    def pure_state(amplitudes: Sequence[complex]) -> Result[DensityMatrix, DomainError]:
        """Construct normalized pure state |psi><psi| from finite amplitude vector."""
        if not amplitudes:
            return Err(
                DomainError("EMPTY_AMPLITUDES", "Amplitude vector must be non-empty"),
                refusal=True,
            )
        if not all(_is_finite_complex(a) for a in amplitudes):
            return Err(
                DomainError("NON_FINITE_AMPLITUDE", "Amplitudes must be finite numbers"),
                refusal=True,
            )
        vec = np.asarray(amplitudes, dtype=complex)
        norm_sq = float(np.vdot(vec, vec).real)
        if not math.isfinite(norm_sq) or norm_sq <= 1e-15:
            return Err(
                DomainError("ZERO_NORM_STATE", "Amplitude vector has zero norm"),
                refusal=True,
            )
        psi = vec / math.sqrt(norm_sq)
        rho = np.outer(psi, psi.conj())
        d = len(amplitudes)
        return Ok(DensityMatrix(dim=d, data=tuple(complex(v) for v in rho.ravel())))

    @staticmethod
    def maximally_mixed(d: int) -> Result[DensityMatrix, DomainError]:
        """Construct I_d / d."""
        chk = guard_int(d, "d", min_val=1)
        if isinstance(chk, Err):
            return chk
        mat = np.eye(d, dtype=complex) / float(d)
        return Ok(DensityMatrix(dim=d, data=tuple(complex(v) for v in mat.ravel())))


def schatten1_trace_distance(
    rho: DensityMatrix, sigma: DensityMatrix
) -> Result[float, DomainError]:
    """Compute physical trace distance D(rho, sigma) = 1/2 ||rho - sigma||_1 in [0, 1]."""
    if rho.dim != sigma.dim:
        return Err(
            DomainError("DIMENSION_MISMATCH", f"Cannot compare dim {rho.dim} with dim {sigma.dim}"),
            refusal=True,
        )
    if not rho.has_all_finite_entries() or not sigma.has_all_finite_entries():
        return Err(
            DomainError("NON_FINITE_ENTRY", "Cannot compute trace distance on nonfinite state"),
            refusal=True,
        )
    diff = rho.to_matrix() - sigma.to_matrix()
    svals = np.linalg.svd(diff, compute_uv=False)
    return Ok(0.5 * float(np.sum(svals)))


def partial_trace_qubits(
    rho: DensityMatrix,
    source_events: tuple[int, ...],
    keep_events: tuple[int, ...],
) -> Result[DensityMatrix, DomainError]:
    """Trace out source_events \\ keep_events and permute axes to match keep_events order."""
    if not rho.has_all_finite_entries():
        return Err(
            DomainError("NON_FINITE_ENTRY", "State contains NaN or infinite entry"),
            refusal=True,
        )
    src_res = _validate_unique_event_tuple(source_events, "source_events")
    if isinstance(src_res, Err):
        return src_res
    keep_res = _validate_unique_event_tuple(keep_events, "keep_events")
    if isinstance(keep_res, Err):
        return keep_res
    src, keep = src_res.value, keep_res.value

    n_src = len(src)
    if rho.dim != (1 << n_src):
        return Err(
            DomainError(
                "QUBIT_FACTOR_MISMATCH",
                f"State dim {rho.dim} does not match 2^{n_src} for events {src}",
            ),
            refusal=True,
        )
    keep_set = set(keep)
    if not keep_set.issubset(set(src)):
        return Err(
            DomainError(
                "INVALID_SUBSET",
                f"keep_events {keep} must be a non-empty subset of {src}",
            ),
            refusal=True,
        )
    if keep == src:
        return Ok(rho)

    trace_indices = [i for i, lbl in enumerate(src) if lbl not in keep_set]
    tensor = rho.to_matrix().reshape((2,) * (2 * n_src))
    for ax in sorted(trace_indices, reverse=True):
        curr_n = tensor.ndim // 2
        tensor = np.trace(tensor, axis1=ax, axis2=ax + curr_n)

    surviving = [lbl for lbl in src if lbl in keep_set]
    n_keep = len(keep)
    if tuple(surviving) != keep:
        perm = [surviving.index(lbl) for lbl in keep]
        tensor = np.transpose(tensor, axes=[*perm, *(p + n_keep for p in perm)])

    d_keep = 1 << n_keep
    mat_keep = tensor.reshape(d_keep, d_keep)
    return Ok(DensityMatrix(dim=d_keep, data=tuple(complex(v) for v in mat_keep.ravel())))


def partial_trace_leading(
    rho: DensityMatrix, keep_dim: int
) -> Result[DensityMatrix, DomainError]:
    """Trace out trailing environment factor H_B of dimension rho.dim // keep_dim."""
    if not rho.has_all_finite_entries():
        return Err(
            DomainError("NON_FINITE_ENTRY", "State contains NaN or infinite entry"),
            refusal=True,
        )
    chk = guard_int(keep_dim, "keep_dim", min_val=1)
    if isinstance(chk, Err):
        return chk
    if rho.dim < keep_dim or rho.dim % keep_dim != 0:
        return Err(
            DomainError("INCOMPATIBLE_DIMENSION", f"keep_dim={keep_dim} does not divide {rho.dim}"),
            refusal=True,
        )
    if rho.dim == keep_dim:
        return Ok(rho)
    d_env = rho.dim // keep_dim
    tensor = rho.to_matrix().reshape(keep_dim, d_env, keep_dim, d_env)
    reduced = np.einsum("ikjk->ij", tensor)
    return Ok(DensityMatrix(dim=keep_dim, data=tuple(complex(v) for v in reduced.ravel())))


@dataclass(frozen=True, slots=True)
class QuantumPresheaf:
    """Immutable quantum presheaf Q: Caus(C)^op -> Hilb with partial-trace restriction maps."""

    causal_set: CausalSet
    dimensions: tuple[tuple[int, int], ...] = ()
    states: tuple[tuple[int, DensityMatrix], ...] = ()
    event_indexed_qubits: bool = False

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, QuantumPresheaf):
            return False
        return (
            self.causal_set,
            self.dimensions,
            self.states,
            self.event_indexed_qubits,
        ) == (
            other.causal_set,
            other.dimensions,
            other.states,
            other.event_indexed_qubits,
        )

    def local_dimension(self, event: CausalEvent) -> int:
        dim_map = dict(self.dimensions)
        if event.label in dim_map:
            return dim_map[event.label]
        past_len = len(self.causal_set.causal_past_labels(event))
        if self.event_indexed_qubits:
            return 1 << max(1, past_len)
        return 2

    def get_state(self, event: CausalEvent) -> DensityMatrix | None:
        return dict(self.states).get(event.label)

    def assign_state(
        self, event: CausalEvent, state: DensityMatrix
    ) -> Result[QuantumPresheaf, DomainError]:
        """Validate physical state and return a new QuantumPresheaf with state bound at event."""
        valid = state.validate_physical_state()
        if isinstance(valid, Err):
            return valid
        if self.event_indexed_qubits:
            expected_dim = 1 << len(self.causal_set.causal_past_labels(event))
            if state.dim != expected_dim:
                return Err(
                    DomainError(
                        "PAST_QUBIT_DIM_MISMATCH",
                        f"Event {event.label} requires dim 2^|past|={expected_dim}, "
                        f"got {state.dim}",
                    ),
                    refusal=True,
                )
        dims = dict(self.dimensions)
        st_map = dict(self.states)
        dims[event.label] = state.dim
        st_map[event.label] = state
        return Ok(
            QuantumPresheaf(
                causal_set=self.causal_set,
                dimensions=tuple(sorted(dims.items())),
                states=tuple(sorted(st_map.items())),
                event_indexed_qubits=self.event_indexed_qubits,
            )
        )

    def restriction(self, x: CausalEvent, y: CausalEvent) -> Result[DensityMatrix, DomainError]:
        """Restrict state from x to causal predecessor y <= x via partial trace."""
        if not self.causal_set.precedes(y, x):
            return Err(
                DomainError("ORDER_VIOLATION", f"Event {y.label} does not precede {x.label}"),
                refusal=True,
            )
        rho_x = self.get_state(x)
        if rho_x is None:
            return Err(
                DomainError("MISSING_STATE", f"No state assigned at event {x.label}"),
                refusal=True,
            )
        if self.event_indexed_qubits:
            past_x = self.causal_set.causal_past_labels(x)
            past_y = self.causal_set.causal_past_labels(y)
            return partial_trace_qubits(rho_x, past_x, past_y)
        d_y = self.local_dimension(y)
        return partial_trace_leading(rho_x, d_y)


@dataclass(frozen=True, slots=True)
class CechDefectReport:
    """Explicit coverage and defect report distinguishing zero defect from missing data."""

    total_covering_edges: int
    evaluated_edges: int
    missing_edges: int
    coverage_fraction: float
    status: CechCoverageStatus
    coboundary_l1_norm: float | None
    normalized_restriction_defect: float | None
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechDefectReport):
            return False
        return (
            self.total_covering_edges,
            self.evaluated_edges,
            self.missing_edges,
            self.coverage_fraction,
            self.status,
            self.coboundary_l1_norm,
            self.normalized_restriction_defect,
            self.authority_effect,
        ) == (
            other.total_covering_edges,
            other.evaluated_edges,
            other.missing_edges,
            other.coverage_fraction,
            other.status,
            other.coboundary_l1_norm,
            other.normalized_restriction_defect,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class CechCohomology:
    """Cech 0-coboundary restriction-defect evaluator over Hasse covering edges."""

    quantum_presheaf: QuantumPresheaf

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechCohomology):
            return False
        return self.quantum_presheaf == other.quantum_presheaf

    def evaluate_defect_report(self) -> Result[CechDefectReport, DomainError]:
        """Evaluate covering-edge restriction defects with explicit edge-coverage status."""
        edges = self.quantum_presheaf.causal_set.covering_edges()
        if not edges:
            return Ok(
                CechDefectReport(
                    total_covering_edges=0,
                    evaluated_edges=0,
                    missing_edges=0,
                    coverage_fraction=1.0,
                    status="TRIVIAL_NO_EDGES",
                    coboundary_l1_norm=0.0,
                    normalized_restriction_defect=0.0,
                )
            )
        total = 0.0
        evaluated = 0
        missing = 0
        for a, b in edges:
            rho_a = self.quantum_presheaf.get_state(a)
            rho_b = self.quantum_presheaf.get_state(b)
            if rho_a is None or rho_b is None:
                missing += 1
                continue
            restricted = self.quantum_presheaf.restriction(b, a)
            if isinstance(restricted, Err):
                return restricted
            dist = schatten1_trace_distance(restricted.value, rho_a)
            if isinstance(dist, Err):
                return dist
            total += dist.value
            evaluated += 1

        cov = float(evaluated) / float(len(edges))
        if missing > 0:
            return Ok(
                CechDefectReport(
                    total_covering_edges=len(edges),
                    evaluated_edges=evaluated,
                    missing_edges=missing,
                    coverage_fraction=cov,
                    status="INCOMPLETE_ASSIGNMENT",
                    coboundary_l1_norm=None,
                    normalized_restriction_defect=None,
                )
            )
        norm_val = float(total)
        return Ok(
            CechDefectReport(
                total_covering_edges=len(edges),
                evaluated_edges=evaluated,
                missing_edges=0,
                coverage_fraction=1.0,
                status="COMPLETE",
                coboundary_l1_norm=norm_val,
                normalized_restriction_defect=min(1.0, norm_val / float(len(edges))),
            )
        )

    def coboundary_l1_norm(self) -> Result[float, DomainError]:
        """Compute ||delta^0(rho)||_1 over all Hasse covering edges; refuse missing states."""
        rep = self.evaluate_defect_report()
        if isinstance(rep, Err):
            return rep
        if rep.value.status == "INCOMPLETE_ASSIGNMENT" or rep.value.coboundary_l1_norm is None:
            return Err(
                DomainError(
                    "INCOMPLETE_STATE_ASSIGNMENT",
                    f"{rep.value.missing_edges}/{rep.value.total_covering_edges} covering "
                    "edges lack state assignments",
                ),
                refusal=True,
            )
        return Ok(rep.value.coboundary_l1_norm)

    def normalized_restriction_defect(self) -> Result[float, DomainError]:
        """Return mean per-edge trace-distance restriction defect; refuse missing states."""
        rep = self.evaluate_defect_report()
        if isinstance(rep, Err):
            return rep
        if (
            rep.value.status == "INCOMPLETE_ASSIGNMENT"
            or rep.value.normalized_restriction_defect is None
        ):
            return Err(
                DomainError(
                    "INCOMPLETE_STATE_ASSIGNMENT",
                    f"{rep.value.missing_edges}/{rep.value.total_covering_edges} covering "
                    "edges lack state assignments",
                ),
                refusal=True,
            )
        return Ok(rep.value.normalized_restriction_defect)


@dataclass(frozen=True, slots=True)
class OverlapCompatibilityReceipt:
    """Comparison of Hasse-edge compatibility vs shared causal-past overlap compatibility."""

    hasse_coboundary_l1_norm: float
    hasse_diagram_compatible: bool
    overlaps_checked: int
    max_overlap_trace_distance: float
    overlap_compatible: bool
    hasse_compatible_but_overlap_infeasible: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, OverlapCompatibilityReceipt):
            return False
        return (
            self.hasse_coboundary_l1_norm,
            self.hasse_diagram_compatible,
            self.overlaps_checked,
            self.max_overlap_trace_distance,
            self.overlap_compatible,
            self.hasse_compatible_but_overlap_infeasible,
            self.authority_effect,
        ) == (
            other.hasse_coboundary_l1_norm,
            other.hasse_diagram_compatible,
            other.overlaps_checked,
            other.max_overlap_trace_distance,
            other.overlap_compatible,
            other.hasse_compatible_but_overlap_infeasible,
            other.authority_effect,
        )


def _pair_overlap_distance(
    qp: QuantumPresheaf, x: CausalEvent, y: CausalEvent
) -> Result[float | None, DomainError]:
    rho_x, rho_y = qp.get_state(x), qp.get_state(y)
    if rho_x is None or rho_y is None:
        return Err(
            DomainError("INCOMPLETE_STATE_ASSIGNMENT", "Missing state in overlap check"),
            refusal=True,
        )
    past_x = qp.causal_set.causal_past_labels(x)
    past_y = qp.causal_set.causal_past_labels(y)
    shared = tuple(sorted(set(past_x) & set(past_y)))
    if not shared:
        return Ok(None)
    rx = partial_trace_qubits(rho_x, past_x, shared)
    if isinstance(rx, Err):
        return rx
    ry = partial_trace_qubits(rho_y, past_y, shared)
    if isinstance(ry, Err):
        return ry
    dist = schatten1_trace_distance(rx.value, ry.value)
    if isinstance(dist, Err):
        return dist
    return Ok(dist.value)


def evaluate_overlap_compatibility(
    qp: QuantumPresheaf, *, tol: float = 1e-9
) -> Result[OverlapCompatibilityReceipt, DomainError]:
    """Check pairwise marginals on shared past intersections J^-(x) cap J^-(y)."""
    tol_res = guard_nonnegative_float(tol, "tol")
    if isinstance(tol_res, Err):
        return tol_res
    if not qp.event_indexed_qubits:
        return Err(
            DomainError(
                "REQUIRES_EVENT_INDEXED_QUBITS",
                "Overlap marginal comparison requires event_indexed_qubits=True",
            ),
            refusal=True,
        )
    hasse_res = CechCohomology(qp).coboundary_l1_norm()
    if isinstance(hasse_res, Err):
        return hasse_res

    evs = qp.causal_set.events
    overlaps = 0
    max_dist = 0.0
    for i in range(len(evs)):
        for j in range(i + 1, len(evs)):
            pair_res = _pair_overlap_distance(qp, evs[i], evs[j])
            if isinstance(pair_res, Err):
                return pair_res
            if pair_res.value is not None:
                overlaps += 1
                max_dist = max(max_dist, pair_res.value)

    hasse_ok = hasse_res.value <= tol_res.value
    overlap_ok = max_dist <= tol_res.value
    return Ok(
        OverlapCompatibilityReceipt(
            hasse_coboundary_l1_norm=hasse_res.value,
            hasse_diagram_compatible=hasse_ok,
            overlaps_checked=overlaps,
            max_overlap_trace_distance=max_dist,
            overlap_compatible=overlap_ok,
            hasse_compatible_but_overlap_infeasible=(hasse_ok and not overlap_ok),
        )
    )


@dataclass(frozen=True, slots=True)
class DecoherenceFunctional:
    """Bilinear Sorkin decoherence functional D(alpha, beta) = Tr(K_beta rho_init K_alpha^dag)."""

    quantum_presheaf: QuantumPresheaf
    initial_state: DensityMatrix
    initial_factors: tuple[int, ...] | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DecoherenceFunctional):
            return False
        return (self.quantum_presheaf, self.initial_state, self.initial_factors) == (
            other.quantum_presheaf,
            other.initial_state,
            other.initial_factors,
        )

    def _resolve_target_factors(
        self, chain: Sequence[CausalEvent]
    ) -> Result[tuple[int, ...] | None, DomainError]:
        if self.initial_factors is not None:
            fac_res = _validate_unique_event_tuple(self.initial_factors, "initial_factors")
            if isinstance(fac_res, Err):
                return fac_res
            facs = fac_res.value
            if self.initial_state.dim != (1 << len(facs)):
                return Err(
                    DomainError(
                        "INITIAL_FACTOR_DIM_MISMATCH",
                        f"initial_state.dim={self.initial_state.dim} != 2^{len(facs)}",
                    ),
                    refusal=True,
                )
            return Ok(facs)
        if self.quantum_presheaf.event_indexed_qubits:
            if not chain:
                return Err(
                    DomainError("EMPTY_CHAIN", "Cannot infer initial subsystem on empty chain"),
                    refusal=True,
                )
            root_facs = self.quantum_presheaf.causal_set.causal_past_labels(chain[0])
            if self.initial_state.dim != (1 << len(root_facs)):
                return Err(
                    DomainError(
                        "AMBIGUOUS_INITIAL_SUBSYSTEM",
                        "Supply explicit initial_factors when initial_state.dim != 2^|J^-(root)|",
                    ),
                    refusal=True,
                )
            return Ok(root_facs)
        return Ok(None)

    def _restrict_to_initial_carrier(
        self, ev: CausalEvent, rho_ev: DensityMatrix, target_factors: tuple[int, ...] | None
    ) -> Result[DensityMatrix, DomainError]:
        if target_factors is not None:
            past_ev = self.quantum_presheaf.causal_set.causal_past_labels(ev)
            return partial_trace_qubits(rho_ev, past_ev, target_factors)
        if rho_ev.dim != self.initial_state.dim:
            return Err(
                DomainError(
                    "UNIDENTIFIED_SUBSYSTEM",
                    f"Event {ev.label} state dim {rho_ev.dim} != initial dim "
                    f"{self.initial_state.dim}; enable event_indexed_qubits or initial_factors",
                ),
                refusal=True,
            )
        return Ok(rho_ev)

    def _link_step_matrix(
        self,
        a: CausalEvent,
        b: CausalEvent,
        d0: int,
        target_factors: tuple[int, ...] | None,
    ) -> Result[np.ndarray, DomainError]:
        if not self.quantum_presheaf.causal_set.strictly_precedes(a, b):
            return Err(
                DomainError("INVALID_CHAIN_LINK", f"({a.label} -> {b.label}) is not a causal link"),
                refusal=True,
            )
        phase = (
            cmath.exp(1j * (b.coords[0] - a.coords[0]))
            if a.coords and b.coords
            else complex(1.0, 0.0)
        )
        rho_a = self.quantum_presheaf.get_state(a)
        rho_b = self.quantum_presheaf.get_state(b)
        if rho_a is None or rho_b is None:
            return Err(
                DomainError(
                    "INCOMPLETE_STATE_ASSIGNMENT",
                    f"Missing assigned state along causal link ({a.label} -> {b.label})",
                ),
                refusal=True,
            )
        proj_a = self._restrict_to_initial_carrier(a, rho_a, target_factors)
        if isinstance(proj_a, Err):
            return Err(proj_a.error, refusal=True)
        proj_b = self._restrict_to_initial_carrier(b, rho_b, target_factors)
        if isinstance(proj_b, Err):
            return Err(proj_b.error, refusal=True)
        return Ok(phase * (proj_b.value.to_matrix() @ proj_a.value.to_matrix()))

    def _chain_operator(self, chain: Sequence[CausalEvent]) -> Result[np.ndarray, DomainError]:
        """Build transfer matrix K(chain) in C^{d_0 x d_0} on the identified initial subsystem."""
        valid_init = self.initial_state.validate_physical_state()
        if isinstance(valid_init, Err):
            return Err(valid_init.error, refusal=True)
        if not chain:
            return Err(
                DomainError("EMPTY_CHAIN", "Decoherence chain must be non-empty"),
                refusal=True,
            )
        for ev in chain:
            if self.quantum_presheaf.get_state(ev) is None:
                return Err(
                    DomainError(
                        "INCOMPLETE_STATE_ASSIGNMENT",
                        f"Causal event {ev.label} lacks an assigned physical state",
                    ),
                    refusal=True,
                )
        fac_res = self._resolve_target_factors(chain)
        if isinstance(fac_res, Err):
            return fac_res
        target_factors = fac_res.value
        d0 = self.initial_state.dim
        if len(chain) < 2:
            return Ok(np.eye(d0, dtype=complex))

        op = np.eye(d0, dtype=complex)
        for k in range(len(chain) - 1):
            step_res = self._link_step_matrix(chain[k], chain[k + 1], d0, target_factors)
            if isinstance(step_res, Err):
                return step_res
            op = step_res.value @ op
        return Ok(op)

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[complex, DomainError]:
        """Compute D(alpha, beta) = Tr(K(beta) rho_init K(alpha)^dag)."""
        op_a = self._chain_operator(chain_a)
        if isinstance(op_a, Err):
            return op_a
        op_b = self._chain_operator(chain_b)
        if isinstance(op_b, Err):
            return op_b
        rho0 = self.initial_state.to_matrix()
        val = np.trace(op_b.value @ rho0 @ op_a.value.conj().T)
        return Ok(complex(val))

    def born_weight(self, chain: Sequence[CausalEvent]) -> Result[float, DomainError]:
        """Return diagonal decoherence weight D(alpha, alpha) >= 0."""
        ev_res = self.evaluate(chain, chain)
        if isinstance(ev_res, Err):
            return ev_res
        return Ok(max(0.0, float(ev_res.value.real)))

    def sorkin_third_order(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
        chain_c: Sequence[CausalEvent],
    ) -> Result[float, DomainError]:
        """Verify Sorkin third-order sum rule I_3(A, B, C) = 0 for bilinear D."""
        op_a = self._chain_operator(chain_a)
        if isinstance(op_a, Err):
            return Err(op_a.error, refusal=True)
        op_b = self._chain_operator(chain_b)
        if isinstance(op_b, Err):
            return Err(op_b.error, refusal=True)
        op_c = self._chain_operator(chain_c)
        if isinstance(op_c, Err):
            return Err(op_c.error, refusal=True)
        rho0 = self.initial_state.to_matrix()

        def prob(mat: np.ndarray) -> float:
            return float(np.trace(mat @ rho0 @ mat.conj().T).real)

        ka, kb, kc = op_a.value, op_b.value, op_c.value
        i3 = (
            prob(ka + kb + kc)
            - prob(ka + kb)
            - prob(ka + kc)
            - prob(kb + kc)
            + prob(ka)
            + prob(kb)
            + prob(kc)
        )
        return Ok(float(i3))


@dataclass(frozen=True, slots=True)
class PresheafMeasureReceipt:
    """Evidence-bound receipt for quantum presheaf and Sorkin decoherence evaluation."""

    chain_raw_weights: tuple[tuple[tuple[int, ...], float], ...]
    total_raw_weight: float
    conditioning_defined: bool
    chain_probabilities: tuple[tuple[tuple[int, ...], float], ...] | None
    coboundary_l1_norm: float
    normalized_restriction_defect: float
    is_global_section: bool
    sorkin_triples_checked: int
    sorkin_status: GateStatus
    max_sorkin_i3: float | None
    sorkin_bilinear_identity_holds: bool | None
    born_rule_postulated: bool = True
    born_rule_derived: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PresheafMeasureReceipt):
            return False
        return (
            self.chain_raw_weights,
            self.total_raw_weight,
            self.conditioning_defined,
            self.chain_probabilities,
            self.coboundary_l1_norm,
            self.normalized_restriction_defect,
            self.is_global_section,
            self.sorkin_triples_checked,
            self.sorkin_status,
            self.max_sorkin_i3,
            self.sorkin_bilinear_identity_holds,
            self.born_rule_postulated,
            self.born_rule_derived,
            self.authority_effect,
        ) == (
            other.chain_raw_weights,
            other.total_raw_weight,
            other.conditioning_defined,
            other.chain_probabilities,
            other.coboundary_l1_norm,
            other.normalized_restriction_defect,
            other.is_global_section,
            other.sorkin_triples_checked,
            other.sorkin_status,
            other.max_sorkin_i3,
            other.sorkin_bilinear_identity_holds,
            other.born_rule_postulated,
            other.born_rule_derived,
            other.authority_effect,
        )


def enumerate_maximal_chains(cs: CausalSet) -> tuple[tuple[CausalEvent, ...], ...]:
    """Enumerate maximal Hasse chains from minimal to maximal events."""
    edges = cs.covering_edges()
    succs: dict[int, list[CausalEvent]] = {e.label: [] for e in cs.events}
    has_pred: set[int] = set()
    for a, b in edges:
        succs[a.label].append(b)
        has_pred.add(b.label)
    minimals = [e for e in cs.events if e.label not in has_pred]

    chains: list[tuple[CausalEvent, ...]] = []

    def dfs(curr: CausalEvent, path: list[CausalEvent]) -> None:
        nxt = succs[curr.label]
        if not nxt:
            chains.append(tuple(path))
            return
        for s in nxt:
            dfs(s, [*path, s])

    for m in minimals:
        dfs(m, [m])
    return tuple(chains)


def _populate_coherent_presheaf(
    cs: CausalSet, chains: Sequence[Sequence[CausalEvent]]
) -> Result[QuantumPresheaf, DomainError]:
    qp = QuantumPresheaf(causal_set=cs, event_indexed_qubits=True)
    n_chains = max(1, len(chains))
    for ev in cs.events:
        d = qp.local_dimension(ev)
        members = [idx for idx, ch in enumerate(chains) if any(e.label == ev.label for e in ch)]
        if not members:
            st_res = DensityMatrix.maximally_mixed(d)
        else:
            amps = [complex(0.0, 0.0)] * d
            half = max(1, d // 2)
            for ci in members:
                phase = cmath.exp(2j * math.pi * ci / (n_chains + 2))
                amps[ci % half] += phase
                amps[(half + ci) % d] += 0.5 * phase
            st_res = DensityMatrix.pure_state(amps)
        if isinstance(st_res, Err):
            return st_res
        qp_res = qp.assign_state(ev, st_res.value)
        if isinstance(qp_res, Err):
            return qp_res
        qp = qp_res.value
    return Ok(qp)


def _evaluate_all_sorkin_triples(
    df: DecoherenceFunctional, chains: tuple[tuple[CausalEvent, ...], ...]
) -> Result[tuple[int, GateStatus, float | None, bool | None], DomainError]:
    n_ch = len(chains)
    if n_ch < 3:
        return Ok((0, "NOT_RUN", None, None))
    max_i3 = 0.0
    checked = 0
    for i in range(n_ch):
        for j in range(i + 1, n_ch):
            for k in range(j + 1, n_ch):
                res = df.sorkin_third_order(chains[i], chains[j], chains[k])
                if isinstance(res, Err):
                    return res
                max_i3 = max(max_i3, abs(res.value))
                checked += 1
    holds = max_i3 <= 1e-12
    status: GateStatus = "PASS" if holds else "FAIL"
    return Ok((checked, status, max_i3, holds))


def run_presheaf_measure_audit(
    cs: CausalSet,
    initial_state: DensityMatrix | None = None,
    initial_factors: tuple[int, ...] | None = None,
    *,
    presheaf: QuantumPresheaf | None = None,
) -> Result[PresheafMeasureReceipt, DomainError]:
    """Evaluate chain decoherence weights, Cech 0-coboundary norm, and Sorkin I_3."""
    chains = enumerate_maximal_chains(cs)
    if not chains:
        return Err(DomainError("NO_CHAINS", "Causal set has no maximal chains"), refusal=True)

    init_res = (
        Ok(initial_state)
        if initial_state is not None
        else DensityMatrix.pure_state((1.0 / math.sqrt(2.0), 1.0 / math.sqrt(2.0)))
    )
    if isinstance(init_res, Err):
        return init_res
    qp_res = Ok(presheaf) if presheaf is not None else _populate_coherent_presheaf(cs, chains)
    if isinstance(qp_res, Err):
        return qp_res
    qp = qp_res.value
    missing_events = tuple(ev.label for ev in cs.events if qp.get_state(ev) is None)
    if missing_events:
        return Err(
            DomainError(
                "INCOMPLETE_STATE_ASSIGNMENT",
                f"Cannot evaluate global section or chain weights with unassigned event(s): "
                f"{missing_events}",
            ),
            refusal=True,
        )

    df = DecoherenceFunctional(
        quantum_presheaf=qp,
        initial_state=init_res.value,
        initial_factors=initial_factors,
    )
    raw_weights: list[tuple[tuple[int, ...], float]] = []
    for ch in chains:
        w_res = df.born_weight(ch)
        if isinstance(w_res, Err):
            return w_res
        raw_weights.append((tuple(e.label for e in ch), w_res.value))

    raw_tuple = tuple(raw_weights)
    total_w = sum(w for _, w in raw_tuple)
    cond_ok = total_w > 1e-15
    norm_probs = (
        tuple((k, w / total_w) for k, w in raw_tuple) if cond_ok else None
    )

    cech = CechCohomology(quantum_presheaf=qp)
    c_norm = cech.coboundary_l1_norm()
    if isinstance(c_norm, Err):
        return c_norm
    n_def = cech.normalized_restriction_defect()
    if isinstance(n_def, Err):
        return n_def

    sorkin_res = _evaluate_all_sorkin_triples(df, chains)
    if isinstance(sorkin_res, Err):
        return sorkin_res
    checked, s_status, max_i3, holds = sorkin_res.value

    return Ok(
        PresheafMeasureReceipt(
            chain_raw_weights=raw_tuple,
            total_raw_weight=total_w,
            conditioning_defined=cond_ok,
            chain_probabilities=norm_probs,
            coboundary_l1_norm=c_norm.value,
            normalized_restriction_defect=n_def.value,
            is_global_section=c_norm.value <= 1e-9,
            sorkin_triples_checked=checked,
            sorkin_status=s_status,
            max_sorkin_i3=max_i3,
            sorkin_bilinear_identity_holds=holds,
        )
    )


def default_three_path_causal_set() -> Result[CausalSet, DomainError]:
    """Build the 5-event 3-path diamond (0 -> {1, 2, 3} -> 4) so Sorkin I_3 executes."""
    events = (
        CausalEvent(0, (0.0,)),
        CausalEvent(1, (0.7,)),
        CausalEvent(2, (1.0,)),
        CausalEvent(3, (1.3,)),
        CausalEvent(4, (2.0,)),
    )
    links = ((0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4))
    return CausalSet.build(events, links)


def landau_presheaf_receipt(
    receipt: PresheafMeasureReceipt | None = None,
    *,
    tol: float = 1e-12,
) -> LandauReceipt:
    """Audit a PresheafMeasureReceipt (or default 3-path fixture); never pass NOT_RUN."""
    target = receipt
    if target is None:
        cs_res = default_three_path_causal_set()
        if isinstance(cs_res, Ok):
            aud = run_presheaf_measure_audit(cs_res.value)
            if isinstance(aud, Ok):
                target = aud.value

    if target is None:
        return LandauReceipt(
            claim_id="PRESHEAF-DECOHERENCE-001",
            invariant="D(a, b) = Tr(K_b rho_0 K_a^dag) satisfies I_3 = 0 on >= 3 chains",
            boundary="Event-indexed finite acyclic causal poset with physical density matrices",
            witness="Presheaf measure audit returned Err",
            falsifier="Nonfinite/non-Hermitian/non-PSD states, cycles, or I_3 != 0",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=tol,
            evidence_kind="numerical_evaluation",
            input_summary="run_presheaf_measure_audit failed",
            assumptions=("Born diagonal weight postulated, not derived",),
        )

    if target.sorkin_status == "NOT_RUN" or target.sorkin_triples_checked == 0:
        return LandauReceipt(
            claim_id="PRESHEAF-DECOHERENCE-001",
            invariant="D(a, b) = Tr(K_b rho_0 K_a^dag) satisfies I_3 = 0 on >= 3 chains",
            boundary="Requires at least 3 maximal chains to execute Sorkin I_3",
            witness=f"Only {len(target.chain_raw_weights)} maximal chains; 0 I_3 triples run",
            falsifier="2-chain diamond leaves Sorkin I_3 unexecuted (NOT_RUN)",
            status="NOT_RUN",
            passed=False,
            observations_checked=0,
            observed_value=None,
            tolerance=tol,
            evidence_kind="numerical_evaluation",
            input_summary=f"chains={len(target.chain_raw_weights)}, triples=0",
            assumptions=("Born diagonal weight postulated, not derived",),
        )

    ok = (
        target.sorkin_status == "PASS"
        and target.sorkin_bilinear_identity_holds is True
        and target.max_sorkin_i3 is not None
        and target.max_sorkin_i3 <= tol
        and target.conditioning_defined
        and not target.born_rule_derived
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="PRESHEAF-DECOHERENCE-001",
        invariant=(
            "Named-factor D(a, b) = Tr(K_b rho_0 K_a^dag) is relabeling-invariant "
            "and satisfies I_3 = 0 (pair consistency still needed for probability additivity)"
        ),
        boundary=(
            "Finite acyclic causal poset with event-indexed qubit factors and validated "
            "finite Hermitian PSD trace-1 density matrices"
        ),
        witness=(
            f"triples_checked={target.sorkin_triples_checked}, "
            f"max_|I_3|={target.max_sorkin_i3:.3e} <= {tol:.1e}, "
            f"total_raw_weight={target.total_raw_weight:.4f}"
        ),
        falsifier=(
            "Nonfinite/non-Hermitian/non-PSD matrices, duplicate/permuted factor mismatches, "
            "or < 3 maximal chains (NOT_RUN)"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=target.sorkin_triples_checked,
        observed_value=target.max_sorkin_i3,
        tolerance=tol,
        evidence_kind="numerical_evaluation",
        input_summary=(
            f"chains={len(target.chain_raw_weights)}, "
            f"triples={target.sorkin_triples_checked}, cond={target.conditioning_defined}"
        ),
        assumptions=(
            "Diagonal decoherence weight D(a,a) is postulated (born_rule_postulated=True)",
            "I_3 = 0 holds by bilinearity; classical probability additivity needs Re D(a,b) = 0",
        ),
    )


__all__ = [
    "CausalEvent",
    "CausalSet",
    "CechCohomology",
    "CechCoverageStatus",
    "CechDefectReport",
    "DecoherenceFunctional",
    "DensityMatrix",
    "OverlapCompatibilityReceipt",
    "PresheafMeasureReceipt",
    "QuantumPresheaf",
    "default_three_path_causal_set",
    "enumerate_maximal_chains",
    "evaluate_overlap_compatibility",
    "landau_presheaf_receipt",
    "partial_trace_leading",
    "partial_trace_qubits",
    "run_presheaf_measure_audit",
    "schatten1_trace_distance",
]
