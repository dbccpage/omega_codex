"""Exact float-free QuantumPresheaf and Cech cohomology over a finite causal set.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    coerce_exact_fraction,
    trace_gaussian,
)
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density import (
    DensityMatrix,
    DensityMatrixCandidate,
    try_entrywise_l1_distance,
    try_hilbert_schmidt_distance_sq,
    try_partial_trace,
    try_partial_trace_qubits,
    try_schatten1_distance,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import ExactL1Result, solve_exact_l1_quotient_checked

StateCarrier = DensityMatrix | DensityMatrixCandidate
_VALID_METRICS = ("schatten1", "hilbert_schmidt_sq", "entrywise_l1")


def _coerce_nonneg_tolerance(
    tolerance: int | Fraction,
) -> Result[Fraction, DomainError]:
    tol_res = coerce_exact_fraction(tolerance)
    if isinstance(tol_res, Err):
        return tol_res
    if tol_res.value < 0:
        return Err(
            DomainError("INVALID_TOLERANCE", f"tolerance must be >= 0, got {tol_res.value}"),
            refusal=True,
        )
    return tol_res


def _ensure_validated_state(
    state: StateCarrier, label: str
) -> Result[DensityMatrix, DomainError]:
    if isinstance(state, DensityMatrix):
        return Ok(state)
    if isinstance(state, DensityMatrixCandidate):
        return state.validate()
    return Err(
        DomainError("INVALID_DENSITY_MATRIX", f"Unsupported state carrier at {label}"),
        refusal=True,
    )


@dataclass(frozen=True, slots=True)
class OverlapCompatibilityReceipt:
    """Pairwise causal-past overlap marginal compatibility receipt."""

    is_compatible: bool
    checked_pairs: int
    disagreements: tuple[str, ...]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "disagreements", tuple(self.disagreements))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(
            other, OverlapCompatibilityReceipt
        ):
            return False
        return (
            self.is_compatible,
            self.checked_pairs,
            self.disagreements,
            self.authority_effect,
        ) == (
            other.is_compatible,
            other.checked_pairs,
            other.disagreements,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                OverlapCompatibilityReceipt,
                self.is_compatible,
                self.checked_pairs,
                self.disagreements,
                self.authority_effect,
            )
        )


@dataclass(frozen=True, slots=True)
class ObserverEffectPairing:
    """Pure algebraic pairing <E, rho>_O = Tr(E_O rho_O) without container coordinates."""

    expectation: GaussianRational
    dim: int
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ObserverEffectPairing):
            return False
        return (self.expectation, self.dim, self.authority_effect) == (
            other.expectation,
            other.dim,
            other.authority_effect,
        )


def try_observer_pairing(
    effect: BasicMatrix[GaussianRational],
    state: StateCarrier,
) -> Result[ObserverEffectPairing, DomainError]:
    """Compute <E, rho>_O = Tr(E_O rho_O) in exact Q(i) without reading event coordinates."""
    state_res = _ensure_validated_state(state, "observer_state")
    if isinstance(state_res, Err):
        return state_res
    rho = state_res.value
    if not isinstance(effect, BasicMatrix) or not all(
        isinstance(entry, GaussianRational) for entry in effect.as_slice()
    ):
        return Err(
            DomainError(
                "INVALID_EFFECT",
                "Observer effect must be a BasicMatrix of GaussianRational entries",
            ),
            refusal=True,
        )
    if effect.shape() != (rho.dim, rho.dim):
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"Observer effect must be BasicMatrix of shape ({rho.dim}, {rho.dim})",
            ),
            refusal=True,
        )
    prod_res = effect.mul(rho.matrix, GaussianRational.zero())
    if isinstance(prod_res, Err):
        return Err(prod_res.error.to_domain_error(), refusal=True)
    tr_res = trace_gaussian(prod_res.value)
    if isinstance(tr_res, Err):
        return Err(tr_res.error.to_domain_error(), refusal=True)
    return Ok(ObserverEffectPairing(expectation=tr_res.value, dim=rho.dim))


def _freeze_dimensions(
    raw_dims: object,
) -> tuple[tuple[int, int], ...]:
    if not isinstance(raw_dims, (tuple, list)):
        raise TypeError("QuantumPresheaf dimensions must be a tuple or list of (int, int)")
    out: list[tuple[int, int]] = []
    for item in raw_dims:
        if not isinstance(item, (tuple, list)) or len(item) != 2:
            raise TypeError("Each dimension entry must be a (label, dim) pair")
        lbl, dim = item[0], item[1]
        if (
            isinstance(lbl, bool)
            or isinstance(dim, bool)
            or not isinstance(lbl, int)
            or not isinstance(dim, int)
        ):
            raise TypeError("Dimension labels and sizes must be exact int")
        out.append((lbl, dim))
    return tuple(out)


def _freeze_states(
    raw_states: object,
) -> tuple[tuple[int, StateCarrier], ...]:
    if not isinstance(raw_states, (tuple, list)):
        raise TypeError("QuantumPresheaf states must be a tuple or list of (int, state)")
    out: list[tuple[int, StateCarrier]] = []
    for item in raw_states:
        if not isinstance(item, (tuple, list)) or len(item) != 2:
            raise TypeError("Each state entry must be a (label, state) pair")
        lbl, state = item[0], item[1]
        if isinstance(lbl, bool) or not isinstance(lbl, int):
            raise TypeError("State event label must be exact int")
        if not isinstance(state, (DensityMatrix, DensityMatrixCandidate)):
            raise TypeError("State value must be DensityMatrix or DensityMatrixCandidate")
        out.append((lbl, state))
    return tuple(out)


@dataclass(frozen=True, slots=True)
class QuantumPresheaf:
    """Immutable tuple-backed presheaf Q: Caus(C)^op -> Hilb over exact Q(i) states."""

    causal_set: CausalSet
    dimensions: tuple[tuple[int, int], ...] = ()
    states: tuple[tuple[int, StateCarrier], ...] = ()
    event_indexed_qubits: bool = False

    def __post_init__(self) -> None:
        object.__setattr__(self, "dimensions", _freeze_dimensions(self.dimensions))
        object.__setattr__(self, "states", _freeze_states(self.states))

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

    def __hash__(self) -> int:
        return hash(
            (
                QuantumPresheaf,
                self.causal_set,
                self.dimensions,
                self.states,
                self.event_indexed_qubits,
            )
        )

    def _past_size(self, event: CausalEvent) -> int:
        return len(self.causal_set.causal_past_labels(event))

    def local_dimension(self, event: CausalEvent) -> int:
        """Return declared local Hilbert-space dimension or unbounded 2^|J^-(event)|."""
        dim_map = dict(self.dimensions)
        if event.label in dim_map:
            return dim_map[event.label]
        past = self._past_size(event)
        return 1 << max(1, past)

    def assign_state(
        self, event: CausalEvent, state: StateCarrier
    ) -> QuantumPresheaf:
        """Return a new QuantumPresheaf with state assigned at event."""
        if not isinstance(state, (DensityMatrix, DensityMatrixCandidate)):
            raise TypeError("state must be DensityMatrix or DensityMatrixCandidate")
        dims = dict(self.dimensions)
        states = dict(self.states)
        dims[event.label] = state.dim
        states[event.label] = state
        return QuantumPresheaf(
            causal_set=self.causal_set,
            dimensions=tuple(sorted(dims.items())),
            states=tuple(sorted(states.items())),
            event_indexed_qubits=self.event_indexed_qubits,
        )

    def try_assign_state(
        self, event: CausalEvent, state: StateCarrier
    ) -> Result[QuantumPresheaf, DomainError]:
        """Validate state as an exact physical DensityMatrix before assigning at event."""
        val_res = _ensure_validated_state(state, f"event {event.label}")
        if isinstance(val_res, Err):
            return val_res
        if self.event_indexed_qubits:
            past_len = len(self.causal_set.causal_past_labels(event))
            expected_dim = 1 << past_len
            if val_res.value.dim != expected_dim:
                return Err(
                    DomainError(
                        "PAST_QUBIT_DIM_MISMATCH",
                        f"Event {event.label} has |J^-|={past_len} (expected dim {expected_dim}), "
                        f"got {val_res.value.dim}",
                    ),
                    refusal=True,
                )
        return Ok(self.assign_state(event, val_res.value))

    def get_state(self, event: CausalEvent) -> StateCarrier | None:
        """Return local state carrier at event, or None if unassigned."""
        return dict(self.states).get(event.label)

    def assigned_events(self) -> tuple[CausalEvent, ...]:
        """Return causal events that currently carry an assigned local state."""
        assigned_labels = {lbl for lbl, _ in self.states}
        return tuple(ev for ev in self.causal_set.events if ev.label in assigned_labels)

    def restriction(
        self, x: CausalEvent, y: CausalEvent
    ) -> Result[DensityMatrix, DomainError]:
        """Restrict state from x to y (with y <= x) via exact partial trace."""
        if not self.causal_set.precedes(y, x):
            return Err(
                DomainError(
                    "ORDER_VIOLATION",
                    f"Event {y.label} does not precede {x.label}",
                ),
                refusal=True,
            )
        raw_x = self.get_state(x)
        if raw_x is None:
            return Err(
                DomainError("MISSING_STATE", f"No state assigned at event {x.label}"),
                refusal=True,
            )
        rho_x_res = _ensure_validated_state(raw_x, f"event {x.label}")
        if isinstance(rho_x_res, Err):
            return rho_x_res
        rho_x = rho_x_res.value
        if self.event_indexed_qubits:
            past_x = self.causal_set.causal_past_labels(x)
            past_y = self.causal_set.causal_past_labels(y)
            return try_partial_trace_qubits(rho_x, past_x, past_y)
        d_y = self.local_dimension(y)
        if d_y == rho_x.dim:
            return Ok(rho_x)
        if d_y > rho_x.dim or rho_x.dim % d_y != 0:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"d_y={d_y} does not divide d_x={rho_x.dim}",
                ),
                refusal=True,
            )
        return try_partial_trace(rho_x, keep_dim=d_y)

    def _collect_assigned_past_states(
        self,
    ) -> Result[list[tuple[CausalEvent, tuple[int, ...], DensityMatrix]], DomainError]:
        assigned: list[tuple[CausalEvent, tuple[int, ...], DensityMatrix]] = []
        for ev in self.causal_set.events:
            raw = self.get_state(ev)
            if raw is None:
                continue
            val = _ensure_validated_state(raw, f"event {ev.label}")
            if isinstance(val, Err):
                return val
            past = self.causal_set.causal_past_labels(ev)
            if val.value.dim != (1 << len(past)):
                return Err(
                    DomainError(
                        "PAST_QUBIT_DIM_MISMATCH",
                        f"Event {ev.label} dim {val.value.dim} != 2^{len(past)}",
                    ),
                    refusal=True,
                )
            assigned.append((ev, past, val.value))
        return Ok(assigned)

    def try_overlap_compatibility(
        self, tolerance: int | Fraction = Fraction(0, 1)
    ) -> Result[OverlapCompatibilityReceipt, DomainError]:
        """Verify pairwise J^-(x) intersect J^-(y) marginal compatibility."""
        tol_res = _coerce_nonneg_tolerance(tolerance)
        if isinstance(tol_res, Err):
            return tol_res
        tol = tol_res.value
        ass_res = self._collect_assigned_past_states()
        if isinstance(ass_res, Err):
            return ass_res
        assigned = ass_res.value

        checked = 0
        disagreements: list[str] = []
        for i, (ex, px, rx) in enumerate(assigned):
            px_set = set(px)
            for ey, py, ry in assigned[i + 1 :]:
                shared = tuple(lbl for lbl in py if lbl in px_set)
                if not shared:
                    continue
                checked += 1
                mx = try_partial_trace_qubits(rx, px, shared)
                if isinstance(mx, Err):
                    return mx
                my = try_partial_trace_qubits(ry, py, shared)
                if isinstance(my, Err):
                    return my
                dist_res = try_hilbert_schmidt_distance_sq(mx.value, my.value)
                if isinstance(dist_res, Err):
                    return dist_res
                if dist_res.value > tol:
                    disagreements.append(
                        f"Overlap mismatch ({ex.label},{ey.label}) on {shared}: "
                        f"hs_sq={dist_res.value}"
                    )
        return Ok(
            OverlapCompatibilityReceipt(
                is_compatible=len(disagreements) == 0,
                checked_pairs=checked,
                disagreements=tuple(disagreements),
            )
        )

    def _pair_tear(
        self, x: CausalEvent, y: CausalEvent, tol: Fraction
    ) -> str | None:
        raw_y = self.get_state(y)
        if raw_y is None:
            return None
        val_y = _ensure_validated_state(raw_y, f"event {y.label}")
        if isinstance(val_y, Err):
            return f"Refusal at ({x.label},{y.label}): {val_y.error.code}"
        res = self.restriction(x, y)
        if isinstance(res, Err):
            return f"Refusal at ({x.label},{y.label}): {res.error.code}"
        dist_res = try_schatten1_distance(res.value, val_y.value)
        if isinstance(dist_res, Err):
            return f"Refusal at ({x.label},{y.label}): {dist_res.error.code}"
        if dist_res.value > tol:
            return (
                f"Sheaf tear at ({x.label},{y.label}): "
                f"schatten1 trace distance = {dist_res.value}"
            )
        return None

    def is_consistent(
        self, tolerance: int | Fraction = Fraction(0, 1)
    ) -> tuple[bool, list[str]]:
        """Check exact rational restriction compatibility across ordered pairs y <= x."""
        tol_res = _coerce_nonneg_tolerance(tolerance)
        if isinstance(tol_res, Err):
            if tol_res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{tol_res.error.code}: {tol_res.error.message}")
            raise ValueError(f"{tol_res.error.code}: {tol_res.error.message}")
        tol = tol_res.value
        tears: list[str] = []
        for x in self.causal_set.events:
            if self.get_state(x) is None:
                continue
            for y in self.causal_set.events:
                if y.label == x.label or not self.causal_set.precedes(y, x):
                    continue
                tear = self._pair_tear(x, y, tol)
                if tear is not None:
                    tears.append(tear)
        return len(tears) == 0, tears


def _rank_q(rows: list[list[Fraction]], ncols: int) -> int:
    if not rows or ncols == 0:
        return 0
    work = [list(r) for r in rows]
    rank = 0
    for col in range(ncols):
        pivot = next((i for i in range(rank, len(work)) if work[i][col] != 0), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        p_val = work[rank][col]
        work[rank] = [val / p_val for val in work[rank]]
        for i in range(len(work)):
            if i != rank and work[i][col] != 0:
                factor = work[i][col]
                work[i] = [
                    work[i][c] - factor * work[rank][c] for c in range(ncols)
                ]
        rank += 1
        if rank == len(work):
            break
    return rank


def _is_in_column_space_q(
    cols_rows: list[list[Fraction]], target: list[Fraction]
) -> bool:
    """Check whether target lies in im(M) where rows of M are cols_rows."""
    nrows = len(target)
    ncols = len(cols_rows[0]) if cols_rows else 0
    if nrows == 0:
        return True
    aug = [list(cols_rows[i]) + [target[i]] for i in range(nrows)]
    rank_m = _rank_q([list(cols_rows[i]) for i in range(nrows)], ncols)
    rank_aug = _rank_q(aug, ncols + 1)
    return rank_m == rank_aug


@dataclass(frozen=True, slots=True)
class CechDefectReport:
    """Explicit 0-coboundary vs Cech H^1 separation report."""

    completeness_status: str
    assigned_edges: int
    total_edges: int
    zero_coboundary_norm: Fraction
    edge_defects: tuple[tuple[int, int, Fraction], ...]
    h1_betti_number: int
    metric: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        frozen_defects = tuple((int(a), int(b), d) for a, b, d in self.edge_defects)
        object.__setattr__(self, "edge_defects", frozen_defects)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechDefectReport):
            return False
        return (
            self.completeness_status,
            self.assigned_edges,
            self.total_edges,
            self.zero_coboundary_norm,
            self.edge_defects,
            self.h1_betti_number,
            self.metric,
            self.authority_effect,
        ) == (
            other.completeness_status,
            other.assigned_edges,
            other.total_edges,
            other.zero_coboundary_norm,
            other.edge_defects,
            other.h1_betti_number,
            other.metric,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class CechCohomology:
    """Exact rational 0-coboundary and Cech H^1 diagnostics over a causal poset."""

    quantum_presheaf: QuantumPresheaf
    metric: str = "schatten1"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CechCohomology):
            return False
        return (self.quantum_presheaf, self.metric) == (
            other.quantum_presheaf,
            other.metric,
        )

    def __hash__(self) -> int:
        return hash((CechCohomology, self.quantum_presheaf, self.metric))

    def _edges(self) -> list[tuple[CausalEvent, CausalEvent]]:
        return list(self.quantum_presheaf.causal_set.covering_edges())

    def _order_complex_skeleton(
        self,
    ) -> tuple[list[int], list[tuple[int, int]], list[tuple[int, int, int]]]:
        cs = self.quantum_presheaf.causal_set
        verts = [ev.label for ev in cs.events]
        edges = list(cs.relations)
        edge_set = set(edges)
        tris: list[tuple[int, int, int]] = []
        for a, b in edges:
            for c in verts:
                if (b, c) in edge_set and (a, c) in edge_set:
                    tris.append((a, b, c))
        return verts, edges, tris

    def _distance(self, a: DensityMatrix, b: DensityMatrix) -> Result[Fraction, DomainError]:
        if self.metric not in _VALID_METRICS:
            return Err(
                DomainError("INVALID_METRIC", f"Unsupported metric {self.metric!r}"),
                refusal=True,
            )
        if self.metric == "hilbert_schmidt_sq":
            return try_hilbert_schmidt_distance_sq(a, b)
        if self.metric == "entrywise_l1":
            return try_entrywise_l1_distance(a, b)
        return try_schatten1_distance(a, b)

    def _edge_defect(
        self, a: CausalEvent, b: CausalEvent
    ) -> Result[Fraction | None, DomainError]:
        raw_a = self.quantum_presheaf.get_state(a)
        raw_b = self.quantum_presheaf.get_state(b)
        if raw_a is None or raw_b is None:
            return Ok(None)
        val_a = _ensure_validated_state(raw_a, f"event {a.label}")
        if isinstance(val_a, Err):
            return val_a
        res = self.quantum_presheaf.restriction(b, a)
        if isinstance(res, Err):
            return res
        if res.value.dim != val_a.value.dim:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"Restricted dimension {res.value.dim} != assigned {val_a.value.dim}",
                ),
                refusal=True,
            )
        dist_res = self._distance(res.value, val_a.value)
        if isinstance(dist_res, Err):
            return dist_res
        return Ok(dist_res.value)

    def try_zero_coboundary_norm(self) -> Result[Fraction, DomainError]:
        """Return exact rational sum of local restriction defects ||delta^0|| across edges."""
        total = Fraction(0, 1)
        for a, b in self._edges():
            def_res = self._edge_defect(a, b)
            if isinstance(def_res, Err):
                return def_res
            if def_res.value is not None:
                total += def_res.value
        return Ok(total)

    def try_coboundary_norm(self) -> Result[Fraction, DomainError]:
        """Alias for try_zero_coboundary_norm (restriction defect norm)."""
        return self.try_zero_coboundary_norm()

    def try_cech_h1_dimension(self) -> Result[int, DomainError]:
        """Compute exact rational rank(ker d1 / im d0) of the poset order complex."""
        verts, edges, tris = self._order_complex_skeleton()
        if not edges:
            return Ok(0)
        v_idx = {v: i for i, v in enumerate(verts)}
        e_idx = {e: i for i, e in enumerate(edges)}
        d0 = [[Fraction(0) for _ in verts] for _ in edges]
        for row_i, (a, b) in enumerate(edges):
            d0[row_i][v_idx[a]] = Fraction(-1)
            d0[row_i][v_idx[b]] = Fraction(1)
        rank_d0 = _rank_q(d0, len(verts))
        if not tris:
            return Ok(len(edges) - rank_d0)
        d1 = [[Fraction(0) for _ in edges] for _ in tris]
        for row_i, (a, b, c) in enumerate(tris):
            d1[row_i][e_idx[(b, c)]] = Fraction(1)
            d1[row_i][e_idx[(a, c)]] = Fraction(-1)
            d1[row_i][e_idx[(a, b)]] = Fraction(1)
        rank_d1 = _rank_q(d1, len(edges))
        return Ok((len(edges) - rank_d1) - rank_d0)

    def _parse_edge_cochain(
        self, edge_values: Mapping[tuple[int, int], int | Fraction]
    ) -> Result[
        tuple[list[int], list[tuple[int, int]], list[tuple[int, int, int]], list[Fraction]],
        DomainError,
    ]:
        verts, edges, tris = self._order_complex_skeleton()
        g_vec: list[Fraction] = []
        for e in edges:
            if e not in edge_values:
                return Err(
                    DomainError("MISSING_EDGE_VALUE", f"Missing 1-cochain value for edge {e}"),
                    refusal=True,
                )
            q_res = coerce_exact_fraction(edge_values[e])
            if isinstance(q_res, Err):
                return q_res
            g_vec.append(q_res.value)
        return Ok((verts, edges, tris, g_vec))

    def try_is_1_cocycle(
        self, edge_values: Mapping[tuple[int, int], int | Fraction]
    ) -> Result[bool, DomainError]:
        """Return True iff d1(g) == 0 on all ordered 2-simplices (a < b < c)."""
        parsed = self._parse_edge_cochain(edge_values)
        if isinstance(parsed, Err):
            return parsed
        _, edges, tris, g_vec = parsed.value
        e_idx = {e: i for i, e in enumerate(edges)}
        for a, b, c in tris:
            curl = g_vec[e_idx[(b, c)]] - g_vec[e_idx[(a, c)]] + g_vec[e_idx[(a, b)]]
            if curl != 0:
                return Ok(False)
        return Ok(True)

    def try_is_1_coboundary(
        self, edge_values: Mapping[tuple[int, int], int | Fraction]
    ) -> Result[bool, DomainError]:
        """Return True iff g == d0(f) for some 0-cochain f over Q."""
        parsed = self._parse_edge_cochain(edge_values)
        if isinstance(parsed, Err):
            return parsed
        verts, edges, _, g_vec = parsed.value
        if not edges:
            return Ok(True)
        v_idx = {v: i for i, v in enumerate(verts)}
        d0 = [[Fraction(0) for _ in verts] for _ in edges]
        for row_i, (a, b) in enumerate(edges):
            d0[row_i][v_idx[a]] = Fraction(-1)
            d0[row_i][v_idx[b]] = Fraction(1)
        return Ok(_is_in_column_space_q(d0, g_vec))

    def try_cochain_l1_obstruction(
        self, edge_values: Mapping[tuple[int, int], int | Fraction]
    ) -> Result[ExactL1Result, DomainError]:
        """Compute exact rational L1 quotient norm of a 1-cochain on the poset skeleton."""
        if not isinstance(edge_values, Mapping):
            return Err(
                DomainError("INVALID_COCHAIN", "edge_values must be a Mapping"),
                refusal=True,
            )
        parsed = self._parse_edge_cochain(edge_values)
        if isinstance(parsed, Err):
            return parsed
        verts, edges, _, g_vec = parsed.value
        if not edges:
            return solve_exact_l1_quotient_checked([], [])
        v_idx = {v: i for i, v in enumerate(verts)}
        d0 = [[Fraction(0) for _ in verts] for _ in edges]
        for row_i, (a, b) in enumerate(edges):
            d0[row_i][v_idx[a]] = Fraction(-1)
            d0[row_i][v_idx[b]] = Fraction(1)
        return solve_exact_l1_quotient_checked(g_vec, d0)

    def try_defect_report(self) -> Result[CechDefectReport, DomainError]:
        """Report completeness, delta^0 restriction defects, and Cech H^1 Betti rank."""
        edges = self._edges()
        h1_dim_res = self.try_cech_h1_dimension()
        if isinstance(h1_dim_res, Err):
            return h1_dim_res
        if not edges:
            return Ok(
                CechDefectReport(
                    completeness_status="TRIVIAL_NO_EDGES",
                    assigned_edges=0,
                    total_edges=0,
                    zero_coboundary_norm=Fraction(0, 1),
                    edge_defects=(),
                    h1_betti_number=h1_dim_res.value,
                    metric=self.metric,
                )
            )
        defects: list[tuple[int, int, Fraction]] = []
        total = Fraction(0, 1)
        for a, b in edges:
            def_res = self._edge_defect(a, b)
            if isinstance(def_res, Err):
                return def_res
            if def_res.value is not None:
                defects.append((a.label, b.label, def_res.value))
                total += def_res.value
        status = (
            "COMPLETE"
            if len(defects) == len(edges)
            else "INCOMPLETE_ASSIGNMENT"
        )
        return Ok(
            CechDefectReport(
                completeness_status=status,
                assigned_edges=len(defects),
                total_edges=len(edges),
                zero_coboundary_norm=total,
                edge_defects=tuple(defects),
                h1_betti_number=h1_dim_res.value,
                metric=self.metric,
            )
        )

    def try_h1_obstruction(self) -> Result[Fraction, DomainError]:
        """Return normalized 0-coboundary restriction defect in [0, 1] intersect Q."""
        norm_res = self.try_zero_coboundary_norm()
        if isinstance(norm_res, Err):
            return norm_res
        edges = self._edges()
        if not edges:
            return Ok(Fraction(0, 1))
        return Ok(min(Fraction(1, 1), norm_res.value / Fraction(len(edges), 1)))

    def try_is_classical(
        self, threshold: int | Fraction = Fraction(1, 20)
    ) -> Result[bool, DomainError]:
        """Check whether exact normalized obstruction is strictly below threshold."""
        thr_res = coerce_exact_fraction(threshold)
        if isinstance(thr_res, Err):
            return thr_res
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(h1_res.value < thr_res.value)

    def try_decoherence_parameter(self) -> Result[Fraction, DomainError]:
        """Return exact 1 - h1_obstruction in [0, 1] intersect Q."""
        h1_res = self.try_h1_obstruction()
        if isinstance(h1_res, Err):
            return h1_res
        return Ok(Fraction(1, 1) - h1_res.value)

    def coboundary_norm(self) -> Fraction:
        res = self.try_coboundary_norm()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def h1_obstruction(self) -> Fraction:
        res = self.try_h1_obstruction()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def is_classical(self, threshold: int | Fraction = Fraction(1, 20)) -> bool:
        res = self.try_is_classical(threshold=threshold)
        if isinstance(res, Err):
            if res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{res.error.code}: {res.error.message}")
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def decoherence_parameter(self) -> Fraction:
        res = self.try_decoherence_parameter()
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value


__all__ = [
    "CechCohomology",
    "CechDefectReport",
    "ObserverEffectPairing",
    "OverlapCompatibilityReceipt",
    "QuantumPresheaf",
    "try_observer_pairing",
]
