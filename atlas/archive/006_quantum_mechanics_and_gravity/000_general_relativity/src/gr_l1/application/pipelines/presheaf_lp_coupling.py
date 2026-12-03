"""Exact mismatch reports and checked simplicial projections for finite presheaves.

Optional DFM uses the supplied complex's edge order and spanning-tree gauge.
Its scalar LP is a separate auxiliary fit on those terms. AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Literal

from gr_l1.domain.cochain.dual_certificate import verify_exact_primal_dual_certificate
from gr_l1.domain.cochain.nonabelian_dfm import (
    B2Matrix,
    Mat2Q,
    spanning_tree_gauge_fix,
)
from gr_l1.domain.geometry.complex import (
    SimplicialComplex,
    build_4simplex_boundary_3sphere,
    build_5simplex_boundary_4sphere,
)
from gr_l1.domain.presheaf import (
    CausalEvent,
    CausalSet,
    CechCohomology,
    CechDefectReport,
    DensityMatrix,
    OverlapCompatibilityReceipt,
    QuantumPresheaf,
    coerce_exact_fraction,
    try_entrywise_l1_distance,
    try_hilbert_schmidt_distance_sq,
    try_partial_trace_qubits,
    try_schatten1_distance,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import (
    ExactL1Result,
    solve_exact_l1_quotient_checked,
)

CompatibilityRegime = Literal["Compatible", "HasseGreenOverlapRed", "HasseRed"]
_ALLOWED_METRICS = frozenset({"entrywise_l1", "hilbert_schmidt_sq", "schatten1"})


@dataclass(frozen=True, slots=True)
class PresheafOverlapMap:
    """Pair each simplex with its patch event and each selected vertex with a root."""

    simplices: tuple[tuple[int, ...], tuple[int, ...]]
    vertex_events: tuple[tuple[int, int], tuple[int, int]]
    patch_events: tuple[int, int]


@dataclass(frozen=True, slots=True)
class PresheafComplexLink:
    """Simplex overlap metadata and its checked causal projection, when supplied."""

    simplex_dim: int
    num_vertices: int
    num_edges: int
    num_top_simplices: int
    shared_overlap_vertices: tuple[int, ...]
    simplex_a: tuple[int, ...]
    simplex_b: tuple[int, ...]
    authority_effect: str = "None"
    comparison_map: PresheafOverlapMap | None = None


@dataclass(frozen=True, slots=True)
class PresheafMismatchReport:
    """Independent Hasse and incomparable-patch distances on one metric and tolerance."""

    cech_report: CechDefectReport
    overlap_receipt: OverlapCompatibilityReceipt
    tolerance: Fraction
    overlap_mismatch_sum: Fraction
    overlap_mismatch_max: Fraction
    compatibility_regime: CompatibilityRegime
    diagonal_marginal_gap_l1: Fraction


@dataclass(frozen=True, slots=True)
class PresheafLpCouplingReport:
    """Checked fixture projection with separate presheaf and optional DFM diagnostics."""

    complex_link: PresheafComplexLink
    mismatch: PresheafMismatchReport
    dfm_classification: str | None
    dfm_lp_result: ExactL1Result | None
    authority_effect: str = "None"


def _validate_complex_inputs(
    complex_obj: SimplicialComplex, min_dim: int
) -> Result[
    tuple[list[tuple[int, ...]], list[tuple[int, ...]], list[tuple[int, ...]]],
    DomainError,
]:
    if not isinstance(complex_obj, SimplicialComplex):
        return Err(
            DomainError("INVALID_COMPLEX", "complex_obj must be a SimplicialComplex"),
            refusal=True,
        )
    if isinstance(min_dim, bool) or not isinstance(min_dim, int) or min_dim not in (3, 4):
        return Err(
            DomainError("INVALID_DIMENSION", f"min_dim must be 3 or 4, got {min_dim!r}"),
            refusal=True,
        )
    if complex_obj.max_dim != min_dim:
        return Err(
            DomainError(
                "INVALID_DIMENSION",
                f"Expected top dimension {min_dim}, got {complex_obj.max_dim}",
            ),
            refusal=True,
        )
    verts = complex_obj.cells.get(0, [])
    edges = complex_obj.cells.get(1, [])
    tops = complex_obj.cells.get(min_dim, [])
    if not verts or not edges or len(tops) < 2:
        return Err(
            DomainError(
                "INSUFFICIENT_SIMPLICES",
                f"Need non-empty vertices/edges and >=2 {min_dim}-simplices",
            ),
            refusal=True,
        )
    return Ok((verts, edges, tops))


def extract_simplicial_d0_and_overlap(
    complex_obj: SimplicialComplex,
    min_dim: int = 3,
    *,
    simplex_pair: tuple[tuple[int, ...], tuple[int, ...]] | None = None,
) -> Result[tuple[tuple[tuple[Fraction, ...], ...], PresheafComplexLink], DomainError]:
    """Extract exact Fraction d0 incidence matrix and a shared-overlap top-simplex pair."""
    val_res = _validate_complex_inputs(complex_obj, min_dim)
    if isinstance(val_res, Err):
        return val_res
    verts, edges, tops = val_res.value

    vert_idx = {v[0]: i for i, v in enumerate(verts)}
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)
    rows: list[tuple[Fraction, ...]] = []
    for edge in edges:
        if len(edge) != 2:
            return Err(DomainError("INVALID_COMPLEX", f"Invalid edge {edge!r}"), refusal=True)
        u, v = edge
        if u not in vert_idx or v not in vert_idx:
            return Err(
                DomainError("INVALID_COMPLEX", f"Edge ({u}, {v}) references unknown vertex"),
                refusal=True,
            )
        row = [zero] * len(verts)
        row[vert_idx[u]] = neg_one
        row[vert_idx[v]] = one
        rows.append(tuple(row))

    if simplex_pair is None:
        overlap_pair = _find_shared_overlap_pair(tops)
    else:
        if len(simplex_pair) != 2 or any(cell not in tops for cell in simplex_pair):
            return Err(DomainError("INVALID_SIMPLEX_PAIR", "Expected two top simplices"), True)
        a, b = simplex_pair
        if a == b:
            return Err(DomainError("INVALID_SIMPLEX_PAIR", "Expected distinct top simplices"), True)
        overlap_pair = (a, b, tuple(sorted(set(a).intersection(b))))
    if overlap_pair is None or len(overlap_pair[2]) < 2:
        return Err(
            DomainError(
                "NO_SHARED_OVERLAP",
                f"No pair of {min_dim}-simplices shares at least 2 vertices",
            ),
            refusal=True,
        )
    s_a, s_b, shared = overlap_pair
    return Ok(
        (
            tuple(rows),
            PresheafComplexLink(
                simplex_dim=min_dim,
                num_vertices=len(verts),
                num_edges=len(edges),
                num_top_simplices=len(tops),
                shared_overlap_vertices=shared,
                simplex_a=s_a,
                simplex_b=s_b,
            ),
        )
    )


def _find_shared_overlap_pair(
    tops: Sequence[tuple[int, ...]],
) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]] | None:
    for i, s_a in enumerate(tops):
        set_a = set(s_a)
        for s_b in tops[i + 1 :]:
            shared = tuple(sorted(v for v in s_b if v in set_a))
            if len(shared) >= 2:
                return s_a, s_b, shared
    return None


def _build_bell_patch_state() -> Result[DensityMatrix, DomainError]:
    zero = Fraction(0, 1)
    half = Fraction(1, 2)
    entries: list[Fraction] = [zero] * 64
    for r, c in ((0, 0), (0, 6), (6, 0), (6, 6)):
        entries[r * 8 + c] = half
    return DensityMatrix.try_from_raw(8, entries)


def _build_mixed_patch_state() -> Result[DensityMatrix, DomainError]:
    zero = Fraction(0, 1)
    quarter = Fraction(1, 4)
    entries: list[Fraction] = [zero] * 64
    for idx in (0, 2, 4, 6):
        entries[idx * 8 + idx] = quarter
    return DensityMatrix.try_from_raw(8, entries)


def build_simplicial_overlap_presheaf(
    complex_obj: SimplicialComplex,
    *,
    compatible: bool = False,
    min_dim: int = 3,
) -> Result[tuple[QuantumPresheaf, PresheafComplexLink], DomainError]:
    """Build a 4-event causal diamond presheaf on two shared vertices of S_A intersect S_B."""
    ext_res = extract_simplicial_d0_and_overlap(complex_obj, min_dim=min_dim)
    if isinstance(ext_res, Err):
        return ext_res
    _, link = ext_res.value
    v0, v1 = link.shared_overlap_vertices[0], link.shared_overlap_vertices[1]
    max_v = max(v[0] for v in complex_obj.cells[0])
    a_lbl, b_lbl = max_v + 1, max_v + 2
    ev0, ev1, eva, evb = (
        CausalEvent(v0),
        CausalEvent(v1),
        CausalEvent(a_lbl),
        CausalEvent(b_lbl),
    )
    cs = CausalSet.from_relations(
        (ev0, ev1, eva, evb),
        ((v0, a_lbl), (v1, a_lbl), (v0, b_lbl), (v1, b_lbl)),
    )
    mix2_res = DensityMatrix.try_maximally_mixed(2)
    if isinstance(mix2_res, Err):
        return mix2_res
    bell_res = _build_bell_patch_state()
    if isinstance(bell_res, Err):
        return bell_res
    patch_b_res = (
        bell_res if compatible else _build_mixed_patch_state()
    )
    if isinstance(patch_b_res, Err):
        return patch_b_res

    qp: QuantumPresheaf = QuantumPresheaf(causal_set=cs, event_indexed_qubits=True)
    for ev, st in (
        (ev0, mix2_res.value),
        (ev1, mix2_res.value),
        (eva, bell_res.value),
        (evb, patch_b_res.value),
    ):
        step = qp.try_assign_state(ev, st)
        if isinstance(step, Err):
            return step
        qp = step.value
    comparison_map = PresheafOverlapMap(
        simplices=(link.simplex_a, link.simplex_b),
        vertex_events=((v0, v0), (v1, v1)),
        patch_events=(a_lbl, b_lbl),
    )
    return Ok((qp, replace(link, comparison_map=comparison_map)))


def _validate_presheaf_for_coupling(
    presheaf: QuantumPresheaf, metric: str, tolerance: int | Fraction
) -> Result[Fraction, DomainError]:
    if not isinstance(presheaf, QuantumPresheaf):
        return Err(
            DomainError("INVALID_PRESHEAF", "presheaf must be a QuantumPresheaf"),
            refusal=True,
        )
    if not presheaf.event_indexed_qubits:
        return Err(
            DomainError(
                "EVENT_INDEXING_REQUIRED",
                "QuantumPresheaf must have event_indexed_qubits=True",
            ),
            refusal=True,
        )
    if not isinstance(metric, str) or metric not in _ALLOWED_METRICS:
        return Err(
            DomainError("INVALID_METRIC", f"Unsupported metric {metric!r}"),
            refusal=True,
        )
    tol_res = coerce_exact_fraction(tolerance)
    if isinstance(tol_res, Err):
        return tol_res
    if tol_res.value < 0:
        return Err(
            DomainError("INVALID_TOLERANCE", f"tolerance must be >= 0, got {tol_res.value}"),
            refusal=True,
        )
    for ev in presheaf.causal_set.events:
        if presheaf.get_state(ev) is None:
            return Err(
                DomainError(
                    "INCOMPLETE_STATE_ASSIGNMENT",
                    f"Event {ev.label} has no assigned density matrix",
                ),
                refusal=True,
            )
    if not presheaf.causal_set.covering_edges():
        return Err(
            DomainError("NO_COVERING_EDGES", "CausalSet must have at least one Hasse edge"),
            refusal=True,
        )
    return tol_res


def _density_metric_distance(
    a: DensityMatrix, b: DensityMatrix, metric: str
) -> Result[Fraction, DomainError]:
    if metric == "entrywise_l1":
        return try_entrywise_l1_distance(a, b)
    if metric == "hilbert_schmidt_sq":
        return try_hilbert_schmidt_distance_sq(a, b)
    return try_schatten1_distance(a, b)


def _diagonal_l1_gap(a: DensityMatrix, b: DensityMatrix) -> Fraction:
    return sum(
        (abs(a.entry(i, i).re - b.entry(i, i).re) for i in range(a.dim)),
        Fraction(0, 1),
    )


def _compute_overlap_distances_and_gap(
    presheaf: QuantumPresheaf, metric: str
) -> Result[tuple[list[Fraction], Fraction], DomainError]:
    assigned: list[tuple[CausalEvent, tuple[int, ...], DensityMatrix]] = []
    for ev in presheaf.causal_set.events:
        raw = presheaf.get_state(ev)
        if not isinstance(raw, DensityMatrix):
            return Err(
                DomainError("INVALID_DENSITY_MATRIX", f"Event {ev.label} state unvalidated"),
                refusal=True,
            )
        assigned.append((ev, presheaf.causal_set.causal_past_labels(ev), raw))

    distances: list[Fraction] = []
    total_diag_gap = Fraction(0, 1)
    for i, (ex, px, rx) in enumerate(assigned):
        px_set = set(px)
        for ey, py, ry in assigned[i + 1 :]:
            if presheaf.causal_set.precedes(ex, ey) or presheaf.causal_set.precedes(ey, ex):
                continue
            shared = tuple(lbl for lbl in py if lbl in px_set)
            if not shared:
                continue
            mx = try_partial_trace_qubits(rx, px, shared)
            if isinstance(mx, Err):
                return mx
            my = try_partial_trace_qubits(ry, py, shared)
            if isinstance(my, Err):
                return my
            dist_res = _density_metric_distance(mx.value, my.value, metric)
            if isinstance(dist_res, Err):
                return dist_res
            distances.append(dist_res.value)
            total_diag_gap += _diagonal_l1_gap(mx.value, my.value)
    return Ok((distances, total_diag_gap))


def _solve_and_verify_lp(
    omega: Sequence[Fraction], d0: Sequence[Sequence[Fraction]]
) -> Result[ExactL1Result, DomainError]:
    lp_res = solve_exact_l1_quotient_checked(omega, d0)
    if isinstance(lp_res, Err):
        return lp_res
    lp_val = lp_res.value
    cert_res = verify_exact_primal_dual_certificate(
        d0, omega, lp_val.primal_alpha, lp_val.dual_witness
    )
    if isinstance(cert_res, Err):
        return cert_res
    if cert_res.value != lp_val.primal_obj:
        return Err(
            DomainError(
                "CERTIFICATE_MISMATCH",
                f"Verified objective {cert_res.value} != LP primal_obj {lp_val.primal_obj}",
            ),
            refusal=True,
        )
    return Ok(lp_val)


def _evaluate_dfm_coupling(
    complex_obj: SimplicialComplex,
    d0_complex: Sequence[Sequence[Fraction]],
    edge_b2_mats: Sequence[B2Matrix],
) -> Result[tuple[str, ExactL1Result], DomainError]:
    edges = [(u, v) for u, v in complex_obj.cells[1]]
    vertex_index = {label: i for i, (label,) in enumerate(complex_obj.cells[0])}
    indexed_edges = [(vertex_index[u], vertex_index[v]) for u, v in edges]
    gauge_res = spanning_tree_gauge_fix(len(vertex_index), indexed_edges, edge_b2_mats)
    if isinstance(gauge_res, Err):
        return gauge_res
    gauge = gauge_res.value
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    faces = complex_obj.cells.get(2, [])
    ident = Mat2Q.identity()
    is_curved = _has_curved_face_holonomy(faces, edge_idx, edge_b2_mats, ident)
    if isinstance(is_curved, Err):
        return is_curved

    if is_curved.value:
        cls_name = "Curved"
    elif all(m == ident for m in gauge.residual_edges):
        cls_name = "GaugeTrivial"
    else:
        cls_name = "FlatNontrivial"

    omega_dfm = [
        abs(m.entries[0][0] - 1) + abs(m.entries[0][1]) + abs(m.entries[1][1] - 1)
        for m in gauge.residual_edges
    ]
    lp_res = _solve_and_verify_lp(omega_dfm, d0_complex)
    if isinstance(lp_res, Err):
        return lp_res
    return Ok((cls_name, lp_res.value))


def _has_curved_face_holonomy(
    faces: Sequence[tuple[int, ...]],
    edge_idx: dict[tuple[int, int], int],
    edge_b2_mats: Sequence[B2Matrix],
    ident: Mat2Q,
) -> Result[bool, DomainError]:
    for u, v, w in faces:
        m_uv = _as_mat2(edge_b2_mats[edge_idx[(u, v)]])
        m_vw = _as_mat2(edge_b2_mats[edge_idx[(v, w)]])
        inv_uw_res = _as_mat2(edge_b2_mats[edge_idx[(u, w)]]).try_inv()
        if isinstance(inv_uw_res, Err):
            return inv_uw_res
        if inv_uw_res.value.mul(m_vw).mul(m_uv) != ident:
            return Ok(True)
    return Ok(False)


def _as_mat2(mat: Mat2Q | B2Matrix) -> Mat2Q:
    return mat.to_mat2() if isinstance(mat, B2Matrix) else mat


def _mismatch_report(
    presheaf: QuantumPresheaf, metric: str, tolerance: Fraction
) -> Result[PresheafMismatchReport, DomainError]:
    cech = CechCohomology(presheaf, metric=metric).try_defect_report()
    if isinstance(cech, Err):
        return cech
    overlap = presheaf.try_overlap_compatibility(tolerance=tolerance)
    if isinstance(overlap, Err):
        return overlap
    distances = _compute_overlap_distances_and_gap(presheaf, metric)
    if isinstance(distances, Err):
        return distances
    gaps, diagonal_gap = distances.value
    overlap_max = max(gaps, default=Fraction(0))
    regime: CompatibilityRegime = "Compatible"
    if any(gap > tolerance for _, _, gap in cech.value.edge_defects):
        regime = "HasseRed"
    elif overlap_max > tolerance:
        regime = "HasseGreenOverlapRed"
    return Ok(PresheafMismatchReport(
        cech_report=cech.value,
        overlap_receipt=overlap.value,
        tolerance=tolerance,
        overlap_mismatch_sum=sum(gaps, Fraction(0)),
        overlap_mismatch_max=overlap_max,
        compatibility_regime=regime,
        diagonal_marginal_gap_l1=diagonal_gap,
    ))


def evaluate_presheaf_mismatch(
    presheaf: QuantumPresheaf,
    *,
    metric: str = "entrywise_l1",
    tolerance: int | Fraction = Fraction(0),
) -> Result[PresheafMismatchReport, DomainError]:
    """Measure actual restrictions and shared pasts with no repair variables.

    Each unordered incomparable pair contributes one symmetric distance. Relabeling
    permutes the pairs and conjugates the marginals by a common basis permutation.
    The sums and maxima are invariant. The separate overlap receipt checks all
    overlapping pairs using squared Hilbert–Schmidt distance.
    """
    tol = _validate_presheaf_for_coupling(presheaf, metric, tolerance)
    if isinstance(tol, Err):
        return tol
    return _mismatch_report(presheaf, metric, tol.value)


def _check_causal_projection(
    presheaf: QuantumPresheaf, link: PresheafComplexLink, mapping: PresheafOverlapMap
) -> Result[None, DomainError]:
    if (len(mapping.vertex_events) != 2 or len(mapping.patch_events) != 2
            or any(len(pair) != 2 for pair in mapping.vertex_events)):
        return Err(DomainError("INVALID_PRESHEAF_MAP", "Expected two roots and two patches"), True)
    vertices, roots = zip(*mapping.vertex_events, strict=True)
    labels = (*roots, *mapping.patch_events)
    if (any(type(label) is not int for label in (*vertices, *labels))
            or len(set(vertices)) != 2 or not set(vertices) <= set(link.shared_overlap_vertices)
            or len(set(labels)) != 4):
        return Err(DomainError("INVALID_PRESHEAF_MAP", "Invalid shared vertices or labels"), True)
    causal_set = presheaf.causal_set
    expected_edges = {(root, patch) for root in roots for patch in mapping.patch_events}
    if len(causal_set.events) != 4 or {e.label for e in causal_set.events} != set(labels):
        return Err(DomainError("PRESHEAF_MAP_MISMATCH", "Expected the mapped four events"), True)
    if set(causal_set.relations) != expected_edges:
        return Err(DomainError("PRESHEAF_MAP_MISMATCH", "Expected the mapped causal diamond"), True)
    return Ok(None)


def evaluate_presheaf_lp_coupling(
    complex_obj: SimplicialComplex,
    presheaf: QuantumPresheaf,
    *,
    comparison_map: PresheafOverlapMap | None = None,
    min_dim: int = 3,
    metric: str = "entrywise_l1",
    tolerance: int | Fraction = Fraction(0),
    edge_b2_mats: Sequence[B2Matrix] | None = None,
) -> Result[PresheafLpCouplingReport, DomainError]:
    """Check a supplied two-vertex causal projection of a simplicial overlap."""
    tol = _validate_presheaf_for_coupling(presheaf, metric, tolerance)
    if isinstance(tol, Err):
        return tol
    if not isinstance(comparison_map, PresheafOverlapMap):
        return Err(DomainError("PRESHEAF_MAP_REQUIRED", "Supply the overlap projection"), True)
    ext = extract_simplicial_d0_and_overlap(
        complex_obj, min_dim=min_dim, simplex_pair=comparison_map.simplices
    )
    if isinstance(ext, Err):
        return ext
    d0, link = ext.value
    checked = _check_causal_projection(presheaf, link, comparison_map)
    if isinstance(checked, Err):
        return checked
    mismatch = _mismatch_report(presheaf, metric, tol.value)
    if isinstance(mismatch, Err):
        return mismatch
    dfm_cls: str | None = None
    dfm_lp: ExactL1Result | None = None
    if edge_b2_mats is not None:
        dfm = _evaluate_dfm_coupling(complex_obj, d0, edge_b2_mats)
        if isinstance(dfm, Err):
            return dfm
        dfm_cls, dfm_lp = dfm.value

    return Ok(PresheafLpCouplingReport(
        complex_link=replace(link, comparison_map=comparison_map),
        mismatch=mismatch.value,
        dfm_classification=dfm_cls,
        dfm_lp_result=dfm_lp,
    ))


def run_3d_s3_presheaf_lp_coupling(
    *,
    compatible: bool = False,
    edge_b2_mats: Sequence[B2Matrix] | None = None,
) -> Result[PresheafLpCouplingReport, DomainError]:
    """Run exact presheaf-LP coupling on the 3D 4-simplex boundary S^3."""
    s3 = build_4simplex_boundary_3sphere()
    built = build_simplicial_overlap_presheaf(s3, compatible=compatible, min_dim=3)
    if isinstance(built, Err):
        return built
    qp, link = built.value
    return evaluate_presheaf_lp_coupling(
        s3, qp, comparison_map=link.comparison_map, min_dim=3, edge_b2_mats=edge_b2_mats
    )


@dataclass(frozen=True, slots=True)
class SignedTriangleRepair:
    """Three separate outputs of one oriented triangular overlap."""

    hasse_restriction_defect: Fraction
    shared_past_mismatch: Fraction
    certified_repair_cost: Fraction
    verdict: Literal["compatible", "obstructed"]
    repair_on_edges: tuple[Fraction, ...]
    dual_witness: tuple[Fraction, ...]
    oriented_edges: tuple[tuple[int, int], ...]
    total_signs: tuple[int, int]
    repairs_unsigned_countermodel: bool = False
    inlet_solve_consumer: bool = False
    authority_effect: str = "None"


def _order_sign(source: tuple[int, ...], target: tuple[int, ...]) -> int:
    position = {vertex: index for index, vertex in enumerate(source)}
    permutation = [position[vertex] for vertex in target]
    sign = 1
    for i, left in enumerate(permutation):
        for right in permutation[i + 1 :]:
            if left > right:
                sign = -sign
    return sign


def _face_inclusion_sign(cell: tuple[int, ...], face: tuple[int, ...]) -> int:
    omitted = [index for index, vertex in enumerate(cell) if vertex not in set(face)]
    induced = tuple(vertex for vertex in cell if vertex in set(face))
    boundary = 1 if omitted[0] % 2 == 0 else -1
    return boundary * _order_sign(induced, face)


def _oriented_edges(triangle: tuple[int, int, int]) -> tuple[tuple[int, int], ...]:
    a, b, c = triangle
    return ((a, b), (b, c), (c, a))


def _triangle_coboundary(triangle: tuple[int, int, int]) -> tuple[tuple[Fraction, ...], ...]:
    index = {vertex: column for column, vertex in enumerate(triangle)}
    rows: list[tuple[Fraction, ...]] = []
    for tail, head in _oriented_edges(triangle):
        row = [Fraction(0), Fraction(0), Fraction(0)]
        row[index[tail]] = Fraction(-1)
        row[index[head]] = Fraction(1)
        rows.append(tuple(row))
    return tuple(rows)


def _parse_chart_triple(
    values: tuple[int | Fraction, int | Fraction, int | Fraction], label: str
) -> Result[tuple[Fraction, Fraction, Fraction], DomainError]:
    parsed: list[Fraction] = []
    for item in values:
        exact = coerce_exact_fraction(item)
        if isinstance(exact, Err):
            return Err(DomainError(exact.error.code, f"{label}: {exact.error.message}"), True)
        parsed.append(exact.value)
    return Ok((parsed[0], parsed[1], parsed[2]))


def _incident_tetrahedra(
    complex_obj: SimplicialComplex, triangle: tuple[int, int, int]
) -> Result[tuple[tuple[int, ...], tuple[int, ...]], DomainError]:
    if complex_obj.max_dim != 3:
        return Err(DomainError("INVALID_DIMENSION", "The triangle adapter uses a 3-complex"), True)
    face = tuple(sorted(triangle))
    incident = [
        cell
        for cell in complex_obj.cells.get(3, [])
        if set(face) <= set(cell)
    ]
    if len(incident) != 2:
        return Err(
            DomainError("NOT_A_TRIANGULAR_OVERLAP", f"Expected two cofaces, found {len(incident)}"),
            True,
        )
    return Ok((incident[0], incident[1]))


def _chart_defect(
    left: tuple[Fraction, Fraction, Fraction],
    right: tuple[Fraction, Fraction, Fraction],
    signs: tuple[int, int],
) -> tuple[Fraction, Fraction, Fraction]:
    return (
        signs[0] * left[0] - signs[1] * right[0],
        signs[0] * left[1] - signs[1] * right[1],
        signs[0] * left[2] - signs[1] * right[2],
    )


RepairVectors = tuple[
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
]


def _equal_residual_repair(defect: tuple[Fraction, Fraction, Fraction]) -> RepairVectors:
    share = sum(defect, Fraction(0)) / 3
    repair = (
        defect[0] - share,
        defect[1] - share,
        defect[2] - share,
    )
    alpha = (Fraction(0), repair[0], repair[0] + repair[1])
    if share == 0:
        sign = Fraction(0)
    elif share > 0:
        sign = Fraction(1)
    else:
        sign = Fraction(-1)
    return alpha, repair, (sign, sign, sign)


def _image(
    operator: tuple[tuple[Fraction, ...], ...], alpha: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    columns = range(3)
    return (
        sum((operator[0][column] * alpha[column] for column in columns), Fraction(0)),
        sum((operator[1][column] * alpha[column] for column in columns), Fraction(0)),
        sum((operator[2][column] * alpha[column] for column in columns), Fraction(0)),
    )


def _certified_edge_repair(
    defect: tuple[Fraction, Fraction, Fraction], triangle: tuple[int, int, int]
) -> Result[tuple[Fraction, tuple[Fraction, ...], tuple[Fraction, ...]], DomainError]:
    """Return the equal-residual repair, not an arbitrary optimal LP vertex.

    The residual is (s/3, s/3, s/3), where s is the sum of the defect. The
    repair is the defect minus that residual. Global sign reversal sends this
    repair and its constant witness to their negatives.
    """
    operator = _triangle_coboundary(triangle)
    alpha, repair, witness = _equal_residual_repair(defect)
    if _image(operator, alpha) != repair:
        return Err(DomainError("CANONICAL_REPAIR", "The equal residual is not a coboundary"), True)
    verified = verify_exact_primal_dual_certificate(operator, defect, alpha, witness)
    if isinstance(verified, Err):
        return verified
    solved = solve_exact_l1_quotient_checked(defect, operator)
    if isinstance(solved, Err):
        return solved
    if verified.value != solved.value.primal_obj:
        return Err(DomainError("CERTIFICATE_MISMATCH", "Repair cost did not match"), True)
    return Ok((verified.value, repair, witness))


def evaluate_signed_triangular_overlap(
    complex_obj: SimplicialComplex,
    triangle: tuple[int, int, int],
    chart_edge_values: tuple[
        tuple[int | Fraction, int | Fraction, int | Fraction],
        tuple[int | Fraction, int | Fraction, int | Fraction],
    ],
    chart_vertex_values: tuple[
        tuple[int | Fraction, int | Fraction, int | Fraction],
        tuple[int | Fraction, int | Fraction, int | Fraction],
    ],
    orientation_signs: tuple[int, int] = (1, 1),
    *,
    repair_matrix: object | None = None,
) -> Result[SignedTriangleRepair, DomainError]:
    """Repair one triangular overlap through its face-inclusion defect.

    The S4b inlet solve is not a consumer. This report does not repair the
    unsigned patch-label fit. AuthorityEffect: None.
    """
    if repair_matrix is not None:
        return Err(DomainError("REPAIR_MATRIX_SUPPLIED", "The repair map is derived here"), True)
    if len(triangle) != 3 or len(set(triangle)) != 3:
        return Err(DomainError("INVALID_TRIANGLE", "Expected three distinct vertices"), True)
    if orientation_signs not in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        return Err(DomainError("INVALID_ORIENTATION", "Signs must be +1 or -1"), True)
    incident = _incident_tetrahedra(complex_obj, triangle)
    if isinstance(incident, Err):
        return incident
    left_edges = _parse_chart_triple(chart_edge_values[0], "chart edge 0")
    if isinstance(left_edges, Err):
        return left_edges
    right_edges = _parse_chart_triple(chart_edge_values[1], "chart edge 1")
    if isinstance(right_edges, Err):
        return right_edges
    left_vertices = _parse_chart_triple(chart_vertex_values[0], "chart vertex 0")
    if isinstance(left_vertices, Err):
        return left_vertices
    right_vertices = _parse_chart_triple(chart_vertex_values[1], "chart vertex 1")
    if isinstance(right_vertices, Err):
        return right_vertices
    total_signs = (
        _face_inclusion_sign(incident.value[0], triangle) * orientation_signs[0],
        _face_inclusion_sign(incident.value[1], triangle) * orientation_signs[1],
    )
    defect = _chart_defect(left_edges.value, right_edges.value, total_signs)
    hasse = sum((abs(item) for item in defect), Fraction(0))
    shared = sum(
        (abs(left_vertices.value[index] - right_vertices.value[index]) for index in range(3)),
        Fraction(0),
    )
    repaired = _certified_edge_repair(defect, triangle)
    if isinstance(repaired, Err):
        return repaired
    cost, repair, witness = repaired.value
    obstructed = hasse != 0 or shared != 0 or cost != 0
    return Ok(
        SignedTriangleRepair(
            hasse_restriction_defect=hasse,
            shared_past_mismatch=shared,
            certified_repair_cost=cost,
            verdict="obstructed" if obstructed else "compatible",
            repair_on_edges=repair,
            dual_witness=witness,
            oriented_edges=_oriented_edges(triangle),
            total_signs=total_signs,
        )
    )


def unsigned_patch_label_fit(
    presheaf: QuantumPresheaf,
) -> Result[dict[str, object], DomainError]:
    """Sum defects on the smaller patch label.

    Swapping which state sits on that label changes this scalar. The Hasse sum
    and the shared-past distance stay put. This is not a signed repair.
    """
    mismatch = evaluate_presheaf_mismatch(presheaf)
    if isinstance(mismatch, Err):
        return mismatch
    patches = [
        event.label
        for event in presheaf.causal_set.events
        if len(presheaf.causal_set.causal_past_labels(event)) == 3
    ]
    if len(patches) != 2:
        return Err(DomainError("PATCH_COUNT", "Expected two patch events"), True)
    smaller = min(patches)
    fit = sum(
        (
            defect
            for _tail, head, defect in mismatch.value.cech_report.edge_defects
            if head == smaller
        ),
        Fraction(0),
    )
    return Ok(
        {
            "unsigned_scalar_fit": fit,
            "hasse_restriction_defect": mismatch.value.cech_report.zero_coboundary_norm,
            "shared_past_mismatch": mismatch.value.overlap_mismatch_sum,
            "repairs_signed_triangle": False,
            "authority_effect": "None",
        }
    )


def run_4d_s4_presheaf_lp_coupling(
    *,
    compatible: bool = False,
    edge_b2_mats: Sequence[B2Matrix] | None = None,
) -> Result[PresheafLpCouplingReport, DomainError]:
    """Run exact presheaf-LP coupling on the 4D 5-simplex boundary S^4."""
    s4 = build_5simplex_boundary_4sphere()
    built = build_simplicial_overlap_presheaf(s4, compatible=compatible, min_dim=4)
    if isinstance(built, Err):
        return built
    qp, link = built.value
    return evaluate_presheaf_lp_coupling(
        s4, qp, comparison_map=link.comparison_map, min_dim=4, edge_b2_mats=edge_b2_mats
    )


__all__ = [
    "CompatibilityRegime",
    "PresheafComplexLink",
    "PresheafLpCouplingReport",
    "PresheafMismatchReport",
    "PresheafOverlapMap",
    "build_simplicial_overlap_presheaf",
    "evaluate_presheaf_lp_coupling",
    "evaluate_presheaf_mismatch",
    "extract_simplicial_d0_and_overlap",
    "run_3d_s3_presheaf_lp_coupling",
    "run_4d_s4_presheaf_lp_coupling",
    "evaluate_signed_triangular_overlap",
    "unsigned_patch_label_fit",
    "SignedTriangleRepair",
]
