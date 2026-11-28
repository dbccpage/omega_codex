"""Exact rational coupling between simplicial complexes, causal presheaves, DFM, and exact LP.

Connects:
- ``gr_l1.domain.geometry.complex`` (3D S^3 = dDelta^4, 4D S^4 = dDelta^5)
- ``gr_l1.domain.presheaf`` (QuantumPresheaf, CechCohomology, try_overlap_compatibility)
- ``gr_l1.domain.presheaf.horizon_report_fibre`` (find_lggr_witness)
- ``gr_l1.domain.cochain.nonabelian_dfm`` (B2Matrix, spanning_tree_gauge_fix)
- ``gr_l1.domain.solvers.exact_lp`` (solve_exact_l1_quotient_checked)
- ``gr_l1.domain.cochain.dual_certificate`` (verify_exact_primal_dual_certificate)

Zero floats, zero numpy/scipy, zero outer-layer or speculative imports.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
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
    find_lggr_witness,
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

LggrRegime = Literal["GaugeTrivial", "HasseGreenOverlapRed", "HasseRed"]
_ALLOWED_METRICS = frozenset({"entrywise_l1", "hilbert_schmidt_sq", "schatten1"})


@dataclass(frozen=True, slots=True)
class PresheafComplexLink:
    """Overlap witness linking two top-dimensional simplices to shared causal-past vertices."""

    simplex_dim: int
    num_vertices: int
    num_edges: int
    num_top_simplices: int
    shared_overlap_vertices: tuple[int, ...]
    simplex_a: tuple[int, ...]
    simplex_b: tuple[int, ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PresheafComplexLink):
            return False
        return (
            self.simplex_dim,
            self.num_vertices,
            self.num_edges,
            self.num_top_simplices,
            self.shared_overlap_vertices,
            self.simplex_a,
            self.simplex_b,
            self.authority_effect,
        ) == (
            other.simplex_dim,
            other.num_vertices,
            other.num_edges,
            other.num_top_simplices,
            other.shared_overlap_vertices,
            other.simplex_a,
            other.simplex_b,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class PresheafLpCouplingReport:
    """End-to-end exact rational presheaf, LGGR, DFM, and LP quotient certification report."""

    complex_link: PresheafComplexLink
    cech_report: CechDefectReport
    overlap_receipt: OverlapCompatibilityReceipt
    hasse_lp_result: ExactL1Result
    overlap_lp_result: ExactL1Result
    lggr_regime: LggrRegime
    dfm_classification: str | None
    dfm_lp_result: ExactL1Result | None
    diagonal_marginal_gap_l1: Fraction
    dual_certificates_verified: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PresheafLpCouplingReport):
            return False
        return (
            self.complex_link,
            self.cech_report,
            self.overlap_receipt,
            self.hasse_lp_result,
            self.overlap_lp_result,
            self.lggr_regime,
            self.dfm_classification,
            self.dfm_lp_result,
            self.diagonal_marginal_gap_l1,
            self.dual_certificates_verified,
            self.authority_effect,
        ) == (
            other.complex_link,
            other.cech_report,
            other.overlap_receipt,
            other.hasse_lp_result,
            other.overlap_lp_result,
            other.lggr_regime,
            other.dfm_classification,
            other.dfm_lp_result,
            other.diagonal_marginal_gap_l1,
            other.dual_certificates_verified,
            other.authority_effect,
        )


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
    if complex_obj.max_dim < min_dim:
        return Err(
            DomainError(
                "INVALID_DIMENSION",
                f"Complex max_dim {complex_obj.max_dim} < required min_dim {min_dim}",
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
    complex_obj: SimplicialComplex, min_dim: int = 3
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
    for u, v in edges:
        if u not in vert_idx or v not in vert_idx:
            return Err(
                DomainError("INVALID_COMPLEX", f"Edge ({u}, {v}) references unknown vertex"),
                refusal=True,
            )
        row = [zero] * len(verts)
        row[vert_idx[u]] = neg_one
        row[vert_idx[v]] = one
        rows.append(tuple(row))

    overlap_pair = _find_shared_overlap_pair(tops)
    if overlap_pair is None:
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
    return Ok((qp, link))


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
    if metric not in _ALLOWED_METRICS:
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


def _compute_overlap_edges_and_gap(
    presheaf: QuantumPresheaf, metric: str
) -> Result[tuple[list[tuple[int, int, Fraction]], Fraction], DomainError]:
    assigned: list[tuple[CausalEvent, tuple[int, ...], DensityMatrix]] = []
    for ev in presheaf.causal_set.events:
        raw = presheaf.get_state(ev)
        if not isinstance(raw, DensityMatrix):
            return Err(
                DomainError("INVALID_DENSITY_MATRIX", f"Event {ev.label} state unvalidated"),
                refusal=True,
            )
        assigned.append((ev, presheaf.causal_set.causal_past_labels(ev), raw))

    overlap_edges: list[tuple[int, int, Fraction]] = []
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
            overlap_edges.append((ex.label, ey.label, dist_res.value))
            total_diag_gap += _diagonal_l1_gap(mx.value, my.value)
    return Ok((overlap_edges, total_diag_gap))


def _build_d0_and_omega(
    vertex_labels: Sequence[int],
    edge_defects: Sequence[tuple[int, int, Fraction]],
) -> tuple[list[list[Fraction]], list[Fraction]]:
    v_idx = {lbl: idx for idx, lbl in enumerate(vertex_labels)}
    zero = Fraction(0, 1)
    one = Fraction(1, 1)
    neg_one = Fraction(-1, 1)
    d0: list[list[Fraction]] = []
    omega: list[Fraction] = []
    for u, v, val in edge_defects:
        row = [zero] * len(vertex_labels)
        row[v_idx[u]] = neg_one
        row[v_idx[v]] = one
        d0.append(row)
        omega.append(val)
    return d0, omega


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


def _classify_lggr_regime(
    hasse_obj: Fraction, overlap_obj: Fraction, overlap_compatible: bool
) -> Result[LggrRegime, DomainError]:
    is_hasse_green = hasse_obj == 0
    wit_res = find_lggr_witness(
        (0, 1),
        lambda x, y: True if is_hasse_green else (x == y),
        lambda _x: hasse_obj,
        lambda x: Fraction(0, 1) if x == 0 else overlap_obj,
    )
    if isinstance(wit_res, Err):
        return wit_res
    if not is_hasse_green:
        return Ok("HasseRed")
    if wit_res.value is not None or not overlap_compatible:
        return Ok("HasseGreenOverlapRed")
    return Ok("GaugeTrivial")


def _evaluate_dfm_coupling(
    complex_obj: SimplicialComplex,
    d0_complex: Sequence[Sequence[Fraction]],
    edge_b2_mats: Sequence[B2Matrix],
) -> Result[tuple[str, ExactL1Result], DomainError]:
    raw_edges = complex_obj.cells[1]
    edges: list[tuple[int, int]] = []
    for edge in raw_edges:
        if len(edge) != 2:
            return Err(
                DomainError("INVALID_COMPLEX", f"Expected 2-vertex edge, got {edge!r}"),
                refusal=True,
            )
        edges.append((edge[0], edge[1]))
    gauge_res = spanning_tree_gauge_fix(complex_obj.num_vertices, edges, edge_b2_mats)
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


def _solve_hasse_and_overlap(
    presheaf: QuantumPresheaf,
    cech_report: CechDefectReport,
    overlap_compatible: bool,
    metric: str,
) -> Result[tuple[ExactL1Result, ExactL1Result, Fraction, LggrRegime], DomainError]:
    ov_edges_res = _compute_overlap_edges_and_gap(presheaf, metric)
    if isinstance(ov_edges_res, Err):
        return ov_edges_res
    ov_edges, diag_gap = ov_edges_res.value

    verts = [ev.label for ev in presheaf.causal_set.events]
    d0_hasse, omega_hasse = _build_d0_and_omega(verts, cech_report.edge_defects)
    hasse_lp_res = _solve_and_verify_lp(omega_hasse, d0_hasse)
    if isinstance(hasse_lp_res, Err):
        return hasse_lp_res

    d0_aug, omega_aug = _build_d0_and_omega(verts, list(cech_report.edge_defects) + ov_edges)
    overlap_lp_res = _solve_and_verify_lp(omega_aug, d0_aug)
    if isinstance(overlap_lp_res, Err):
        return overlap_lp_res

    regime_res = _classify_lggr_regime(
        hasse_lp_res.value.primal_obj,
        overlap_lp_res.value.primal_obj,
        overlap_compatible,
    )
    if isinstance(regime_res, Err):
        return regime_res
    return Ok((hasse_lp_res.value, overlap_lp_res.value, diag_gap, regime_res.value))


def evaluate_presheaf_lp_coupling(
    complex_obj: SimplicialComplex,
    presheaf: QuantumPresheaf,
    *,
    min_dim: int = 3,
    metric: str = "entrywise_l1",
    tolerance: int | Fraction = Fraction(0, 1),
    edge_b2_mats: Sequence[B2Matrix] | None = None,
) -> Result[PresheafLpCouplingReport, DomainError]:
    """Couple simplicial complex, causal presheaf overlap, LGGR, DFM, and exact LP."""
    tol_res = _validate_presheaf_for_coupling(presheaf, metric, tolerance)
    if isinstance(tol_res, Err):
        return tol_res
    ext_res = extract_simplicial_d0_and_overlap(complex_obj, min_dim=min_dim)
    if isinstance(ext_res, Err):
        return ext_res
    d0_complex, link = ext_res.value

    cech_res = CechCohomology(presheaf, metric=metric).try_defect_report()
    if isinstance(cech_res, Err):
        return cech_res
    overlap_res = presheaf.try_overlap_compatibility(tolerance=tol_res.value)
    if isinstance(overlap_res, Err):
        return overlap_res

    lp_res = _solve_hasse_and_overlap(
        presheaf, cech_res.value, overlap_res.value.is_compatible, metric
    )
    if isinstance(lp_res, Err):
        return lp_res
    hasse_lp, overlap_lp, diag_gap, lggr_regime = lp_res.value

    dfm_cls: str | None = None
    dfm_lp: ExactL1Result | None = None
    if edge_b2_mats is not None:
        dfm_res = _evaluate_dfm_coupling(complex_obj, d0_complex, edge_b2_mats)
        if isinstance(dfm_res, Err):
            return dfm_res
        dfm_cls, dfm_lp = dfm_res.value

    return Ok(
        PresheafLpCouplingReport(
            complex_link=link,
            cech_report=cech_res.value,
            overlap_receipt=overlap_res.value,
            hasse_lp_result=hasse_lp,
            overlap_lp_result=overlap_lp,
            lggr_regime=lggr_regime,
            dfm_classification=dfm_cls,
            dfm_lp_result=dfm_lp,
            diagonal_marginal_gap_l1=diag_gap,
            dual_certificates_verified=True,
        )
    )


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
    qp, _ = built.value
    return evaluate_presheaf_lp_coupling(s3, qp, min_dim=3, edge_b2_mats=edge_b2_mats)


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
    qp, _ = built.value
    return evaluate_presheaf_lp_coupling(s4, qp, min_dim=4, edge_b2_mats=edge_b2_mats)


__all__ = [
    "LggrRegime",
    "PresheafComplexLink",
    "PresheafLpCouplingReport",
    "build_simplicial_overlap_presheaf",
    "evaluate_presheaf_lp_coupling",
    "extract_simplicial_d0_and_overlap",
    "run_3d_s3_presheaf_lp_coupling",
    "run_4d_s4_presheaf_lp_coupling",
]
