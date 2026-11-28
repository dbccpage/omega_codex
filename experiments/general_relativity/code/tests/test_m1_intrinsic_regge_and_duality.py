"""Tests for M1-F1: Intrinsic edge-square 4D Lorentzian Regge & Cauchy sandwich."""

from __future__ import annotations

import itertools
import math
import re
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from gr_l1.application.solvers.degree2_dual_witness import Degree2DualCertifiedL1Solver
from gr_l1.domain.regge.cauchy_sandwich import (
    CauchySandwich4Complex,
    IntrinsicCauchySandwich4Complex,
    build_canonical_3simplex_sandwich,
)
from gr_l1.domain.regge.lorentzian_regge import (
    IntrinsicLorentzian4Complex,
    Lorentzian4Complex,
    build_canonical_lorentzian_4simplex,
    canonical_edge,
    cayley_menger_det,
    cayley_menger_matrix,
    classify_hinge_causal_character,
    classify_simplex_signature,
    compute_dihedral_invariant,
    exact_det,
    gram_sylvester_inertia,
    simplex_gram_matrix,
)
from gr_l1.domain.result import Err, Ok


def _coords_to_edge_squares(
    coords: dict[int, tuple[Fraction, ...]],
) -> dict[tuple[int, int], Fraction]:
    """Compute exact Minkowski (-,+,+,+) squared intervals from coordinate tuples."""
    verts = sorted(coords.keys())
    out: dict[tuple[int, int], Fraction] = {}
    for i, u in enumerate(verts):
        for v in verts[i + 1 :]:
            dx = tuple(coords[v][k] - coords[u][k] for k in range(len(coords[u])))
            s2 = -(dx[0] ** 2) + sum(dx[k] ** 2 for k in range(1, len(dx)))
            out[canonical_edge(u, v)] = s2
    return out


def _canon_lorentz_edge_squares() -> dict[tuple[int, int], Fraction]:
    """Orthogonal canonical (1,3) 4-simplex: v0=0, v1=e0, v2=e1, v3=e2, v4=e3."""
    coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        3: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        4: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    }
    return _coords_to_edge_squares(coords)


def _null_face_lorentz_edge_squares() -> dict[tuple[int, int], Fraction]:
    """Canonical Lorentzian 4-simplex with null edge (0,1) matching Lean canonNullFace4Simplex."""
    coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(1), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(1), Fraction(0), Fraction(1), Fraction(0)),
        3: (Fraction(1), Fraction(0), Fraction(0), Fraction(1)),
        4: (Fraction(2), Fraction(0), Fraction(0), Fraction(0)),
    }
    return _coords_to_edge_squares(coords)


def _three_sector_flat_star() -> tuple[dict[tuple[int, int], Fraction], list[tuple[int, ...]]]:
    """Three 4-simplices around spacelike triangle (0,1,2) with zero deficit.

    Normal plane coordinates (t, z): p1=(0,1), p2=(1,-1/2), p3=(-1,-1/2) give
    cosh^2(eta) = (25/9, 4/3, 4/3) and signed boost cancellation eta_23 - eta_12 - eta_31 = 0.
    """
    coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        3: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        4: (Fraction(1), Fraction(0), Fraction(0), Fraction(-1, 2)),
        5: (Fraction(-1), Fraction(0), Fraction(0), Fraction(-1, 2)),
    }
    four_simplices = [(0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (0, 1, 2, 3, 5)]
    edges: dict[tuple[int, int], Fraction] = {}
    for s in four_simplices:
        sub_coords = {v: coords[v] for v in s}
        edges.update(_coords_to_edge_squares(sub_coords))
    return edges, four_simplices


def _three_sector_curved_star() -> tuple[dict[tuple[int, int], Fraction], list[tuple[int, ...]]]:
    """Three (1,3) 4-simplices around (0,1,2) with genuine nonzero Regge curvature."""
    edges, four_simplices = _three_sector_flat_star()
    # Perturb edge (4, 5) from -4 to -27/8 so sector (0,1,2,4,5) has cosh^2 = 25/16 != 25/9
    # while preserving (1, 3, 0) signature (normal det = -81/256 < 0).
    edges[(4, 5)] = Fraction(-27, 8)
    return edges, four_simplices


def test_cm_gram_determinant_identity_d1_to_d4() -> None:
    """Verify Cayley-Menger determinant = (-1)^{d+1} 2^d det(Gram) for d=1..4."""
    coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(2), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(1), Fraction(2), Fraction(1), Fraction(0)),
        3: (Fraction(0), Fraction(1), Fraction(2), Fraction(1)),
        4: (Fraction(-1), Fraction(0), Fraction(1), Fraction(2)),
    }
    edges = _coords_to_edge_squares(coords)
    for d in range(1, 5):
        verts = tuple(range(d + 1))
        cm_res = cayley_menger_det(edges, verts)
        gram_res = simplex_gram_matrix(edges, verts)
        assert isinstance(cm_res, Ok)
        assert isinstance(gram_res, Ok)
        g_det = exact_det(gram_res.value)
        expected = ((-1) ** (d + 1)) * (2**d) * g_det
        assert cm_res.value == expected


def test_intrinsic_canonical_and_null_edge_simplex() -> None:
    """Construct canonical (1,3,0) and null-edge (1,3,0) complexes with zero R^{1,3} vertices."""
    c_res = Lorentzian4Complex.from_edge_squares(_canon_lorentz_edge_squares(), [(0, 1, 2, 3, 4)])
    assert isinstance(c_res, Ok)
    cplx = c_res.value
    assert cplx.vertices == {}
    assert cplx.num_vertices == 5
    assert cplx.num_four_simplices == 1
    assert cplx.euler_characteristic() == 1
    assert cplx.edge_squared_interval((0, 1)) == Fraction(-1)
    assert cplx.edge_squared_interval((0, 2)) == Fraction(1)

    n_res = IntrinsicLorentzian4Complex.from_edge_squares(
        _null_face_lorentz_edge_squares(),
        [(0, 1, 2, 3, 4)],
    )
    assert isinstance(n_res, Ok)
    n_cplx = n_res.value
    assert n_cplx.edge_squared_interval((0, 1)) == Fraction(0)
    assert n_cplx.is_null((0, 1))
    sig_res = classify_simplex_signature(n_cplx.edge_squares, (0, 1, 2, 3, 4))
    assert isinstance(sig_res, Ok)
    assert sig_res.value.inertia == (1, 3, 0)
    assert sig_res.value.is_lorentzian_1_3 is True
    assert sig_res.value.gram_determinant == Fraction(-4)
    assert sig_res.value.cm_determinant == Fraction(64)


def test_intrinsic_regge_negative_controls() -> None:
    """Reject float, bool, asymmetric keys, missing edges, Euclidean, (2,2), (3,1), degenerate."""
    base = _canon_lorentz_edge_squares()

    float_edges: dict[tuple[int, int], object] = dict(base)
    float_edges[(0, 1)] = -1.0
    assert isinstance(
        IntrinsicLorentzian4Complex.from_edge_squares(float_edges, [(0, 1, 2, 3, 4)]),  # type: ignore[arg-type]
        Err,
    )

    bool_edges: dict[tuple[int, int], object] = dict(base)
    bool_edges[(0, 1)] = True
    assert isinstance(
        IntrinsicLorentzian4Complex.from_edge_squares(bool_edges, [(0, 1, 2, 3, 4)]),  # type: ignore[arg-type]
        Err,
    )

    asym_edges = dict(base)
    asym_edges[(1, 0)] = Fraction(-2)
    res_asym = IntrinsicLorentzian4Complex.from_edge_squares(asym_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_asym, Err) and res_asym.refusal

    diag_edges = dict(base)
    diag_edges[(0, 0)] = Fraction(1)
    res_diag = IntrinsicLorentzian4Complex.from_edge_squares(diag_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_diag, Err) and res_diag.refusal

    missing_edges = {k: v for k, v in base.items() if k != (3, 4)}
    res_miss = IntrinsicLorentzian4Complex.from_edge_squares(missing_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_miss, Err) and res_miss.refusal

    # Euclidean unit 4-simplex (all s_e^2 = 1): inertia (0, 4, 0)
    euclid_edges = {canonical_edge(i, j): Fraction(1) for i in range(5) for j in range(i + 1, 5)}
    res_euclid = IntrinsicLorentzian4Complex.from_edge_squares(euclid_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_euclid, Err) and res_euclid.refusal

    # Ultrahyperbolic (2, 2, 0): diag(-1, -1, 1, 1)
    ultra_coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        3: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        4: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    }
    ultra_edges: dict[tuple[int, int], Fraction] = {}
    for i in range(5):
        for j in range(i + 1, 5):
            dx = tuple(ultra_coords[j][k] - ultra_coords[i][k] for k in range(4))
            ultra_edges[(i, j)] = -(dx[0] ** 2) - (dx[1] ** 2) + (dx[2] ** 2) + (dx[3] ** 2)
    res_ultra = IntrinsicLorentzian4Complex.from_edge_squares(ultra_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_ultra, Err) and res_ultra.refusal

    # Wrong-sign (3, 1, 0): negate canonical (1, 3, 0)
    wrong_sign_edges = {k: -v for k, v in base.items()}
    res_wrong = IntrinsicLorentzian4Complex.from_edge_squares(wrong_sign_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(res_wrong, Err) and res_wrong.refusal

    # Degenerate det(CM) = 0
    degen_edges = dict(base)
    degen_edges[(0, 4)] = Fraction(100)
    res_degen = classify_simplex_signature(degen_edges, (0, 1, 2, 3, 4))
    assert isinstance(res_degen, Ok)
    if res_degen.value.gram_determinant != 0:
        degen_coords = {
            0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
            1: (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            2: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
            3: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
            4: (Fraction(1), Fraction(1), Fraction(1), Fraction(0)),
        }
        res_zero = IntrinsicLorentzian4Complex.from_edge_squares(
            _coords_to_edge_squares(degen_coords),
            [(0, 1, 2, 3, 4)],
        )
        assert isinstance(res_zero, Err) and res_zero.refusal


def test_gram_sylvester_inertia_2x2_null_pivot() -> None:
    """Verify exact Sylvester inertia handles zero diagonals via 2x2 hyperbolic pivot."""
    null_pivot_gram = [
        [Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0)],
    ]
    assert gram_sylvester_inertia(null_pivot_gram) == (1, 1, 0)


def test_spacelike_and_timelike_hinge_holonomy_and_null_refusal() -> None:
    """Test flat star, curved star, timelike hinge cos^2+sin^2=1, and null hinge refusal."""
    flat_edges, flat_simps = _three_sector_flat_star()
    flat_res = IntrinsicLorentzian4Complex.from_edge_squares(flat_edges, flat_simps)
    assert isinstance(flat_res, Ok)
    flat_cplx = flat_res.value
    assert flat_cplx.is_interior_hinge((0, 1, 2))
    hol_flat = flat_cplx.hinge_boost_holonomy((0, 1, 2))
    assert isinstance(hol_flat, Ok)
    report = hol_flat.value
    assert report.hinge_causal_character == "spacelike"
    assert report.is_interior is True
    assert report.polynomial_flatness_residual == Fraction(0)
    assert report.is_flat_certified is True
    assert report.deficit_enclosure.contains(Fraction(0))
    cosh2_vals = sorted(s.metric_ratio_sq for s in report.sector_invariants)
    assert cosh2_vals == [Fraction(4, 3), Fraction(4, 3), Fraction(25, 9)]
    # 4/3 is non-square over Q, so polynomial_flatness_residual certifies flatness without a
    # rational boost matrix; also test a rational-boost 3-sector star.
    assert report.boost_matrix_2x2 is None

    # Rational-boost 3-sector star: closed chain p0=(0,1), p1=(3/4,5/4), p2=(-3/4,5/4).
    rat_coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        3: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        4: (Fraction(3, 4), Fraction(0), Fraction(0), Fraction(5, 4)),
        5: (Fraction(-3, 4), Fraction(0), Fraction(0), Fraction(5, 4)),
    }
    rat_simps = [(0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (0, 1, 2, 3, 5)]
    rat_edges: dict[tuple[int, int], Fraction] = {}
    for s in rat_simps:
        rat_edges.update(_coords_to_edge_squares({v: rat_coords[v] for v in s}))
    rat_res = IntrinsicLorentzian4Complex.from_edge_squares(rat_edges, rat_simps)
    assert isinstance(rat_res, Ok)
    rat_hol = rat_res.value.hinge_boost_holonomy((0, 1, 2))
    assert isinstance(rat_hol, Ok)
    assert rat_hol.value.boost_matrix_2x2 is not None
    ra, rb = rat_hol.value.boost_matrix_2x2[0][0], rat_hol.value.boost_matrix_2x2[0][1]
    assert ra * ra - rb * rb == Fraction(1)

    curved_edges, curved_simps = _three_sector_curved_star()
    curved_res = IntrinsicLorentzian4Complex.from_edge_squares(curved_edges, curved_simps)
    assert isinstance(curved_res, Ok)
    hol_curved = curved_res.value.hinge_boost_holonomy((0, 1, 2))
    assert isinstance(hol_curved, Ok)
    c_rep = hol_curved.value
    assert c_rep.polynomial_flatness_residual != Fraction(0)
    assert c_rep.is_flat_certified is False
    assert not c_rep.deficit_enclosure.contains(Fraction(0))
    assert c_rep.boost_matrix_2x2 is None

    # Timelike hinge (0,1,2) in canonical simplex: v0=0, v1=e0, v2=e1 -> (1, 1, 0)
    canon_res = IntrinsicLorentzian4Complex.from_edge_squares(
        _canon_lorentz_edge_squares(),
        [(0, 1, 2, 3, 4)],
    )
    assert isinstance(canon_res, Ok)
    tl_hinge = (0, 1, 2)
    assert classify_hinge_causal_character(canon_res.value.edge_squares, tl_hinge) == Ok("timelike")
    tl_inv = compute_dihedral_invariant(canon_res.value.edge_squares, (0, 1, 2, 3, 4), tl_hinge)
    assert isinstance(tl_inv, Ok)
    cos_v, sin_v = tl_inv.value.rational_rotation_pair
    assert cos_v * cos_v + sin_v * sin_v == Fraction(1)
    tl_hol = canon_res.value.hinge_boost_holonomy(tl_hinge)
    assert isinstance(tl_hol, Ok)
    assert tl_hol.value.hinge_causal_character == "timelike"
    tl_iv = tl_hol.value.holonomy_angle_enclosure
    tl_mid = (tl_iv.lo + tl_iv.hi) / 2
    assert abs(float(tl_mid) - math.pi / 2) < 1e-12

    # Null hinge refusal: v0=(0,0,0,0), v1=(1,1,0,0), v2=(1,1,1,0), v3=(2,0,0,0), v4=(0,0,0,1)
    null_h_coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(1), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(1), Fraction(1), Fraction(1), Fraction(0)),
        3: (Fraction(2), Fraction(0), Fraction(0), Fraction(0)),
        4: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    }
    null_h_res = IntrinsicLorentzian4Complex.from_edge_squares(
        _coords_to_edge_squares(null_h_coords),
        [(0, 1, 2, 3, 4)],
    )
    assert isinstance(null_h_res, Ok)
    assert classify_hinge_causal_character(null_h_res.value.edge_squares, (0, 1, 2)) == Ok("null")
    null_hol = null_h_res.value.hinge_boost_holonomy((0, 1, 2))
    assert isinstance(null_hol, Err) and null_hol.refusal


def test_intrinsic_subdivision_nilpotency_and_dual_l1_solver() -> None:
    """Coordinate-free stellar_subdivide & bisect_edge preserve chi, signatures, and duality."""
    res = Lorentzian4Complex.from_edge_squares(_canon_lorentz_edge_squares(), [(0, 1, 2, 3, 4)])
    assert isinstance(res, Ok)
    cplx = res.value
    assert cplx.verify_nilpotency(2) is True
    assert cplx.verify_nilpotency(3) is True
    chi0 = cplx.euler_characteristic()
    b0 = cplx.boundary_tetrahedra()

    new_v, daughters = cplx.stellar_subdivide(0)
    assert new_v == 5
    assert len(daughters) == 5
    assert cplx.euler_characteristic() == chi0
    assert cplx.boundary_tetrahedra() == b0
    assert cplx.verify_nilpotency(2) is True
    assert cplx.verify_nilpotency(3) is True
    for d in daughters:
        sig = classify_simplex_signature(cplx._intrinsic.edge_squares, d)  # type: ignore[union-attr]
        assert isinstance(sig, Ok) and sig.value.is_lorentzian_1_3

    mid_v = cplx.bisect_edge((0, 1))
    assert mid_v == 6
    assert cplx.euler_characteristic() == chi0
    assert cplx.verify_nilpotency(2) is True
    assert cplx.verify_nilpotency(3) is True
    for s in cplx.four_simplices:
        sig = classify_simplex_signature(cplx._intrinsic.edge_squares, s)  # type: ignore[union-attr]
        assert isinstance(sig, Ok) and sig.value.is_lorentzian_1_3

    # Exact integer boundary/coboundary matrices match floating DEC solver shape
    assert cplx._intrinsic is not None
    d1_bnd_exact = cplx._intrinsic.boundary_matrix_exact(2)
    assert len(d1_bnd_exact) == cplx.num_edges
    assert np.array_equal(np.asarray(d1_bnd_exact, dtype=float), cplx.boundary_matrix(2))
    d1_exact = cplx._intrinsic.coboundary_matrix_exact(1)
    d1_float = np.asarray(d1_exact, dtype=float)
    assert np.array_equal(d1_float, cplx.coboundary_matrix(1))
    omega = np.ones(cplx.num_triangles, dtype=float)
    sol = Degree2DualCertifiedL1Solver(tol=1e-9).solve(omega, d1_float)
    assert sol.duality_gap < 1e-8


def test_intrinsic_cauchy_sandwich_unit_tet_and_adversarial_rejections() -> None:
    """Verify unit regular tet (s_e=1, zero sqrt(3)), tilted lapse, and adversarial rejections."""
    spatial_tets = [(0, 1, 2, 3)]
    unit_spatial_edges = {
        canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)
    }
    sw_res = CauchySandwich4Complex.from_foliation_data(
        spatial_tets,
        unit_spatial_edges,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
    )
    assert isinstance(sw_res, Ok)
    sw = sw_res.value
    assert sw.spatial_vertices == {}
    assert sw.is_spacelike_slice() is True
    assert sw.has_timelike_tracks() is True
    assert sw.is_cauchy_foliation() is True
    assert sw.is_timelike_foliation() is True
    assert sw.num_four_simplices == 4
    assert sw.lorentzian_complex.edge_squared_interval((0, 4)) == Fraction(-4)

    # Tilted non-uniform lapse still valid (max |dlapse|*dt = 1/2 < 1 keeps top slice spacelike)
    tilted_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        spatial_tets,
        unit_spatial_edges,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(9, 4), 2: Fraction(2), 3: Fraction(5, 2)},
    )
    assert isinstance(tilted_res, Ok)
    assert tilted_res.value.is_cauchy_foliation() is True

    # Adversarial: all 6 spatial edges spacelike (s_e^2 > 0) yet 3-tet slice is (1, 2, 0)!
    # v0=(0,0,0,0), v1=(0,1,0,0), v2=(0,0,1,0), v3=(1/2, 1, 1, 0) -> all s^2 >= 3/4 > 0, det(G)<0!
    adv_coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        3: (Fraction(1, 2), Fraction(1), Fraction(1), Fraction(0)),
    }
    adv_spatial_edges = _coords_to_edge_squares(adv_coords)
    assert all(val > 0 for val in adv_spatial_edges.values())
    adv_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        spatial_tets,
        adv_spatial_edges,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
    )
    assert isinstance(adv_res, Err) and adv_res.refusal
    assert adv_res.error.code == "NON_SPACELIKE_SLICE"
    adv_unval = IntrinsicCauchySandwich4Complex.from_foliation_data(
        spatial_tets,
        adv_spatial_edges,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
        validate_signature=False,
    )
    assert isinstance(adv_unval, Ok)
    assert adv_unval.value.is_spacelike_slice(0) is False

    # Superluminal shift_sq >= lapse^2 rejected
    super_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        spatial_tets,
        unit_spatial_edges,
        dt=Fraction(1),
        lapse={0: Fraction(1), 1: Fraction(1), 2: Fraction(1), 3: Fraction(1)},
        shift_sq={0: Fraction(2)},
    )
    assert isinstance(super_res, Err) and super_res.refusal
    assert super_res.error.code == "NON_TIMELIKE_TRACK"

    # Ultrahyperbolic (2,2,0) prism simplex rejected via from_edge_squares
    good_edges = dict(sw_res.value.lorentzian_complex._intrinsic.edge_squares)  # type: ignore[union-attr]
    # Flip a spatial edge to break Lorentzian (1,3,0) prism signature
    bad_prism_edges = dict(good_edges)
    bad_prism_edges[(4, 5)] = Fraction(-10)
    bad_res = IntrinsicCauchySandwich4Complex.from_edge_squares(
        spatial_tets,
        bad_prism_edges,
        top_vertex_map={0: 4, 1: 5, 2: 6, 3: 7},
    )
    assert isinstance(bad_res, Err) and bad_res.refusal


def test_lean4_intrinsic_lorentzian_regge_source_hygiene() -> None:
    """Verify GR002/IntrinsicLorentzianRegge.lean has no forbidden imports or axioms."""
    lean_path = (
        Path(__file__).resolve().parents[2]
        / "lean4"
        / "GR002"
        / "IntrinsicLorentzianRegge.lean"
    )
    text = lean_path.read_text(encoding="utf-8")
    imports = [line.strip() for line in text.splitlines() if line.strip().startswith("import ")]
    assert imports == ["import GR002.ExactRat"]
    assert "Mathlib" not in text
    assert re.search(r"\bsorry\b", text) is None
    assert re.search(r"\badmit\b", text) is None
    assert "native_decide" not in text
    assert re.search(r"(?m)^\s*axiom\b", text) is None
    for theorem_name in (
        "ceTable_det_gram_eq",
        "ceTable_is_lorentzian",
        "ceTable_negated_is_13",
        "ceTable_negated_not_31",
        "allNullFrom0Table_is_lorentzian",
    ):
        assert f"theorem {theorem_name}" in text


def test_cetable_and_all_null_from_0_120_permutations() -> None:
    """Verify ceTable and all-null-from-0 (1,3,0) simplices across all 120 vertex permutations."""
    ce_edges = {
        (0, 1): Fraction(2),
        (0, 2): Fraction(2),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 2): Fraction(4),
        (1, 3): Fraction(5),
        (1, 4): Fraction(9),
        (2, 3): Fraction(1),
        (2, 4): Fraction(1),
        (3, 4): Fraction(0),
    }
    for perm in itertools.permutations(range(5)):
        sig_res = classify_simplex_signature(ce_edges, perm)
        assert isinstance(sig_res, Ok)
        assert sig_res.value.inertia == (1, 3, 0)
        assert sig_res.value.is_lorentzian_1_3 is True
        assert sig_res.value.gram_determinant == Fraction(-4)
        assert sig_res.value.cm_determinant == Fraction(64)

    cplx_res = IntrinsicLorentzian4Complex.from_edge_squares(ce_edges, [(0, 1, 2, 3, 4)])
    assert isinstance(cplx_res, Ok)

    # All 4 edges from vertex 0 null: v0=0, v1=(1,1,0,0), v2=(1,0,1,0), v3=(1,0,0,1), v4=(1,-1,0,0)
    all_null_edges = {
        (0, 1): Fraction(0),
        (0, 2): Fraction(0),
        (0, 3): Fraction(0),
        (0, 4): Fraction(0),
        (1, 2): Fraction(2),
        (1, 3): Fraction(2),
        (1, 4): Fraction(4),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }
    for perm in itertools.permutations(range(5)):
        sig_res = classify_simplex_signature(all_null_edges, perm)
        assert isinstance(sig_res, Ok)
        assert sig_res.value.inertia == (1, 3, 0)
        assert sig_res.value.is_lorentzian_1_3 is True


def test_hostile_non_sized_rop_refusals() -> None:
    """Hostile non-sized inputs must return Err(..., refusal=True) without uncaught TypeError."""
    base_edges = _canon_lorentz_edge_squares()
    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}

    bad_es_res = IntrinsicLorentzian4Complex.from_edge_squares(
        {123: 1},  # type: ignore[dict-item]
        [(0, 1, 2, 3, 4)],
    )
    assert isinstance(bad_es_res, Err) and bad_es_res.refusal

    bad_bytes_es = IntrinsicLorentzian4Complex.from_edge_squares(
        {b"01": 1},  # type: ignore[dict-item]
        [(0, 1, 2, 3, 4)],
    )
    assert isinstance(bad_bytes_es, Err) and bad_bytes_es.refusal

    bad_simp_res = IntrinsicLorentzian4Complex.from_edge_squares(
        base_edges,
        [123],  # type: ignore[list-item]
    )
    assert isinstance(bad_simp_res, Err) and bad_simp_res.refusal

    bad_tet_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        [123],  # type: ignore[list-item]
        unit_sp,
    )
    assert isinstance(bad_tet_res, Err) and bad_tet_res.refusal

    bad_pair_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        [(0, 1, 2, 3)],
        unit_sp,
        shift_pair_dots={123: 0},  # type: ignore[dict-item]
    )
    assert isinstance(bad_pair_res, Err) and bad_pair_res.refusal

    bad_cross_res = IntrinsicCauchySandwich4Complex.from_foliation_data(
        [(0, 1, 2, 3)],
        unit_sp,
        shift_cross_dots={123: 0},  # type: ignore[dict-item]
    )
    assert isinstance(bad_cross_res, Err) and bad_cross_res.refusal


def test_cauchy_foliation_negative_dt_lapse_shift_and_conflicting_pair_dots_rejected() -> None:
    """Reject dt=-1/lapse=-1, negative shift_sq, and conflicting (u,v)/(v,u) shift_pair_dots."""
    tets = [(0, 1, 2, 3)]
    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}

    neg_dt_lapse = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(-1),
        lapse={0: Fraction(-1), 1: Fraction(-1), 2: Fraction(-1), 3: Fraction(-1)},
    )
    assert isinstance(neg_dt_lapse, Err) and neg_dt_lapse.refusal
    assert neg_dt_lapse.error.code == "NON_TIMELIKE_TRACK"

    # Also verify unvalidated construction with negative dt & lapse fails is_cauchy_foliation()
    unval = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(-1),
        lapse={0: Fraction(-1), 1: Fraction(-1), 2: Fraction(-1), 3: Fraction(-1)},
        validate_signature=False,
    )
    assert isinstance(unval, Ok)
    assert unval.value.is_cauchy_foliation() is False

    neg_shift = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
        shift_sq={0: Fraction(-1)},
    )
    assert isinstance(neg_shift, Err) and neg_shift.refusal
    assert neg_shift.error.code == "NON_TIMELIKE_TRACK"

    conflict_pairs = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
        shift_pair_dots={(0, 1): Fraction(0), (1, 0): Fraction(1, 2)},
    )
    assert isinstance(conflict_pairs, Err) and conflict_pairs.refusal
    assert conflict_pairs.error.code == "ASYMMETRIC_SHIFT_PAIR_DOTS"

    # Agreeing symmetric keys remain accepted
    agree_pairs = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
        shift_sq={0: Fraction(1, 4), 1: Fraction(1, 4)},
        shift_pair_dots={(0, 1): Fraction(1, 8), (1, 0): Fraction(1, 8)},
    )
    assert isinstance(agree_pairs, Ok)


def test_four_sector_irrational_boost_flat_star_is_flat_certified_honest() -> None:
    """4-sector flat irrational-boost star: interval contains 0, is_flat_certified is False."""
    coords = {
        0: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        1: (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        2: (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        3: (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
        4: (Fraction(1), Fraction(0), Fraction(0), Fraction(1, 2)),
        5: (Fraction(1, 2), Fraction(0), Fraction(0), Fraction(-1)),
        6: (Fraction(-1), Fraction(0), Fraction(0), Fraction(-1, 2)),
    }
    simps = [
        (0, 1, 2, 3, 4),
        (0, 1, 2, 4, 5),
        (0, 1, 2, 5, 6),
        (0, 1, 2, 3, 6),
    ]
    edges: dict[tuple[int, int], Fraction] = {}
    for s in simps:
        edges.update(_coords_to_edge_squares({v: coords[v] for v in s}))
    res = IntrinsicLorentzian4Complex.from_edge_squares(edges, simps)
    assert isinstance(res, Ok)
    hol = res.value.hinge_boost_holonomy((0, 1, 2))
    assert isinstance(hol, Ok)
    rep = hol.value
    assert rep.boost_matrix_2x2 is None
    assert rep.polynomial_flatness_residual is None
    assert rep.holonomy_angle_enclosure.contains(Fraction(0)) is True
    assert rep.is_flat_certified is False


def _assert_all_public_edge_helpers_refuse(bad_edge_squares: object) -> None:
    """Assert every Result-returning edge-square helper refuses malformed input via Err."""
    simplex = (0, 1, 2, 3, 4)
    hinge = (0, 1, 2)
    results = [
        cayley_menger_matrix(bad_edge_squares, simplex),  # type: ignore[arg-type]
        cayley_menger_det(bad_edge_squares, simplex),  # type: ignore[arg-type]
        simplex_gram_matrix(bad_edge_squares, simplex),  # type: ignore[arg-type]
        classify_simplex_signature(bad_edge_squares, simplex),  # type: ignore[arg-type]
        classify_hinge_causal_character(bad_edge_squares, hinge),  # type: ignore[arg-type]
        compute_dihedral_invariant(bad_edge_squares, simplex, hinge),  # type: ignore[arg-type]
    ]
    for res in results:
        assert isinstance(res, Err) and res.refusal


def test_public_edge_square_helpers_refuse_malformed_asymmetric_and_nonzero_diag() -> None:
    """All public Result-returning helpers refuse non-mappings, bad scalars, asymmetry, diag!=0."""
    base = _canon_lorentz_edge_squares()
    non_mappings: list[object] = [
        123,
        "abc",
        b"01",
        {1, 2},
        None,
        1.5,
        True,
        np.bool_(True),
        np.float64(1.0),
        Decimal("1.0"),
        1 + 2j,
    ]
    for bad in non_mappings:
        _assert_all_public_edge_helpers_refuse(bad)

    bad_scalars: list[object] = [
        np.float64(1.0),
        1.5,
        True,
        np.bool_(True),
        Decimal("1.0"),
        1 + 2j,
        "abc",
        b"01",
        None,
    ]
    for scalar in bad_scalars:
        mutated: dict[tuple[int, int], object] = dict(base)
        mutated[(0, 1)] = scalar
        _assert_all_public_edge_helpers_refuse(mutated)

    asym = dict(base)
    asym[(1, 0)] = Fraction(-99)
    _assert_all_public_edge_helpers_refuse(asym)

    nonzero_diag = dict(base)
    nonzero_diag[(0, 0)] = Fraction(5)
    _assert_all_public_edge_helpers_refuse(nonzero_diag)


def test_cauchy_foliation_rejects_non_int_and_unknown_vertex_keys() -> None:
    """_coerce_vertex_scalars validates all keys and values in lapse and shift_sq."""
    tets = [(0, 1, 2, 3)]
    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}

    bad_cases = [
        {"lapse": {"a": 1}},
        {"lapse": {True: 1}},
        {"lapse": {0: 2, 1: 2, 2: 2, 3: 2, 999: "bad"}},
        {"lapse": {0: 2, 1: 2, 2: 2, 3: 2, 999: 1}},
        {"shift_sq": {"a": 1}},
        {"shift_sq": {0: 0, 999: "bad"}},
    ]
    for kwargs in bad_cases:
        res = IntrinsicCauchySandwich4Complex.from_foliation_data(
            tets,
            unit_sp,
            **kwargs,  # type: ignore[arg-type]
        )
        assert isinstance(res, Err) and res.refusal


def test_precision_bits_validation_and_intrinsic_variation_guard() -> None:
    """Validate precision_bits on holonomy/deficit and guard coordinate-only variations."""
    flat_edges, flat_simps = _three_sector_flat_star()
    icplx = IntrinsicLorentzian4Complex.from_edge_squares(flat_edges, flat_simps).value
    lcplx = Lorentzian4Complex.from_edge_squares(flat_edges, flat_simps).value

    bad_bits: list[object] = ["bad", 0, -1, True, False, np.bool_(True), 1.5, None]
    for bits in bad_bits:
        for obj in (icplx, lcplx):
            hol_res = obj.hinge_boost_holonomy((0, 1, 2), precision_bits=bits)  # type: ignore[arg-type]
            assert isinstance(hol_res, Err) and hol_res.refusal
            assert hol_res.error.code == "INVALID_PRECISION_BITS"
            def_res = obj.deficit_angle((0, 1, 2), precision_bits=bits)  # type: ignore[arg-type]
            assert isinstance(def_res, Err) and def_res.refusal
            assert def_res.error.code == "INVALID_PRECISION_BITS"

    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}
    sw_res = CauchySandwich4Complex.from_foliation_data(
        [(0, 1, 2, 3)],
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
    )
    assert isinstance(sw_res, Ok)
    with pytest.raises(NotImplementedError):
        sw_res.value.compute_gauge_1cochain_from_variation({0: 0.1}, {})
    with pytest.raises(NotImplementedError):
        sw_res.value.apply_lapse_shift_variation({0: 0.1}, {})


def test_intrinsic_boundary_coboundary_2d_shape_parity() -> None:
    """Intrinsic complexes preserve 2D boundary and coboundary matrix shapes."""
    lc = Lorentzian4Complex.from_edge_squares(
        _canon_lorentz_edge_squares(),
        [(0, 1, 2, 3, 4)],
    ).value
    coord_lc = build_canonical_lorentzian_4simplex()
    assert lc.boundary_matrix(0).shape == (0, 5)
    assert lc.boundary_matrix(0).shape == coord_lc.boundary_matrix(0).shape
    assert lc.coboundary_matrix(0).shape == (lc.num_edges, lc.num_vertices)
    assert lc.coboundary_matrix(0).shape == coord_lc.coboundary_matrix(0).shape
    assert lc.coboundary_matrix(4).shape == (0, lc.num_four_simplices)
    assert lc.coboundary_matrix(4).shape == coord_lc.coboundary_matrix(4).shape

    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}
    sw = CauchySandwich4Complex.from_foliation_data(
        [(0, 1, 2, 3)],
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
    ).value
    coord_sw = build_canonical_3simplex_sandwich()
    assert sw.boundary_matrix(0).shape == (0, 8)
    assert sw.boundary_matrix(0).shape == coord_sw.boundary_matrix(0).shape
    assert sw.coboundary_matrix(0).shape == (sw.num_edges, sw.num_vertices)
    assert sw.coboundary_matrix(4).shape == (0, sw.num_four_simplices)


def test_top_vertex_map_and_pair_dots_validation() -> None:
    """Reject bool/float keys in top_vertex_map and unknown/self pairs in pair dots."""
    tets = [(0, 1, 2, 3)]
    unit_sp = {canonical_edge(i, j): Fraction(1) for i in range(4) for j in range(i + 1, 4)}
    good_sw = IntrinsicCauchySandwich4Complex.from_foliation_data(
        tets,
        unit_sp,
        dt=Fraction(1),
        lapse={0: Fraction(2), 1: Fraction(2), 2: Fraction(2), 3: Fraction(2)},
    ).value
    good_edges = good_sw.edge_squares

    bad_maps: list[dict[object, int]] = [
        {False: 4, 1: 5, 2: 6, 3: 7},
        {True: 4, 0: 5, 2: 6, 3: 7},
        {0.0: 4, 1: 5, 2: 6, 3: 7},
    ]
    for bad_map in bad_maps:
        for cls_type in (IntrinsicCauchySandwich4Complex, CauchySandwich4Complex):
            r_fol = cls_type.from_foliation_data(
                tets,
                unit_sp,
                top_vertex_map=bad_map,  # type: ignore[arg-type]
            )
            assert isinstance(r_fol, Err) and r_fol.refusal
            assert r_fol.error.code == "INVALID_VERTEX_KEY"

            r_es = cls_type.from_edge_squares(
                tets,
                good_edges,
                top_vertex_map=bad_map,  # type: ignore[arg-type]
            )
            assert isinstance(r_es, Err) and r_es.refusal
            assert r_es.error.code == "INVALID_VERTEX_KEY"

    for field_name in ("shift_cross_dots", "shift_pair_dots"):
        r_unknown = IntrinsicCauchySandwich4Complex.from_foliation_data(
            tets,
            unit_sp,
            **{field_name: {(0, 999): Fraction(1)}},  # type: ignore[arg-type]
        )
        assert isinstance(r_unknown, Err) and r_unknown.refusal
        assert r_unknown.error.code == "UNKNOWN_VERTEX"

        r_self = IntrinsicCauchySandwich4Complex.from_foliation_data(
            tets,
            unit_sp,
            **{field_name: {(0, 0): Fraction(1)}},  # type: ignore[arg-type]
        )
        assert isinstance(r_self, Err) and r_self.refusal
        assert r_self.error.code == "SELF_PAIR_DOT"


def test_subdivision_input_validation_intrinsic_and_wrapper() -> None:
    """Reject malformed edges and bool/out-of-range simplex indices cleanly."""
    es = _canon_lorentz_edge_squares()
    ic = IntrinsicLorentzian4Complex.from_edge_squares(es, [(0, 1, 2, 3, 4)]).value
    lc = Lorentzian4Complex.from_edge_squares(es, [(0, 1, 2, 3, 4)]).value

    bad_bool_res = ic.stellar_subdivide(True)
    assert isinstance(bad_bool_res, Err) and bad_bool_res.refusal
    assert bad_bool_res.error.code == "INVALID_SIMPLEX_INDEX"

    bad_oor_res = ic.stellar_subdivide(99)
    assert isinstance(bad_oor_res, Err) and bad_oor_res.refusal
    assert bad_oor_res.error.code == "SIMPLEX_INDEX_OUT_OF_RANGE"

    for bad_edge in ((0, 1, 2), (True, 1)):
        bad_edge_res = ic.bisect_edge(bad_edge)  # type: ignore[arg-type]
        assert isinstance(bad_edge_res, Err) and bad_edge_res.refusal
        assert bad_edge_res.error.code == "INVALID_EDGE"

    missing_edge_res = ic.bisect_edge((0, 99))
    assert isinstance(missing_edge_res, Err) and missing_edge_res.refusal
    assert missing_edge_res.error.code == "EDGE_NOT_IN_COMPLEX"

    with pytest.raises(ValueError):
        lc.stellar_subdivide(True)
    with pytest.raises(IndexError):
        lc.stellar_subdivide(99)
    with pytest.raises(ValueError):
        lc.bisect_edge((0, 1, 2))  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lc.bisect_edge((True, 1))
    with pytest.raises(ValueError):
        lc.bisect_edge((0, 99))

    ok_sub = ic.stellar_subdivide(0)
    assert isinstance(ok_sub, Ok) and ok_sub.value[0] == 5
    ok_bis = ic.bisect_edge((0, 1))
    assert isinstance(ok_bis, Ok) and ok_bis.value == 6
