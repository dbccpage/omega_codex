"""Targeted verification tests for DefaultCochainScoringAdapter connected to RustSymbolGameHost FFI.

Verifies exact rational arithmetic parity against omega_engine/crates_rs/omega_functional:
1. Exact simplicial boundary law verification (d o d = 0) via native Rust host.
2. Exact rational Phi1 primal-dual certificate verification via native Rust host.
3. Negative controls and typed refusals (DUAL_NOT_ANNIHILATING, DUAL_NOT_BOUNDED, OBJECTIVES_DIFFER).
4. Exact rational Gamma2 closure defect parity matching omega_functional::gamma2::Gamma2Functional::try_compute_raw.
5. End-to-end obstruction identification with native FFI seam injection.

These tests need the native host binary (``OMEGA_SYMBOL_GAME_HOST`` or a local
build); without it they fail rather than skip.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_pfp.ffi import get_default_host
from omega_engine_woland.domain.evidence import MeasurementStatus
from omega_engine_woland.domain.network import Network
from omega_engine_woland.infrastructure import cochain_adapter as cochain_adapter_module
from omega_engine_woland.infrastructure.cochain_adapter import (
    DefaultCochainScoringAdapter,
    build_exact_face_boundary,
    build_exact_incidence,
    to_canonical_rational_str,
)


def _make_triangle_network() -> Network:
    """Standard 2-simplex with 3 vertices, 3 oriented edges, and 1 oriented face.

    Vertices: 0, 1, 2
    Edges: (0, 1), (1, 2), (0, 2)
    Face: (0, 1, 2)
    Boundary of (0, 1, 2) = (0, 1) + (1, 2) - (0, 2)
    """
    return Network(
        nodes=[0, 1, 2],
        edges=[(0, 1), (1, 2), (0, 2)],
        faces=[(0, 1, 2)],
    )


def _make_two_triangle_network() -> Network:
    """Triangulated quad (square) with 4 vertices, 5 edges, and 2 faces.

    Vertices: 0, 1, 2, 3
    Edges: (0, 1), (1, 2), (2, 3), (3, 0), (0, 2) [diagonal]
    Faces: (0, 1, 2), (0, 2, 3)
    """
    return Network(
        nodes=[0, 1, 2, 3],
        edges=[(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)],
        faces=[(0, 1, 2), (0, 2, 3)],
    )


def test_to_canonical_rational_str_spec():
    """Verify wire canonical rational format (no trailing /1 for unit denominators)."""
    assert to_canonical_rational_str(1) == "1"
    assert to_canonical_rational_str(-5) == "-5"
    assert to_canonical_rational_str(0) == "0"
    assert to_canonical_rational_str("3/4") == "3/4"
    assert to_canonical_rational_str(Fraction(7, 2)) == "7/2"
    assert to_canonical_rational_str(Fraction(-3, 1)) == "-3"
    assert to_canonical_rational_str(Fraction(0, 1)) == "0"
    # Floats and bools are refused, never rounded through limit_denominator.
    for inexact in (0.1, 1.0, float("nan"), True):
        with pytest.raises(TypeError):
            to_canonical_rational_str(inexact)


def test_build_exact_incidence_structure():
    """Verify exact wire incidence matrix d0."""
    net = _make_triangle_network()
    d0, node_idx = build_exact_incidence(net)
    assert len(d0) == 3  # 3 edges
    assert len(d0[0]) == 3  # 3 vertices
    assert node_idx == {0: 0, 1: 1, 2: 2}
    # Edge (0, 1): -1 at 0, +1 at 1, 0 at 2
    assert d0[0] == ["-1", "1", "0"]
    # Edge (1, 2): 0 at 0, -1 at 1, +1 at 2
    assert d0[1] == ["0", "-1", "1"]
    # Edge (0, 2): -1 at 0, 0 at 1, +1 at 2
    assert d0[2] == ["-1", "0", "1"]


def test_build_exact_face_boundary_structure():
    """Verify exact wire face boundary matrix d1."""
    net = _make_triangle_network()
    d1, edge_idx = build_exact_face_boundary(net)
    assert len(d1) == 1  # 1 face
    assert len(d1[0]) == 3  # 3 edges
    # Face (0, 1, 2) boundary: e(0,1) + e(1,2) - e(0,2)
    assert d1[0] == ["1", "1", "-1"]


def test_simplicial_boundary_law_via_native_rust_host():
    """Verify d o d = 0 for simplicial complexes through RustSymbolGameHost."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)

    # 1. Triangle 2-simplex
    net = _make_triangle_network()
    res = adapter.verify_simplicial_boundary_law(net)
    assert res.is_ok
    data = res.unwrap()
    assert data["result"]["boundary_law_verified"] is True
    assert data["result"]["euler_characteristic"] == 1  # 3 - 3 + 1 = 1

    # 2. Two triangles triangulated quad
    net2 = _make_two_triangle_network()
    res2 = adapter.verify_simplicial_boundary_law(net2)
    assert res2.is_ok
    assert res2.unwrap()["result"]["boundary_law_verified"] is True


def test_exact_phi1_certificate_verification_parity():
    """Verify exact rational Phi1 certificate acceptance through RustSymbolGameHost.

    Matches omega_functional::phi1::Phi1Functional::verify_exact_certificate.
    """
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    # Initial cochain omega = [1, 0, 0] on edges [(0,1), (1,2), (0,2)]
    # With d0 = [[-1, 1, 0], [0, -1, 1], [-1, 0, 1]]
    # Primal alpha = [0, 0, 0] -> residual r = [1, 0, 0], ||r||_1 = 1
    # Dual witness y = [1, 1, -1] -> d0^T y = [0, 0, 0], ||y||_inf = 1 <= 1
    # Dual value <y, omega> = 1*1 + 1*0 + (-1)*0 = 1 == ||r||_1.
    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    alpha = [0, 0, 0]
    dual_witness = [1, 1, -1]

    outcome = adapter.verify_exact_phi1_certificate(net, initial_cochain, alpha, dual_witness)
    assert outcome.is_ok
    payload = outcome.unwrap()
    assert payload["action"] == "verify_l1_certificate"
    assert payload["result"]["accepted"] is True
    cert = payload["result"]["certificate"]
    assert cert["dual_value"] == "1"
    assert cert["residual"]["l1"] == "1"
    assert cert["residual"]["vector"] == ["1", "0", "0"]


def test_exact_phi1_refusal_non_annihilating_dual():
    """Verify DUAL_NOT_ANNIHILATING refusal when dual witness violates d0^T y = 0."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    alpha = [0, 0, 0]
    # Invalid dual witness that does NOT annihilate d0
    dual_witness = [1, 0, 0]

    outcome = adapter.verify_exact_phi1_certificate(net, initial_cochain, alpha, dual_witness)
    assert outcome.is_ok
    payload = outcome.unwrap()
    assert payload["result"]["accepted"] is False
    refusal = payload["result"]["refusal"]
    assert refusal["code"] == "DUAL_NOT_ANNIHILATING"
    assert refusal["residual"] == ["-1", "1", "0"]


def test_exact_phi1_refusal_unbounded_dual():
    """Verify DUAL_NOT_BOUNDED refusal when dual witness violates ||y||_inf <= 1."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    alpha = [0, 0, 0]
    # Dual vector that annihilates d0 but has norm 2 > 1
    dual_witness = [2, 2, -2]

    outcome = adapter.verify_exact_phi1_certificate(net, initial_cochain, alpha, dual_witness)
    assert outcome.is_ok
    payload = outcome.unwrap()
    assert payload["result"]["accepted"] is False
    refusal = payload["result"]["refusal"]
    assert refusal["code"] == "DUAL_NOT_BOUNDED"
    assert refusal["max_abs"] == "2"


def test_exact_phi1_refusal_suboptimal_objectives_differ():
    """Verify OBJECTIVES_DIFFER refusal when primal and dual objectives do not match."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    alpha = [0, 0, 0]
    # Feasible dual vector with norm 1/2 <= 1, giving dual value 1/2 != primal L1 (1)
    dual_witness = ["1/2", "1/2", "-1/2"]

    outcome = adapter.verify_exact_phi1_certificate(net, initial_cochain, alpha, dual_witness)
    assert outcome.is_ok
    payload = outcome.unwrap()
    assert payload["result"]["accepted"] is False
    refusal = payload["result"]["refusal"]
    assert refusal["code"] == "OBJECTIVES_DIFFER"
    assert refusal["dual_value"] == "1/2"
    assert refusal["primal_l1"] == "1"


def test_exact_gamma2_defect_parity():
    """Verify exact rational Gamma2 calculation matches omega_functional::gamma2::Gamma2Functional::try_compute_raw.

    In omega_functional, Gamma2([h]) = ||d1 h||_1 over exact BigRational values.
    """
    adapter = DefaultCochainScoringAdapter()
    net = _make_triangle_network()

    # Case 1: Closed cochain (flux around face is 0)
    # Face boundary is (0,1) + (1,2) - (0,2). If h = [1, 1, 2], flux = 1 + 1 - 2 = 0
    closed_cochain = {(0, 1): 1, (1, 2): 1, (0, 2): 2}
    g2_closed = adapter.compute_exact_gamma2(net, closed_cochain)
    assert g2_closed == Fraction(0, 1)

    # Case 2: Non-closed cochain h = [1, 0, 0], flux = 1 + 0 - 0 = 1, Gamma2 = |1| = 1
    open_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    g2_open = adapter.compute_exact_gamma2(net, open_cochain)
    assert g2_open == Fraction(1, 1)

    # Case 3: Rational fractional cochain h = [2/3, 1/3, -1/6]
    # flux = 2/3 + 1/3 - (-1/6) = 1 + 1/6 = 7/6
    frac_cochain = {(0, 1): "2/3", (1, 2): "1/3", (0, 2): "-1/6"}
    g2_frac = adapter.compute_exact_gamma2(net, frac_cochain)
    assert g2_frac == Fraction(7, 6)

    # Case 4: Two-triangle network
    net2 = _make_two_triangle_network()
    # Edges: (0, 1), (1, 2), (2, 3), (3, 0), (0, 2)
    # Face 1: (0, 1, 2) -> (0,1) + (1,2) - (0,2)
    # Face 2: (0, 2, 3) -> (0,2) + (2,3) - (0,3) = (0,2) + (2,3) + (3,0)
    cochain2 = {(0, 1): 1, (1, 2): 0, (2, 3): 1, (3, 0): 0, (0, 2): 0}
    # Face 1 flux: 1 + 0 - 0 = 1 -> |1| = 1
    # Face 2 flux: 0 + 1 + 0 = 1 -> |1| = 1
    # Total Gamma2 = 1 + 1 = 2
    g2_net2 = adapter.compute_exact_gamma2(net2, cochain2)
    assert g2_net2 == Fraction(2, 1)


def test_identify_obstructions_with_native_host():
    """Verify identify_obstructions integration with RustSymbolGameHost."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    result = adapter.identify_obstructions(net, initial_cochain)
    assert result.is_ok
    measurement = result.unwrap()

    assert measurement.status is MeasurementStatus.MEASURED
    assert measurement.certificate_verified is True
    assert measurement.phi1 == Fraction(1)
    assert measurement.gamma2 == Fraction(1)
    assert measurement.defect_count > 0
    assert measurement.backend == "rust_exact_omega_solvers"


def test_solve_exact_l1_primal_dual_via_rust_solvers():
    """Verify solve_exact_l1_primal_dual solves exact alpha and dual witness y over Q."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    # Initial cochain [1, 0, 0] on triangle edges [(0,1), (1,2), (0,2)]
    initial_cochain = {(0, 1): 1, (1, 2): 0, (0, 2): 0}
    res = adapter.solve_exact_l1_primal_dual(net, initial_cochain)
    assert res.is_ok
    data = res.unwrap()

    assert data["alpha"] == ["0", "0", "0"]
    assert data["residual"] == ["1", "0", "0"]
    assert data["dual_witness"] == ["1", "1", "-1"]
    assert data["phi1"] == "1"
    assert data["certificate_verified"] is True
    assert "node_index" in data
    assert "edge_index" in data


def test_propose_gauge_exact_rational_maps():
    """Verify propose_gauge returns exact rational dictionaries for alpha and y."""
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()

    initial_cochain = {(0, 1): "3/2", (1, 2): 0, (0, 2): 0}
    res = adapter.propose_gauge(net, initial_cochain)
    assert res.is_ok
    alpha_map, dual_map, exact_phi1 = res.unwrap()

    # Alpha 0-cochain on nodes 0, 1, 2
    assert set(alpha_map.keys()) == {0, 1, 2}
    for val in alpha_map.values():
        assert isinstance(val, Fraction)

    # Dual witness 1-cochain on edges
    assert set(dual_map.keys()) == {(0, 1), (1, 2), (0, 2)}
    for val in dual_map.values():
        assert isinstance(val, Fraction)
        assert abs(val) <= 1  # ||y||_inf <= 1

    # Exact Phi1 optimal value
    assert exact_phi1 == Fraction(3, 2)

    # Verify dual witness annihilates d0: d0^T y = 0 at every vertex
    # Vertex 0: -e(0,1) - e(0,2)
    assert -dual_map[(0, 1)] - dual_map[(0, 2)] == Fraction(0)
    # Vertex 1: +e(0,1) - e(1,2)
    assert dual_map[(0, 1)] - dual_map[(1, 2)] == Fraction(0)
    # Vertex 2: +e(1,2) + e(0,2)
    assert dual_map[(1, 2)] + dual_map[(0, 2)] == Fraction(0)


def test_the_adapter_has_no_floating_point_fallback_solver():
    """Counterexample: without a host the adapter used scipy linprog and reported floats."""
    source = Path(cochain_adapter_module.__file__).read_text(encoding="utf-8")
    imported = {
        alias.name if isinstance(node, ast.Import) else (node.module or "")
        for node in ast.walk(ast.parse(source))
        if isinstance(node, (ast.Import, ast.ImportFrom))
        for alias in getattr(node, "names", [])
    }
    assert not any(name.startswith("scipy") for name in imported)
    assert "linprog" not in source


def test_identify_obstructions_with_native_host_rejects_float_cochains():
    host = get_default_host()
    adapter = DefaultCochainScoringAdapter(host=host)
    net = _make_triangle_network()
    measurement = adapter.identify_obstructions(net, {(0, 1): 2.0, (1, 2): 1, (0, 2): 0}).unwrap()
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert "INEXACT_COCHAIN_VALUE" in measurement.reason


def test_identify_obstructions_without_host_is_not_measured(monkeypatch):
    """No host: NOT_MEASURED with the reason, never a Python-side substitute."""
    adapter = DefaultCochainScoringAdapter(host=None)
    monkeypatch.setattr(adapter, "get_host", lambda: None)
    net = _make_triangle_network()

    res = adapter.identify_obstructions(net, {(0, 1): 1, (1, 2): 0, (0, 2): 0})
    assert res.is_ok
    measurement = res.unwrap()
    assert measurement.status is MeasurementStatus.NOT_MEASURED
    assert measurement.phi1 is None and measurement.gamma2 is None
    assert measurement.reason.startswith("NATIVE_HOST_UNAVAILABLE")


def _make_4d_regge_spacetime_network() -> Network:
    """Standard 4-simplex with 5 vertices, 10 edges, 10 faces, 5 tetrahedra, 1 4-simplex.

    Vertices: 0, 1, 2, 3, 4
    Edges: all 10 pairs (i, j) with i < j
    Faces: all 10 triples (i, j, k) with i < j < k
    Tetrahedra: all 5 4-tuples (i, j, k, l) with i < j < k < l
    4-simplex: (0, 1, 2, 3, 4)
    """
    nodes = [0, 1, 2, 3, 4]
    edges = [
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 2), (1, 3), (1, 4),
        (2, 3), (2, 4),
        (3, 4),
    ]
    faces = [
        (0, 1, 2), (0, 1, 3), (0, 1, 4),
        (0, 2, 3), (0, 2, 4), (0, 3, 4),
        (1, 2, 3), (1, 2, 4), (1, 3, 4),
        (2, 3, 4),
    ]
    tetrahedra = [
        (0, 1, 2, 3),
        (0, 1, 2, 4),
        (0, 1, 3, 4),
        (0, 2, 3, 4),
        (1, 2, 3, 4),
    ]
    four_simplices = [
        (0, 1, 2, 3, 4),
    ]
    return Network(
        nodes=nodes,
        edges=edges,
        faces=faces,
        tetrahedra=tetrahedra,
        four_simplices=four_simplices,
    )


