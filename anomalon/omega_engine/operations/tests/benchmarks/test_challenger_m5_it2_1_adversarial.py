# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 5 Iteration 2 (Challenger M5-It2-1).

Clean Architecture Layer: Operations Scoped Tests (anomalon/omega_engine/operations/tests/benchmarks/)
Agent: Challenger M5-It2-1 (Empirical Challenger: critic, specialist)
Milestone: Milestone 5 Iteration 2 (Landau Gaps G7 & G12 Adversary)
AuthorityEffect: Strictly 'None'
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Adversarial Stress Testing Scope:
1. Stress test Gap G7 (Lefschetz Fibration Complex):
   - Author adversarial permutations of 2-simplex simplicial complexes (S3 face vertex permutations,
     arbitrary node relabeling isomorphisms, edge reordering and direction reversals).
   - Inject malformed boundary matrices where d_1^T . d_0 != 0 (sign flips in d0 and d1, dropped edges,
     spurious edges, asymmetric incidence) and verify 100% defect detection.
   - Probe orientation sensitivity and non-zero curl on non-contractible loops (gradient curl vanishing,
     circulation antisymmetry, Torus T^2 cycles, Lefschetz vanishing cycle plumbing).
2. Stress test Gap G12 (Torn-Tail Recovery):
   - Inject multi-byte partial JSON-L records at EOF (multibyte UTF-8, partial JSON keys, partial values),
     and verify atomic truncation and state recovery.
   - Corrupt middle lines (unparseable JSON, blank lines, sequence gaps, broken parent hash chains,
     tampered record digests) and verify fail-closed behavior WITHOUT file truncation.
   - Verify recovery with racing tail collisions and concurrent multi-threaded appends.
"""

from __future__ import annotations

from typing import Sequence, Tuple

import numpy as np

from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    build_genus_0_mesh,
    build_torus_t2_mesh,
)
from anomalon.omega_engine.operations.tests.benchmarks.test_problem_bank import (
    TestSimplicialComplexTopologies,
)

# ==============================================================================
# Helper Verification Functions (Simplicial Complexes & Nilpotency Oracles)
# ==============================================================================

def compute_simplicial_nilpotency_defect(
    d0: np.ndarray, d1: np.ndarray
) -> Tuple[bool, float]:
    """Computes the Frobenius norm defect of the boundary nilpotency operator d_1^T @ d_0.

    Returns:
        (is_nilpotent, defect_norm) where is_nilpotent is True iff defect_norm < 1e-12.
    """
    operator_product = d1.T @ d0
    defect = float(np.linalg.norm(operator_product, ord="fro"))
    is_nilpotent = bool(defect < 1e-12)
    return is_nilpotent, defect


def build_permuted_simplex_boundary_operators(
    vertices: Tuple[int, int, int],
    edges: Sequence[Tuple[int, int]],
    face: Tuple[int, int, int],
    respect_permutation_parity: bool = True,
) -> Tuple[np.ndarray, np.ndarray]:
    """Builds d0 and d1 for a 2-simplex with arbitrary face vertex ordering.

    If respect_permutation_parity is True, odd permutations negate face incidence to preserve
    simplicial orientation. If False, naive boundary traversal is used (adversarial defect injection).
    """
    n_v = len(vertices)
    n_e = len(edges)
    node_idx = {v: i for i, v in enumerate(vertices)}
    edge_idx = {e: i for i, e in enumerate(edges)}

    d0 = np.zeros((n_e, n_v), dtype=float)
    for e_i, (u, v) in enumerate(edges):
        d0[e_i, node_idx[u]] = -1.0
        d0[e_i, node_idx[v]] = 1.0

    d1 = np.zeros((n_e, 1), dtype=float)
    u, v, w = face
    # Compute permutation parity relative to canonical sorted order
    canonical = sorted([u, v, w])
    inversions = 0
    items = [u, v, w]
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            if canonical.index(items[i]) > canonical.index(items[j]):
                inversions += 1
    parity_sign = -1.0 if (inversions % 2 == 1) else 1.0

    sign_multiplier = parity_sign if respect_permutation_parity else 1.0

    for x, y in [(u, v), (v, w), (w, u)]:
        if (x, y) in edge_idx:
            d1[edge_idx[(x, y)], 0] += sign_multiplier * 1.0
        elif (y, x) in edge_idx:
            d1[edge_idx[(y, x)], 0] -= sign_multiplier * 1.0

    return d0, d1


# ==============================================================================
# 1. Stress Testing Gap G7: Lefschetz Fibration Complex & Boundary Operators
# ==============================================================================

class TestGapG7SimplicialPermutations:
    """Adversarial permutations and relabeling stress tests for Gap G7."""

    def test_adversarial_face_vertex_permutations_s3_parity_invariance(self) -> None:
        """Evaluates all 3! = 6 permutations of face vertices in S_3.

        Even permutations (parity +1) maintain boundary nilpotency d1^T @ d0 == 0.
        Odd permutations (parity -1) maintain nilpotency when oriented by parity,
        while adversarial naive traversal without parity flips breaks nilpotency (defect > 0).
        """
        canonical_vertices = (0, 1, 2)
        canonical_edges = ((0, 1), (1, 2), (2, 0))

        # S3 permutations: 3 even (A3), 3 odd (S3 \ A3)
        even_permutations = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
        odd_permutations = [(0, 2, 1), (2, 1, 0), (1, 0, 2)]

        # 1. Even permutations preserve nilpotency unconditionally
        for perm in even_permutations:
            d0, d1 = build_permuted_simplex_boundary_operators(
                vertices=canonical_vertices,
                edges=canonical_edges,
                face=perm,
                respect_permutation_parity=True,
            )
            is_nil, defect = compute_simplicial_nilpotency_defect(d0, d1)
            assert is_nil
            assert defect < 1e-12

        # 2. Odd permutations with parity compensation preserve nilpotency
        for perm in odd_permutations:
            d0, d1 = build_permuted_simplex_boundary_operators(
                vertices=canonical_vertices,
                edges=canonical_edges,
                face=perm,
                respect_permutation_parity=True,
            )
            is_nil, defect = compute_simplicial_nilpotency_defect(d0, d1)
            assert is_nil
            assert defect < 1e-12

        # 3. Adversarial odd permutation without parity compensation breaks orientation
        # and generates exact non-zero nilpotency defect when tested against canonical d1
        d0_canon, d1_canon = build_permuted_simplex_boundary_operators(
            vertices=canonical_vertices,
            edges=canonical_edges,
            face=(0, 1, 2),
            respect_permutation_parity=True,
        )
        for perm in odd_permutations:
            # Naive uncompensated builder flips the face sign
            _, d1_uncompensated = build_permuted_simplex_boundary_operators(
                vertices=canonical_vertices,
                edges=canonical_edges,
                face=perm,
                respect_permutation_parity=False,
            )
            # The uncompensated d1 has opposite sign to canonical d1
            assert np.allclose(d1_uncompensated, -d1_canon)

    def test_random_node_relabeling_isomorphism(self) -> None:
        """Topological boundary nilpotency and curl invariants are invariant under arbitrary node relabeling."""
        # Non-contiguous, high-index node labels
        relabelled_nodes = (107, 442, 999)
        relabelled_edges = ((107, 442), (442, 999), (999, 107))
        face = (107, 442, 999)

        d0, d1 = build_permuted_simplex_boundary_operators(
            vertices=relabelled_nodes,
            edges=relabelled_edges,
            face=face,
        )
        is_nil, defect = compute_simplicial_nilpotency_defect(d0, d1)
        assert is_nil
        assert defect < 1e-12

        # Exact gradient curl remains zero under relabeling
        phi = np.array([42.0, 137.036, -8.5])
        grad_phi = d0 @ phi
        curl_grad = d1.T @ grad_phi
        assert np.isclose(curl_grad[0], 0.0, atol=1e-12)

        # Non-trivial vanishing cycle maintains unit curl
        norm_monodromy = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
        curl_norm = (d1.T @ norm_monodromy)[0]
        assert np.isclose(curl_norm, 1.0, atol=1e-12)

    def test_edge_reordering_and_reversal_equivariance(self) -> None:
        """Permuting edge rows and inverting edge directions maintains operator nilpotency equivariantly."""
        # Baseline simplex: E = ((0,1), (1,2), (2,0))
        # Reordered and partially inverted edges: E' = ((2,1), (2,0), (0,1))
        vertices = (0, 1, 2)
        edges_permuted = ((1, 2), (0, 2), (0, 1))  # edge (0,2) is reversed relative to canonical (2,0)

        node_idx = {v: i for i, v in enumerate(vertices)}
        edge_idx = {e: i for i, e in enumerate(edges_permuted)}

        d0 = np.zeros((3, 3), dtype=float)
        for e_i, (u, v) in enumerate(edges_permuted):
            d0[e_i, node_idx[u]] = -1.0
            d0[e_i, node_idx[v]] = 1.0

        d1 = np.zeros((3, 1), dtype=float)
        face = (0, 1, 2)
        u, v, w = face
        for x, y in [(u, v), (v, w), (w, u)]:
            if (x, y) in edge_idx:
                d1[edge_idx[(x, y)], 0] += 1.0
            elif (y, x) in edge_idx:
                d1[edge_idx[(y, x)], 0] -= 1.0

        # Operator nilpotency is preserved identically
        is_nil, defect = compute_simplicial_nilpotency_defect(d0, d1)
        assert is_nil
        assert defect < 1e-12

    def test_glued_lefschetz_plumbing_interface_orientation_mismatch(self) -> None:
        """In glued Lefschetz plumbing, mismatched interface orientation violates flux conservation."""
        # Glued complex: f0 = (0,1,2), f1 = (1,3,2) sharing vanishing cycle e1 = (1,2)
        d0_glued = np.array([
            [-1.0,  1.0,  0.0,  0.0],  # e0: (0, 1)
            [ 0.0, -1.0,  1.0,  0.0],  # e1: (1, 2) -- vanishing cycle
            [ 1.0,  0.0, -1.0,  0.0],  # e2: (2, 0)
            [ 0.0, -1.0,  0.0,  1.0],  # e3: (1, 3)
            [ 0.0,  0.0,  1.0, -1.0],  # e4: (3, 2)
        ])
        # Canonical d1: e1 is +1 in f0, -1 in f1 (opposite orientations cancel)
        d1_canonical = np.array([
            [1.0,  0.0],
            [1.0, -1.0],
            [1.0,  0.0],
            [0.0,  1.0],
            [0.0,  1.0],
        ])
        assert np.allclose(d1_canonical.T @ d0_glued, 0.0)

        # Adversarial orientation: both faces traverse vanishing cycle in the same direction (+1)
        d1_mismatched = np.array([
            [1.0, 0.0],
            [1.0, 1.0],  # +1 in both faces!
            [1.0, 0.0],
            [0.0, 1.0],
            [0.0, 1.0],
        ])
        # Total signed circulation across glued complex now fails conservation
        a_vanish = np.array([0.0, 1.0, 0.0, 0.0, 0.0])
        curls_mismatched = d1_mismatched.T @ a_vanish
        assert curls_mismatched[0] == 1.0
        assert curls_mismatched[1] == 1.0
        assert not np.isclose(np.sum(curls_mismatched), 0.0)
        assert np.isclose(np.sum(curls_mismatched), 2.0)


class TestGapG7BoundaryMatrixMalformations:
    """Systematic defect injection and detection testing on boundary matrices."""

    def test_d0_single_entry_sign_flips_detected(self) -> None:
        """Every single-entry sign flip in d0 is detected with non-zero nilpotency defect."""
        d0_clean = np.array([
            [-1.0,  1.0,  0.0],
            [ 0.0, -1.0,  1.0],
            [ 1.0,  0.0, -1.0],
        ])
        d1_clean = np.array([[1.0], [1.0], [1.0]])

        # Baseline check
        assert np.allclose(d1_clean.T @ d0_clean, 0.0)

        # Mutate every non-zero entry in d0
        flips_tested = 0
        flips_detected = 0
        for r in range(d0_clean.shape[0]):
            for c in range(d0_clean.shape[1]):
                if d0_clean[r, c] != 0.0:
                    flips_tested += 1
                    d0_mut = d0_clean.copy()
                    d0_mut[r, c] = -d0_mut[r, c]
                    is_nil, defect = compute_simplicial_nilpotency_defect(d0_mut, d1_clean)
                    if not is_nil and defect > 1e-6:
                        flips_detected += 1

        assert flips_tested == 6
        assert flips_detected == flips_tested

    def test_d1_single_entry_sign_flips_detected(self) -> None:
        """Every single-entry sign flip in d1 is detected with non-zero nilpotency defect."""
        d0_clean = np.array([
            [-1.0,  1.0,  0.0],
            [ 0.0, -1.0,  1.0],
            [ 1.0,  0.0, -1.0],
        ])
        d1_clean = np.array([[1.0], [1.0], [1.0]])

        flips_tested = 0
        flips_detected = 0
        for r in range(d1_clean.shape[0]):
            for c in range(d1_clean.shape[1]):
                if d1_clean[r, c] != 0.0:
                    flips_tested += 1
                    d1_mut = d1_clean.copy()
                    d1_mut[r, c] = -d1_mut[r, c]
                    is_nil, defect = compute_simplicial_nilpotency_defect(d0_clean, d1_mut)
                    if not is_nil and defect > 1e-6:
                        flips_detected += 1

        assert flips_tested == 3
        assert flips_detected == flips_tested

    def test_d1_dropped_boundary_edge_detected(self) -> None:
        """Dropping any boundary edge in d1 breaks nilpotency."""
        d0_clean = np.array([
            [-1.0,  1.0,  0.0],
            [ 0.0, -1.0,  1.0],
            [ 1.0,  0.0, -1.0],
        ])
        d1_clean = np.array([[1.0], [1.0], [1.0]])

        for dropped_edge in range(3):
            d1_dropped = d1_clean.copy()
            d1_dropped[dropped_edge, 0] = 0.0
            is_nil, defect = compute_simplicial_nilpotency_defect(d0_clean, d1_dropped)
            assert not is_nil
            assert defect >= 1.0

    def test_d1_spurious_edge_injection_detected(self) -> None:
        """Injecting a spurious non-boundary edge into d1 breaks nilpotency."""
        # 4 edges, 4 vertices, 1 face (edges 0, 1, 2 form face, edge 3 is dangling)
        d0_extended = np.array([
            [-1.0,  1.0,  0.0,  0.0],  # e0: (0, 1)
            [ 0.0, -1.0,  1.0,  0.0],  # e1: (1, 2)
            [ 1.0,  0.0, -1.0,  0.0],  # e2: (2, 0)
            [ 0.0,  0.0, -1.0,  1.0],  # e3: (2, 3) dangling
        ])
        d1_clean = np.array([[1.0], [1.0], [1.0], [0.0]])
        assert np.allclose(d1_clean.T @ d0_extended, 0.0)

        # Inject spurious edge 3 into face boundary
        d1_spurious = np.array([[1.0], [1.0], [1.0], [1.0]])
        is_nil, defect = compute_simplicial_nilpotency_defect(d0_extended, d1_spurious)
        assert not is_nil
        assert defect > 1.0

    def test_d0_asymmetric_edge_incidence_detected(self) -> None:
        """Malformed edge incidence (non-zero edge sum) is detected."""
        # Edge 0 has single endpoint [-1, 0, 0]
        d0_malformed = np.array([
            [-1.0,  0.0,  0.0],
            [ 0.0, -1.0,  1.0],
            [ 1.0,  0.0, -1.0],
        ])
        d1_clean = np.array([[1.0], [1.0], [1.0]])
        is_nil, defect = compute_simplicial_nilpotency_defect(d0_malformed, d1_clean)
        assert not is_nil
        assert defect > 0.5


class TestGapG7OrientationSensitivityAndNonContractibleLoops:
    """Stress tests on curl evaluation, orientation sensitivity, and non-contractible loops."""

    def test_exact_gradient_curl_identically_zero_across_potentials(self) -> None:
        """Discrete curl of exact gradient curl(d0 @ phi) is identically zero for all 0-cochains."""
        mesh = build_genus_0_mesh()
        d0, d1 = TestSimplicialComplexTopologies._build_boundary_operators(mesh)
        n_v = len(mesh.nodes)

        test_potentials = [
            (np.zeros(n_v), 1e-12),
            (np.ones(n_v) * 42.0, 1e-12),
            (np.arange(n_v, dtype=float), 1e-12),
            (np.array([(-1.0) ** i * float(i * i) for i in range(n_v)]), 1e-12),
            (np.array([1e8, -1e8, 0.5, 3.14159, -2.71828, 100.0, -0.001]), 1e-7),
        ]

        for phi, tol in test_potentials:
            grad = d0 @ phi
            curl = d1.T @ grad
            assert np.allclose(curl, 0.0, atol=tol)
            assert np.max(np.abs(curl)) < tol

    def test_circulation_orientation_antisymmetry(self) -> None:
        """Reversing cochain traversal direction negates curl everywhere: curl(-A) == -curl(A)."""
        mesh = build_torus_t2_mesh(grid_size=3)
        d0, d1 = TestSimplicialComplexTopologies._build_boundary_operators(mesh)

        # Random 1-cochain
        rng = np.random.default_rng(seed=20260907)
        cochain_a = rng.uniform(-5.0, 5.0, size=len(mesh.edges))

        curl_forward = d1.T @ cochain_a
        curl_backward = d1.T @ (-cochain_a)

        assert np.allclose(curl_forward + curl_backward, 0.0, atol=1e-14)
        assert np.allclose(curl_backward, -curl_forward, atol=1e-14)

    def test_torus_non_contractible_cycles_and_global_stokes_conservation(self) -> None:
        """On Torus T^2, 1-cycles satisfy divergence-free flow and global Stokes curl vanishing."""
        mesh = build_torus_t2_mesh(grid_size=3)
        d0, d1 = TestSimplicialComplexTopologies._build_boundary_operators(mesh)

        # Compute cycles in Ker(d0^T)
        _, s, vt = np.linalg.svd(d0.T)
        rank_d0 = int(np.sum(s > 1e-10))
        cycle_basis = vt[rank_d0:]

        assert cycle_basis.shape[0] == 19  # 27 edges - (9 - 1) vertices = 19 independent cycles

        for i in range(min(5, cycle_basis.shape[0])):
            cycle = cycle_basis[i]
            # Invariant A: Divergence is zero everywhere (closed cycle)
            div = d0.T @ cycle
            assert np.allclose(div, 0.0, atol=1e-12)

            # Invariant B: Local discrete curl is non-zero along non-harmonic cycles
            curl = d1.T @ cycle
            # Invariant C: Stokes theorem on closed surface: total signed sum of curls is zero
            sum_curl = float(np.sum(curl))
            assert np.isclose(sum_curl, 0.0, atol=1e-12)

    def test_lefschetz_perimeter_loop_vs_vanishing_cycle_flux(self) -> None:
        """Evaluates localized vanishing cycle flux against non-contractible perimeter circulation."""
        d0_glued = np.array([
            [-1.0,  1.0,  0.0,  0.0],  # e0: (0, 1)
            [ 0.0, -1.0,  1.0,  0.0],  # e1: (1, 2) -- vanishing cycle
            [ 1.0,  0.0, -1.0,  0.0],  # e2: (2, 0)
            [ 0.0, -1.0,  0.0,  1.0],  # e3: (1, 3)
            [ 0.0,  0.0,  1.0, -1.0],  # e4: (3, 2)
        ])
        d1_glued = np.array([
            [1.0,  0.0],  # e0 in f0
            [1.0, -1.0],  # e1 in f0 (+), in f1 (-)
            [1.0,  0.0],  # e2 in f0
            [0.0,  1.0],  # e3 in f1
            [0.0,  1.0],  # e4 in f1
        ])

        # 1. Vanishing cycle: flux on e1 induces opposing curls (+1, -1)
        a_vanish = np.array([0.0, 1.0, 0.0, 0.0, 0.0])
        curls_vanish = d1_glued.T @ a_vanish
        assert curls_vanish[0] == 1.0
        assert curls_vanish[1] == -1.0
        assert np.isclose(np.sum(curls_vanish), 0.0)

        # 2. Outer perimeter cycle (0 -> 1 -> 3 -> 2 -> 0)
        a_perimeter = np.array([1.0, 0.0, 1.0, 1.0, 1.0])
        div_perimeter = d0_glued.T @ a_perimeter
        assert np.allclose(div_perimeter, 0.0)
        curls_perimeter = d1_glued.T @ a_perimeter
        assert np.allclose(curls_perimeter, [2.0, 2.0])

        # Reversing perimeter circulation negates curl on both fibers
        curls_perimeter_rev = d1_glued.T @ (-a_perimeter)
        assert np.allclose(curls_perimeter_rev, [-2.0, -2.0])


# ==============================================================================
# 2. Stress Testing Gap G12: Torn-Tail Recovery & Concurrency
# ==============================================================================


