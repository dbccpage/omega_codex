"""Tests for the 4 imported omega_engine solvers in the flat paper code/ directory.

Verifies:
1. solv_finite_cochain_obstruction: exact repair and closed residual classification.
2. solv_phi_l1_lp: primal-dual L1 minimization and dual certificate verification.
3. solv_phi1_l1_boundary: integer network simplex L1 boundary solver.
4. solv_hodge_primal_dual: architectural boundary (deprecation of heuristic float L2 solver)
   and live exact Q-kernel spectral Hodge solver.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import numpy as np
import pytest

from gr_l1.application.solvers.phi_l1_lp import solve_phi
from gr_l1.domain.geometry.finite_cochain_complex import FiniteCochainComplex
from gr_l1.domain.solvers.finite_obstruction import (
    Verdict,
    _matvec,
    analyze_finite_cochain,
)
from gr_l1.domain.solvers.finite_obstruction import (
    self_check as finite_cochain_self_check,
)
from gr_l1.domain.solvers.hodge_primal_dual import (
    SpectralHodgeInput,
    Topology,
    chambolle_pock_l1_hodge,
    compute_l2_hodge_graph,
    compute_l2_hodge_independent,
    irreducible_l1_obstruction,
    irreducible_representative,
    quotient_decomposition,
    solve_l1_hodge,
    solve_l1_hodge_primal_dual,
    solve_spectral_hodge,
)
from gr_l1.domain.solvers.network_simplex import (
    Boundary1,
    BoundaryEdge,
    solve_l1_boundary,
)


class TestFiniteCochainObstructionSolver:
    """Test exact classification of finite C1 cochains into exact repair vs closed residual."""

    def test_self_check(self):
        """Run built-in self check from the solver module."""
        repair_res, curv_res = finite_cochain_self_check()
        assert repair_res.verdict is Verdict.EXACT_REPAIR
        assert repair_res.primitive_witness is not None
        assert curv_res.verdict is Verdict.CURVATURE
        assert curv_res.closure_defect == (Fraction(-1),)

    def test_exact_repair_classification(self):
        """When omega is in im(d0), solver classifies verdict as EXACT_REPAIR."""
        filled = FiniteCochainComplex.from_rows(
            (3, 3, 1),
            ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
            ((1, 1, -1),),
        )

        res = analyze_finite_cochain(filled, (1, 2, 3))
        assert res.verdict == Verdict.EXACT_REPAIR
        assert res.primitive_witness is not None
        reconstructed = _matvec(filled.d0, res.primitive_witness)
        assert reconstructed == (Fraction(1), Fraction(2), Fraction(3))
        assert res.authority_effect == "None"

    def test_curvature_classification(self):
        """When omega has nonzero curl, classifies verdict as CURVATURE."""
        filled = FiniteCochainComplex.from_rows(
            (3, 3, 1),
            ((-1, 1, 0), (0, -1, 1), (-1, 0, 1)),
            ((1, 1, -1),),
        )

        res = analyze_finite_cochain(filled, (1, 2, 4))
        assert res.verdict == Verdict.CURVATURE
        assert res.closure_defect == (Fraction(-1),)


class TestPhiL1LPSolver:
    """Test primal-dual L1 LP solver and certificate verification."""

    def test_solve_phi_exact_and_dual_certificate(self):
        """Solve min_f ||omega - B f||_1 and verify strong duality and dual certificate."""
        B = np.array([
            [-1.0, 1.0, 0.0],
            [0.0, -1.0, 1.0],
            [1.0, 0.0, -1.0],
        ])
        omega = np.array([1.0, 1.0, 1.0])

        f_star, h1, cert = solve_phi(B, omega)

        assert cert.duality_gap == pytest.approx(0.0, abs=1e-7)
        assert cert.phi1 == pytest.approx(3.0, abs=1e-7)

        assert cert.verify() is True
        assert np.max(np.abs(cert.dual.values)) <= 1.0 + 1e-7

    def test_solve_phi_weighted(self):
        """Solve weighted L1 obstruction and verify bounds."""
        B = np.array([
            [-1.0, 1.0],
            [1.0, -1.0],
        ])
        omega = np.array([2.0, 0.0])
        weights = np.array([1.0, 3.0])

        f_star, h1, cert = solve_phi(B, omega, weights=weights)
        assert cert.verify() is True
        assert cert.duality_gap == pytest.approx(0.0, abs=1e-7)


class TestPhi1IntegerBoundarySolver:
    """Test integer network simplex L1 boundary solver."""

    def test_integer_l1_boundary_cycle(self):
        """Solve integer L1 boundary for a balanced demand vector."""
        boundary = Boundary1(
            num_vertices=3,
            edges=[
                BoundaryEdge(tail=0, head=1, weight=1),
                BoundaryEdge(tail=1, head=2, weight=1),
                BoundaryEdge(tail=2, head=0, weight=1),
            ],
        )
        x = [1, -1, 0]
        solution = solve_l1_boundary(boundary, x)

        assert isinstance(solution.objective, int)
        assert solution.objective == 1
        assert len(solution.z) == 3
        assert len(solution.vertex_potential) == 3
        assert len(solution.reduced_costs) == 3


class TestHodgePrimalDualArchivedBoundary:
    """Test architectural boundary: deprecated float L2 Hodge solvers fail closed via Result."""

    def test_topology_independent(self):
        topo = Topology.independent(6)
        assert topo.num_edges() == 6
        with pytest.raises(ValueError, match="not bool"):
            Topology.independent(True)

    def test_deprecated_solver_returns_fail_closed_refusal(self):
        topo = Topology.independent(3)
        tau = [1.0, 0.0, 0.0]
        calls = (
            quotient_decomposition(topo, tau),
            irreducible_representative(topo, tau),
            irreducible_l1_obstruction(None, tau, None),
            compute_l2_hodge_graph(None, tau),
            compute_l2_hodge_independent(topo, tau),
            chambolle_pock_l1_hodge(topo, tau, 10, 1e-6),
            solve_l1_hodge_primal_dual(topo, tau, 10, 1e-6),
            solve_l1_hodge(topo, tau),
        )
        for res in calls:
            assert res.is_err() and res.is_refusal()
            assert res.error.code == "DEPRECATED_HEURISTIC_SOLVER"
            assert "Heuristic float-based solvers are deprecated" in res.error.message

    def test_spectral_hodge_solver_runs_on_exact_q_input(self):
        inp = SpectralHodgeInput(
            d0=((-1.0, 1.0), (1.0, -1.0)),
            d1=None,
            defect_potential=((0.0, 0.0), (0.0, 0.0)),
        )
        res = solve_spectral_hodge(inp)
        assert res.diagnostics.converged is True
        assert res.value.dim == 2
        assert len(res.value.eigenvalues) == 2
