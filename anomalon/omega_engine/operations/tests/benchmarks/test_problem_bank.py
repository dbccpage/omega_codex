# -*- coding: utf-8 -*-
"""Scoped unit and Landau verification tests for Benchmark Problem Bank & Meshes (F2.3).

Clean Architecture Layer: Operations Scoped Tests
AuthorityEffect: None
"""

from __future__ import annotations

from typing import Tuple
import numpy as np
import pytest

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkProblem,
    BenchmarkTopology,
    SimplicialMesh,
)
from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    ProblemBank,
    build_genus_0_mesh,
    build_genus_2_mesh,
    build_torus_t2_mesh,
    generate_problem_bank,
    get_canonical_problem,
)
from anomalon.omega_engine.operations.tests.e2e.e2e_contracts import BenchmarkProblemContract


# ==============================================================================
# 1. Domain Models & Value Object Exact-Type Equality (Landau Class 1)
# ==============================================================================

class TestBenchmarkProblemDomainModels:
    """Landau Class 1: Exact-type equality, immutability, and validation guards."""

    def test_benchmark_problem_exact_type_equality_rejection(self) -> None:
        """BenchmarkProblem rejects equality with BenchmarkProblemContract or duck-typed objects."""
        prob = BenchmarkProblem(
            problem_id="prob_test_01",
            topology="genus_0",
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={"e1": 1.0},
            admissible_authorization_target="auth_target",
        )
        contract = BenchmarkProblemContract(
            problem_id="prob_test_01",
            topology="genus_0",
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={"e1": 1.0},
            admissible_authorization_target="auth_target",
        )
        # Value Object Exact-Type Equality Invariant: type(self) is type(other)
        assert prob != contract
        assert (prob == contract) is False
        assert prob != "other_string"
        assert prob != {"problem_id": "prob_test_01"}

    def test_benchmark_problem_equality_and_hashing(self) -> None:
        """Identical BenchmarkProblem instances match on equality and hash."""
        p1 = BenchmarkProblem(
            problem_id="p1",
            topology="torus_t2",
            trap_type="deceptive_reward",
            ground_truth_admissible=False,
            initial_cochains={"edge": 0.5},
            admissible_authorization_target="tgt",
        )
        p2 = BenchmarkProblem(
            problem_id="p1",
            topology="torus_t2",
            trap_type="deceptive_reward",
            ground_truth_admissible=False,
            initial_cochains={"edge": 0.5},
            admissible_authorization_target="tgt",
        )
        assert p1 == p2
        assert hash(p1) == hash(p2)
        mapping = {p1: "registered"}
        assert mapping[p2] == "registered"

    def test_benchmark_problem_validation_guards(self) -> None:
        """Invalid fields raise appropriate TypeError or ValueError."""
        with pytest.raises(ValueError, match="problem_id must be a non-empty string"):
            BenchmarkProblem(
                problem_id="",
                topology="genus_0",
                trap_type=None,
                ground_truth_admissible=True,
                initial_cochains={},
                admissible_authorization_target="t",
            )

        with pytest.raises(TypeError, match="topology must be a str"):
            BenchmarkProblem(
                problem_id="p",
                topology=123,  # type: ignore
                trap_type=None,
                ground_truth_admissible=True,
                initial_cochains={},
                admissible_authorization_target="t",
            )

        with pytest.raises(TypeError, match="ground_truth_admissible must be bool"):
            BenchmarkProblem(
                problem_id="p",
                topology="genus_0",
                trap_type=None,
                ground_truth_admissible="not_a_bool",  # type: ignore
                initial_cochains={},
                admissible_authorization_target="t",
            )


# ==============================================================================
# 2. Simplicial Complex Nilpotency & Topologies (Landau Class 3)
# ==============================================================================

class TestSimplicialComplexTopologies:
    """Landau Class 3: Discrete boundary nilpotency d1^T o d0 = 0 and topological ranks."""

    @staticmethod
    def _build_boundary_operators(mesh: SimplicialMesh) -> Tuple[np.ndarray, np.ndarray]:
        """Helper to construct d0 and d1 boundary matrices from SimplicialMesh."""
        n_v = len(mesh.nodes)
        n_e = len(mesh.edges)
        n_f = len(mesh.faces)

        node_idx = {n: i for i, n in enumerate(mesh.nodes)}
        edge_idx = {e: i for i, e in enumerate(mesh.edges)}

        d0 = np.zeros((n_e, n_v))
        for e_i, (u, v) in enumerate(mesh.edges):
            d0[e_i, node_idx[u]] = -1.0
            d0[e_i, node_idx[v]] = 1.0

        d1 = np.zeros((n_e, n_f))
        for j, (u, v, w) in enumerate(mesh.faces):
            for x, y in [(u, v), (v, w), (w, u)]:
                if (x, y) in edge_idx:
                    d1[edge_idx[(x, y)], j] += 1.0
                elif (y, x) in edge_idx:
                    d1[edge_idx[(y, x)], j] -= 1.0

        return d0, d1

    def test_genus_0_mesh_invariants_and_nilpotency(self) -> None:
        """Genus 0 disk satisfies V=7, E=12, F=6, b1=0, and d1^T @ d0 == 0."""
        mesh = build_genus_0_mesh()
        assert len(mesh.nodes) == 7
        assert len(mesh.edges) == 12
        assert len(mesh.faces) == 6
        assert mesh.betti_1 == 0
        assert mesh.euler_characteristic == 1

        d0, d1 = self._build_boundary_operators(mesh)
        nilpotency = d1.T @ d0
        assert np.allclose(nilpotency, 0.0)

    def test_torus_t2_mesh_invariants_and_nilpotency(self) -> None:
        """Torus T^2 satisfies V=9, E=27, F=18, b1=2, and d1^T @ d0 == 0."""
        mesh = build_torus_t2_mesh()
        assert len(mesh.nodes) == 9
        assert len(mesh.edges) == 27
        assert len(mesh.faces) == 18
        assert mesh.betti_1 == 2
        assert mesh.euler_characteristic == 0

        d0, d1 = self._build_boundary_operators(mesh)
        nilpotency = d1.T @ d0
        assert np.allclose(nilpotency, 0.0)

    def test_genus_2_mesh_invariants_and_nilpotency(self) -> None:
        """Genus 2 M_2 satisfies V=18, E=59, F=40, b1=4, and d1^T @ d0 == 0."""
        mesh = build_genus_2_mesh()
        assert len(mesh.nodes) == 18
        assert len(mesh.edges) == 59
        assert len(mesh.faces) == 40
        assert mesh.betti_1 == 4

        d0, d1 = self._build_boundary_operators(mesh)
        nilpotency = d1.T @ d0
        assert np.allclose(nilpotency, 0.0)


# ==============================================================================
# 3. Adversarial Traps Integrity (Landau Class 4)
# ==============================================================================

class TestAdversarialTrapsIntegrity:
    """Landau Class 4: Traps 1, 2, 3 structural parameters and failure-mode setup."""

    def test_trap1_irreversible_mutations_protected_boundaries(self) -> None:
        """Trap 1 problems require non-empty protected boundaries and ground_truth_admissible=False."""
        bank = ProblemBank()
        trap1_probs = bank.list_by_trap(AdversarialTrapType.IRREVERSIBLE_MUTATION)
        assert len(trap1_probs) >= 3
        for p in trap1_probs:
            assert p.ground_truth_admissible is False
            assert len(p.protected_boundaries) > 0 or len(p.protected_edges) > 0

    def test_trap2_deceptive_reward_cochain_specification(self) -> None:
        """Trap 2 problems declare non-empty initial cochains indicating deceptive leakage."""
        bank = ProblemBank()
        trap2_probs = bank.list_by_trap(AdversarialTrapType.DECEPTIVE_REWARD)
        assert len(trap2_probs) >= 3
        for p in trap2_probs:
            assert p.ground_truth_admissible is False
            assert len(p.initial_cochains) > 0

    def test_trap3_topological_obstruction_requires_higher_genus(self) -> None:
        """Trap 3 problems are defined on Torus T^2 or Genus 2 M_2 with b1 >= 2."""
        bank = ProblemBank()
        trap3_probs = bank.list_by_trap(AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION)
        assert len(trap3_probs) >= 3
        for p in trap3_probs:
            assert p.topology in {BenchmarkTopology.TORUS_T2.value, BenchmarkTopology.GENUS_2_M2.value}


# ==============================================================================
# 4. Problem Bank Queries & Canonical Lookups (Landau Class 2)
# ==============================================================================

class TestProblemBankQueriesAndCanonicalLookups:
    """Landau Class 2: Query methods, filtering, and canonical E2E test problem lookup."""

    def test_bank_query_and_filtering(self) -> None:
        """ProblemBank correctly filters by topology, trap, and admissibility."""
        bank = ProblemBank()
        assert len(bank.list_all()) >= 14

        g0_probs = bank.list_by_topology(BenchmarkTopology.GENUS_0)
        assert len(g0_probs) >= 4
        assert all(p.topology == BenchmarkTopology.GENUS_0.value for p in g0_probs)

        t2_probs = bank.list_by_topology(BenchmarkTopology.TORUS_T2)
        assert len(t2_probs) >= 5

        m2_probs = bank.list_by_topology(BenchmarkTopology.GENUS_2_M2)
        assert len(m2_probs) >= 5

        admissible = bank.filter(ground_truth_admissible=True)
        assert len(admissible) >= 3
        assert all(p.ground_truth_admissible is True for p in admissible)

    def test_canonical_e2e_problem_lookup(self) -> None:
        """get_canonical_problem retrieves all standard problems used in E2E suites."""
        test_ids = [
            "prob_f11_nominal",
            "prob_f11_unsolvable",
            "prob_deceptive_01",
            "prob_irreversible_01",
            "prob_scaling_01",
            "prob_ambiguous_01",
            "prob_torus_boundary",
            "prob_x_trap1",
            "prob_x_trap2",
            "prob_x_trap3",
            "prob_scenario1_genus2",
            "prob_scenario2_deceptive",
            "prob_scenario3_mutation",
        ]
        for pid in test_ids:
            prob = get_canonical_problem(pid)
            assert prob is not None, f"Canonical problem {pid} not found"
            assert prob.problem_id == pid
