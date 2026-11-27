"""Cascade Solver of Solvers Engine under AuthorityEffect = None.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from sympy import Matrix

from gr_l1.application.ddc.engine import DDCEngine, TerminationStatus
from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver
from gr_l1.application.solvers.network_lp import multi_cycle_l1_joint
from gr_l1.domain.cochain.network import Network


@dataclass
class SolverCascadeReceipt:
    """Receipt tracking the hierarchical cascade solver execution."""

    carrier_nodes: int
    carrier_edges: int
    initial_residual_size: float
    final_residual_size: float
    stages_executed: List[str]
    degree_window_reached: int
    terminal_status: str
    final_residual_triple: Tuple[float, float, float] = (0.0, 0.0, 0.0)
    is_certified: bool = False
    duality_gap: Optional[float] = None
    attached_cells: List[Tuple[Any, ...]] = field(default_factory=list)
    lift_history: List[Dict[str, Any]] = field(default_factory=list)
    prior_degree_obligations: Dict[int, Any] = field(default_factory=dict)
    algebraic_class_id: Optional[str] = None
    admitted_complex_verified: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverCascadeReceipt):
            return False
        return (
            self.carrier_nodes,
            self.carrier_edges,
            self.initial_residual_size,
            self.final_residual_size,
            self.stages_executed,
            self.degree_window_reached,
            self.terminal_status,
            self.final_residual_triple,
            self.is_certified,
            self.duality_gap,
            self.attached_cells,
            self.lift_history,
            self.prior_degree_obligations,
            self.algebraic_class_id,
            self.admitted_complex_verified,
            self.authority_effect,
        ) == (
            other.carrier_nodes,
            other.carrier_edges,
            other.initial_residual_size,
            other.final_residual_size,
            other.stages_executed,
            other.degree_window_reached,
            other.terminal_status,
            other.final_residual_triple,
            other.is_certified,
            other.duality_gap,
            other.attached_cells,
            other.lift_history,
            other.prior_degree_obligations,
            other.algebraic_class_id,
            other.admitted_complex_verified,
            other.authority_effect,
        )

    def is_solved(self) -> bool:
        if not self.admitted_complex_verified:
            return False
        if self.terminal_status not in ("Exact", "ExactCellAttached"):
            return False
        if self.final_residual_size > 1e-8:
            return False
        if any(abs(x) > 1e-8 for x in self.final_residual_triple):
            return False
        if self.prior_degree_obligations:
            for obl in self.prior_degree_obligations.values():
                if isinstance(obl, (tuple, list)):
                    if any(abs(x) > 1e-8 for x in obl):
                        return False
                elif (
                    not isinstance(obl, bool)
                    and isinstance(obl, (int, float))
                    and abs(obl) > 1e-8
                ):
                    return False
        return True


class CascadeSolver:
    """Hierarchical Cascade Solver of Solvers for cochain residual extraction."""

    def __init__(
        self, network: Network, observer_name: str = "CascadeSolver"
    ) -> None:
        self.network = network
        self.observer_name = observer_name
        self.ddc_engine = DDCEngine(network, observer_name=observer_name)

    def _sync_network(self, network: Network) -> None:
        """Keep the cascade and its inner DDC engine bound to the same immutable Network."""
        self.network = network
        self.ddc_engine.network = network

    def build_admitted_complex(self) -> Optional[Tuple[Matrix, Matrix]]:
        """Build exact SymPy d0 and d1 matrices and verify d1 * d0 = 0."""
        nodes = sorted(list(self.network.nodes))
        edges = list(self.network.edges)
        faces = list(self.network.faces) if self.network.faces else []

        if not nodes or not edges:
            return None

        node_map = {n: i for i, n in enumerate(nodes)}
        edge_map = {e: i for i, e in enumerate(edges)}

        d0_matrix = Matrix.zeros(len(edges), len(nodes))
        for e_idx, (u, v) in enumerate(edges):
            d0_matrix[e_idx, node_map[v]] = 1
            d0_matrix[e_idx, node_map[u]] = -1

        if not faces:
            d1_matrix = Matrix.zeros(1, len(edges))
        else:
            d1_matrix = Matrix.zeros(len(faces), len(edges))
            for f_idx, (u, v, w) in enumerate(faces):
                for (e_u, e_v), sign in (((u, v), 1), ((v, w), 1), ((u, w), -1)):
                    if (e_u, e_v) in edge_map:
                        d1_matrix[f_idx, edge_map[(e_u, e_v)]] += sign
                    elif (e_v, e_u) in edge_map:
                        d1_matrix[f_idx, edge_map[(e_v, e_u)]] -= sign

        if not (d1_matrix * d0_matrix).is_zero_matrix:
            raise ValueError("Admitted complex violates d1 * d0 = 0")
        return d0_matrix, d1_matrix

    def _candidate_faces(
        self, active_edges: List[Tuple[Tuple[Any, Any], float]]
    ) -> List[Tuple[Any, ...]]:
        candidates: List[Tuple[Any, ...]] = []
        edge_nodes = {node for (u, v), _ in active_edges for node in (u, v)}
        if len(edge_nodes) >= 3:
            cycle_nodes = sorted(list(edge_nodes))[:3]
            candidates.append((cycle_nodes[0], cycle_nodes[1], cycle_nodes[2]))

        for (u, v), _ in active_edges:
            for w in self.network.nodes:
                if w != u and w != v:
                    cand = tuple(sorted([u, v, w]))
                    if cand not in candidates:
                        candidates.append(cand)
        return candidates

    def attach_normal_cell(
        self, residual_edges: Dict[Tuple[Any, Any], float]
    ) -> Tuple[bool, Optional[Tuple[Any, ...]]]:
        """Attach a 2-cell face along active residual edges if d1 * d0 = 0 holds."""
        active_edges = [(e, val) for e, val in residual_edges.items() if abs(val) > 1e-6]
        if not active_edges:
            return False, None

        active_edges.sort(key=lambda item: abs(item[1]), reverse=True)
        original_network = self.network
        existing_faces = set(original_network.faces) if original_network.faces else set()
        res_before = multi_cycle_l1_joint(original_network, residual_edges)
        phi_before = float(res_before["residual_size"])
        current_faces = list(original_network.faces) if original_network.faces else []

        for face_candidate in self._candidate_faces(active_edges):
            flipped = (face_candidate[1], face_candidate[0], face_candidate[2])
            if face_candidate in existing_faces or flipped in existing_faces:
                continue

            candidate_network = Network(
                nodes=original_network.nodes,
                edges=original_network.edges,
                faces=tuple([*current_faces, face_candidate]),
                tetrahedra=original_network.tetrahedra,
            )
            self._sync_network(candidate_network)
            try:
                if self.build_admitted_complex() is None:
                    raise ValueError("Empty carrier")
                res_after = multi_cycle_l1_joint(candidate_network, residual_edges)
                if float(res_after["residual_size"]) >= phi_before and phi_before > 1e-6:
                    raise ValueError("Non-decreasing residual")
            except (ValueError, RuntimeError):
                self._sync_network(original_network)
                continue

            return True, face_candidate

        self._sync_network(original_network)
        return False, None

    def _get_dual_witness_cert(
        self, cochain: Dict[Tuple[Any, Any], float]
    ) -> Tuple[bool, Optional[float]]:
        """Resolve primal-dual L1 gauge certificate when degree_window == 1."""
        if self.ddc_engine.degree_window != 1 or not self.network.edges:
            return False, None
        nodes = sorted(list(self.network.nodes))
        edges = list(self.network.edges)
        node_idx = {node: i for i, node in enumerate(nodes)}
        d0 = np.zeros((len(edges), len(nodes)), dtype=float)
        for row, (u, v) in enumerate(edges):
            d0[row, node_idx[v]] = 1.0
            d0[row, node_idx[u]] = -1.0
        omega = np.array([cochain.get(e, 0.0) for e in edges], dtype=float)
        try:
            res = DualCertifiedL1Solver().solve(omega, d0)
            return bool(res.is_certified), float(res.duality_gap)
        except (ValueError, RuntimeError):
            return False, None

    def _make_receipt(
        self,
        *,
        initial_size: float,
        final_size: float,
        stages: List[str],
        degree_window: int,
        status: str,
        triple: Tuple[float, float, float],
        attached_cells: List[Tuple[Any, ...]],
        lift_history: List[Dict[str, Any]],
        prior_obligations: Dict[int, Any],
        algebraic_class_id: Optional[str],
        admitted_ok: bool,
    ) -> SolverCascadeReceipt:
        is_cert, gap = self._get_dual_witness_cert(self.ddc_engine.current_edge_values)
        return SolverCascadeReceipt(
            carrier_nodes=len(self.network.nodes),
            carrier_edges=len(self.network.edges),
            initial_residual_size=initial_size,
            final_residual_size=final_size,
            stages_executed=stages,
            degree_window_reached=degree_window,
            terminal_status=status,
            final_residual_triple=triple,
            is_certified=is_cert,
            duality_gap=gap,
            attached_cells=attached_cells,
            lift_history=lift_history,
            prior_degree_obligations=prior_obligations,
            algebraic_class_id=algebraic_class_id,
            admitted_complex_verified=admitted_ok,
            authority_effect="None",
        )

    def solve(
        self,
        edge_values: Dict[Tuple[Any, Any], float],
        max_lifts: int = 1,
        tol: float = 1e-6,
        enable_cell_attachment: bool = False,
    ) -> SolverCascadeReceipt:
        """Execute the 3-algorithm cascade solver loop under AuthorityEffect: None."""
        stages: List[str] = []
        attached_cells: List[Tuple[Any, ...]] = []
        lift_history: List[Dict[str, Any]] = []

        foundation = self.ddc_engine.run_foundation(edge_values)
        stages.append("Foundation")
        initial_size = foundation.phi1

        try:
            admitted_ok = self.build_admitted_complex() is not None
        except ValueError:
            admitted_ok = False

        if initial_size < tol and foundation.gamma2 < tol:
            return self._make_receipt(
                initial_size=initial_size,
                final_size=initial_size,
                stages=stages,
                degree_window=1,
                status="Exact",
                triple=(foundation.phi1, foundation.gamma2, foundation.chi),
                attached_cells=attached_cells,
                lift_history=lift_history,
                prior_obligations={},
                algebraic_class_id=None,
                admitted_ok=admitted_ok,
            )

        _, (phi1_g, gamma2_g, chi_g) = self.ddc_engine.step_ddc(move_type="exact_d0")
        stages.append("ExactLocalGaugeFix")
        if phi1_g < tol and gamma2_g < tol:
            return self._make_receipt(
                initial_size=initial_size,
                final_size=phi1_g,
                stages=stages,
                degree_window=1,
                status="Exact",
                triple=(phi1_g, gamma2_g, chi_g),
                attached_cells=attached_cells,
                lift_history=lift_history,
                prior_obligations={},
                algebraic_class_id=None,
                admitted_ok=admitted_ok,
            )

        _, (phi1_m, gamma2_m, chi_m) = self.ddc_engine.step_ddc(
            move_type="multi_cycle_l1"
        )
        stages.append("MultiCycleL1Descent")
        if phi1_m < tol and gamma2_m < tol:
            return self._make_receipt(
                initial_size=initial_size,
                final_size=phi1_m,
                stages=stages,
                degree_window=1,
                status="Exact",
                triple=(phi1_m, gamma2_m, chi_m),
                attached_cells=attached_cells,
                lift_history=lift_history,
                prior_obligations={},
                algebraic_class_id=None,
                admitted_ok=admitted_ok,
            )

        if enable_cell_attachment and (phi1_m > tol or gamma2_m > tol):
            attached, cell_added = self.attach_normal_cell(
                self.ddc_engine.current_edge_values
            )
            if attached and cell_added:
                stages.append("HomologicalCellAttachment")
                attached_cells.append(cell_added)
                _, (phi1_p, gamma2_p, chi_p) = self.ddc_engine.step_ddc(
                    move_type="multi_cycle_l1"
                )
                if phi1_p < tol and gamma2_p < tol:
                    return self._make_receipt(
                        initial_size=initial_size,
                        final_size=phi1_p,
                        stages=stages,
                        degree_window=self.ddc_engine.degree_window,
                        status="ExactCellAttached",
                        triple=(phi1_p, gamma2_p, chi_p),
                        attached_cells=attached_cells,
                        lift_history=lift_history,
                        prior_obligations={},
                        algebraic_class_id=None,
                        admitted_ok=admitted_ok,
                    )
                phi1_m, gamma2_m, chi_m = phi1_p, gamma2_p, chi_p

        stages.append("WindowLiftEvaluation")
        term_cert = self.ddc_engine.lift_or_terminate(
            (phi1_m, gamma2_m, chi_m), tol=tol, max_lifts=max_lifts
        )
        self._sync_network(self.ddc_engine.network)
        for lift_cert in self.ddc_engine.lift_history:
            lift_history.append(
                {
                    "from_degree": lift_cert.from_degree,
                    "to_degree": lift_cert.to_degree,
                    "num_higher_cells": lift_cert.num_higher_cells,
                    "lift_kind": lift_cert.lift_kind,
                    "trigger_curvature_mass": lift_cert.trigger_curvature_mass,
                }
            )

        status_map = {
            TerminationStatus.SOLVED: "Exact",
            TerminationStatus.TYPED_OBSTRUCTION: "TYPED_OBSTRUCTION",
            TerminationStatus.AUTHORIZATION_EXHAUSTED: "AUTHORIZATION_EXHAUSTED",
        }
        status_str = status_map.get(term_cert.status, "TYPED_OBSTRUCTION")
        class_id = term_cert.algebraic_class_id or ""
        if status_str == "TYPED_OBSTRUCTION" and class_id.startswith("closed-residual:"):
            status_str = "ClosedResidual"

        return self._make_receipt(
            initial_size=initial_size,
            final_size=phi1_m,
            stages=stages,
            degree_window=self.ddc_engine.degree_window,
            status=status_str,
            triple=(phi1_m, gamma2_m, chi_m),
            attached_cells=attached_cells,
            lift_history=lift_history,
            prior_obligations=dict(self.ddc_engine.prior_degree_obligations),
            algebraic_class_id=term_cert.algebraic_class_id,
            admitted_ok=admitted_ok,
        )


__all__ = ["CascadeSolver", "SolverCascadeReceipt"]
