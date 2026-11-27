"""3-Algorithm Execution Engine (Foundation, DDC Step, Window Lift & Termination).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Dict, List, Optional, Tuple

from gr_l1.application.pipelines.certified import FingerprintedBag
from gr_l1.application.solvers.degree_generic_residual import residual_triple_for_lift
from gr_l1.application.solvers.network_lp import (
    multi_cycle_l1_joint,
    residual_after_gauge_fix,
)
from gr_l1.domain.cochain.network import (
    Network,
    curl,
    detect_tetrahedra,
)
from gr_l1.domain.geometry.higher_simplex_assembly import (
    boundary_sum,
    discover_higher_cells_for_lift,
)

_HEX_CHARS = frozenset("0123456789abcdefABCDEF")
_VALID_DDC_MOVES = frozenset({"exact_d0", "coexact_curl", "multi_cycle_l1"})


def _is_sha256_hex(digest: str) -> bool:
    return len(digest) == 64 and all(ch in _HEX_CHARS for ch in digest)


class TerminationStatus(Enum):
    """Execution termination status."""

    SOLVED = "SOLVED"
    AUTHORIZATION_EXHAUSTED = "AUTHORIZATION_EXHAUSTED"
    TYPED_OBSTRUCTION = "TYPED_OBSTRUCTION"


@dataclass
class FoundationCert:
    """Algorithm 1: Foundation Certificate fingerprinting carrier and initial residuals."""

    carrier_hash: str
    observer_name: str
    phi1: float
    gamma2: float
    chi: float
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, FoundationCert):
            return False
        return (
            self.carrier_hash,
            self.observer_name,
            self.phi1,
            self.gamma2,
            self.chi,
            self.authority_effect,
        ) == (
            other.carrier_hash,
            other.observer_name,
            other.phi1,
            other.gamma2,
            other.chi,
            other.authority_effect,
        )

    def is_valid(self) -> bool:
        scalars_ok = (
            math.isfinite(self.phi1)
            and math.isfinite(self.gamma2)
            and math.isfinite(self.chi)
            and self.phi1 >= 0.0
            and self.gamma2 >= 0.0
            and self.chi >= 0.0
        )
        return _is_sha256_hex(self.carrier_hash) and scalars_ok and self.authority_effect == "None"


@dataclass
class DDCStepCert:
    """Algorithm 2: DDC (Discrete Deformation Calculus) Step Certificate for repair moves."""

    before_hash: str
    after_hash: str
    move_type: str
    delta_phi1: float
    delta_gamma2: float
    loss_ledger: Dict[str, float] = field(default_factory=dict)
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DDCStepCert):
            return False
        return (
            self.before_hash,
            self.after_hash,
            self.move_type,
            self.delta_phi1,
            self.delta_gamma2,
            self.loss_ledger,
            self.authority_effect,
        ) == (
            other.before_hash,
            other.after_hash,
            other.move_type,
            other.delta_phi1,
            other.delta_gamma2,
            other.loss_ledger,
            other.authority_effect,
        )

    def is_valid(self) -> bool:
        scalars_ok = math.isfinite(self.delta_phi1) and math.isfinite(self.delta_gamma2)
        return (
            _is_sha256_hex(self.before_hash)
            and _is_sha256_hex(self.after_hash)
            and self.move_type in _VALID_DDC_MOVES
            and scalars_ok
            and self.authority_effect == "None"
        )


@dataclass
class WindowLiftCert:
    """Algorithm 3: Window Lift Certificate tracking degree transition C^k -> C^{k+1}."""

    from_degree: int
    to_degree: int
    num_higher_cells: int
    lifted_residuals: Tuple[float, float, float]
    trigger_curvature_mass: float = 0.0
    lift_kind: str = "tetrahedra"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, WindowLiftCert):
            return False
        return (
            self.from_degree,
            self.to_degree,
            self.num_higher_cells,
            self.lifted_residuals,
            self.trigger_curvature_mass,
            self.lift_kind,
            self.authority_effect,
        ) == (
            other.from_degree,
            other.to_degree,
            other.num_higher_cells,
            other.lifted_residuals,
            other.trigger_curvature_mass,
            other.lift_kind,
            other.authority_effect,
        )

    @property
    def num_tetrahedra(self) -> int:
        """Backward-compatible alias for degree 1->2 tetrahedra count."""
        return self.num_higher_cells

    def is_valid(self) -> bool:
        return self.to_degree == self.from_degree + 1 and self.authority_effect == "None"


@dataclass
class TerminationCert:
    """Algorithm 3: Terminal Obstruction / Solved Certificate."""

    status: TerminationStatus
    final_residual: Tuple[float, float, float]
    degree_window: int
    total_steps: int
    algebraic_class_id: str = "exact"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TerminationCert):
            return False
        return (
            self.status,
            self.final_residual,
            self.degree_window,
            self.total_steps,
            self.algebraic_class_id,
            self.authority_effect,
        ) == (
            other.status,
            other.final_residual,
            other.degree_window,
            other.total_steps,
            other.algebraic_class_id,
            other.authority_effect,
        )


class DDCEngine:
    """3-Algorithm Execution Engine for finite cochain complexes under DDC."""

    def __init__(
        self, network: Network, observer_name: str = "L1_coordinate_wise"
    ) -> None:
        self.network = network
        self.observer_name = observer_name
        self.current_edge_values: Dict[Tuple[Any, Any], float] = {}
        self.current_face_values: Dict[Tuple[Any, Any, Any], float] = {}
        self.current_cochains: Dict[int, Dict[Tuple[Any, ...], float]] = {}
        self.degree_window: int = 1
        self.prior_degree_obligations: Dict[int, Tuple[float, float, float]] = {}
        self.step_history: List[DDCStepCert] = []
        self.lift_history: List[WindowLiftCert] = []
        self.current_bag: Optional[FingerprintedBag] = None

    def run_foundation(
        self, edge_values: Dict[Tuple[Any, Any], float]
    ) -> FoundationCert:
        """Algorithm 1: Initialize cochains and compute initial residuals."""
        self.current_edge_values = dict(edge_values)
        self.current_cochains[1] = {
            (k[0], k[1]): float(v) for k, v in edge_values.items()
        }

        res_fix = residual_after_gauge_fix(
            self.network, self.current_edge_values, method="l1"
        )
        phi1 = float(res_fix.residual_size)

        curls = curl(self.network, self.current_edge_values)
        gamma2 = float(sum(abs(v) for v in curls.values())) if curls else 0.0
        chi = phi1 if gamma2 < 1e-6 else 0.0

        h = hashlib.sha256()
        h.update(str(self.network.nodes).encode("utf-8"))
        h.update(str(self.network.edges).encode("utf-8"))
        if self.network.faces:
            h.update(str(self.network.faces).encode("utf-8"))
        if hasattr(self.network, "tetrahedra") and self.network.tetrahedra:
            h.update(str(self.network.tetrahedra).encode("utf-8"))
        h.update(self.observer_name.encode("utf-8"))
        carrier_hash = h.hexdigest()

        bag_data = {
            f"edge_{u}_{v}": f"{val:.6f}"
            for (u, v), val in sorted(self.current_edge_values.items())
        }
        self.current_bag = FingerprintedBag.from_mapping(
            name=f"state_deg_{self.degree_window}", data=bag_data
        )
        return FoundationCert(
            carrier_hash=carrier_hash,
            observer_name=self.observer_name,
            phi1=phi1,
            gamma2=gamma2,
            chi=chi,
            authority_effect="None",
        )

    def _apply_coexact_curl_step(
        self, gamma2_before: float
    ) -> Dict[str, float]:
        loss_ledger: Dict[str, float] = {}
        if not self.network.faces:
            return loss_ledger

        curls = curl(self.network, self.current_edge_values)
        candidate = dict(self.current_edge_values)
        for u, v, w in self.network.faces:
            face_curl = curls.get((u, v, w), 0.0)
            if abs(face_curl) < 1e-9:
                continue
            adj = face_curl / 3.0
            for a, b in ((u, v), (v, w), (w, u)):
                if (a, b) in candidate:
                    candidate[(a, b)] -= adj
                elif (b, a) in candidate:
                    candidate[(b, a)] += adj

        cand_curls = curl(self.network, candidate)
        cand_gamma2 = (
            float(sum(abs(v) for v in cand_curls.values())) if cand_curls else 0.0
        )
        self.current_edge_values = candidate
        is_monotonic = cand_gamma2 <= gamma2_before + 1e-12
        loss_ledger["curl_step_monotonic"] = 1.0 if is_monotonic else 0.0
        loss_ledger["curl_mass_canceled"] = float(max(0.0, gamma2_before - cand_gamma2))
        loss_ledger["delta_gamma2"] = float(cand_gamma2 - gamma2_before)
        return loss_ledger

    def step_ddc(
        self, move_type: str = "exact_d0"
    ) -> Tuple[DDCStepCert, Tuple[float, float, float]]:
        """Algorithm 2: Single DDC repair step (exact d0 gauge fix or coexact curl)."""
        if self.current_bag is None:
            raise RuntimeError("Must call run_foundation before step_ddc")
        if move_type not in _VALID_DDC_MOVES:
            raise ValueError(
                f"Unknown DDC move_type {move_type!r}; expected one of {sorted(_VALID_DDC_MOVES)}"
            )

        before_hash = self.current_bag.fingerprint()
        res_before = residual_after_gauge_fix(
            self.network, self.current_edge_values, method="l1"
        )
        phi1_before = float(res_before.residual_size)
        curls_before = curl(self.network, self.current_edge_values)
        gamma2_before = (
            float(sum(abs(v) for v in curls_before.values())) if curls_before else 0.0
        )

        loss_ledger: Dict[str, float] = {}
        if move_type == "exact_d0":
            self.current_edge_values = dict(res_before.residual)
            loss_ledger["gauge_potentials_removed"] = float(
                sum(abs(v) for v in res_before.potentials.values())
            )
        elif move_type == "coexact_curl":
            loss_ledger = self._apply_coexact_curl_step(gamma2_before)
        elif move_type == "multi_cycle_l1":
            res_multi = multi_cycle_l1_joint(self.network, self.current_edge_values)
            self.current_edge_values = dict(res_multi["residual"])
            loss_ledger["gauge_potentials_removed"] = float(
                sum(abs(v) for v in res_multi["potentials"].values())
            )
            loss_ledger["cycle_coeffs_removed"] = float(
                sum(abs(v) for v in res_multi["cycle_coeffs"].values())
            )

        res_after = residual_after_gauge_fix(
            self.network, self.current_edge_values, method="l1"
        )
        phi1_after = float(res_after.residual_size)
        curls_after = curl(self.network, self.current_edge_values)
        gamma2_after = (
            float(sum(abs(v) for v in curls_after.values())) if curls_after else 0.0
        )
        chi_after = phi1_after if gamma2_after < 1e-6 else 0.0

        bag_data = {
            f"edge_{u}_{v}": f"{val:.6f}"
            for (u, v), val in sorted(self.current_edge_values.items())
        }
        self.current_bag = FingerprintedBag.from_mapping(
            name=f"state_deg_{self.degree_window}_step_{len(self.step_history) + 1}",
            data=bag_data,
        )
        cert = DDCStepCert(
            before_hash=before_hash,
            after_hash=self.current_bag.fingerprint(),
            move_type=move_type,
            delta_phi1=phi1_after - phi1_before,
            delta_gamma2=gamma2_after - gamma2_before,
            loss_ledger=loss_ledger,
            authority_effect="None",
        )
        self.step_history.append(cert)
        return cert, (phi1_after, gamma2_after, chi_after)

    step = step_ddc

    def _lift_window(
        self,
        from_deg: int,
        to_deg: int,
        current_residuals: Tuple[float, float, float],
        gamma_kp1: float,
        tol: float,
        max_lifts: int,
    ) -> TerminationCert:
        if from_deg == 1:
            self.degree_window = to_deg
            tetrahedra = detect_tetrahedra(self.network)
            self.network = Network(
                nodes=self.network.nodes,
                edges=self.network.edges,
                faces=self.network.faces,
                tetrahedra=tuple(tetrahedra),
            )
            self.current_face_values = curl(self.network, self.current_edge_values)
            self.current_cochains[2] = {
                tuple(k): float(v) for k, v in self.current_face_values.items()
            }
            lifted = residual_triple_for_lift(
                self.network,
                degree=2,
                cochain_values=self.current_face_values,
                method="l1_gauge",
            )
            self.lift_history.append(
                WindowLiftCert(
                    from_degree=from_deg,
                    to_degree=to_deg,
                    num_higher_cells=len(tetrahedra),
                    lifted_residuals=lifted,
                    trigger_curvature_mass=gamma_kp1,
                    lift_kind="tetrahedra",
                    authority_effect="None",
                )
            )
            bag_data = {
                f"face_{u}_{v}_{w}": f"{val:.6f}"
                for (u, v, w), val in sorted(self.current_face_values.items())
            }
            self.current_bag = FingerprintedBag.from_mapping(
                name=f"state_deg_{self.degree_window}", data=bag_data
            )
            return self.lift_or_terminate(lifted, tol=tol, max_lifts=max_lifts)

        cells, lift_kind = discover_higher_cells_for_lift(
            self.network, from_degree=from_deg
        )
        self.degree_window = to_deg
        if not cells:
            self.lift_history.append(
                WindowLiftCert(
                    from_degree=from_deg,
                    to_degree=to_deg,
                    num_higher_cells=0,
                    lifted_residuals=current_residuals,
                    trigger_curvature_mass=gamma_kp1,
                    lift_kind="unsupported",
                    authority_effect="None",
                )
            )
            return TerminationCert(
                status=TerminationStatus.AUTHORIZATION_EXHAUSTED,
                final_residual=current_residuals,
                degree_window=self.degree_window,
                total_steps=len(self.step_history),
                algebraic_class_id=(
                    f"unsupported-lift:C^{from_deg}->C^{to_deg}:curvature_{gamma_kp1:.4f}"
                ),
                authority_effect="None",
            )

        lower_cochain = self.current_cochains.get(
            from_deg, {tuple(k): float(v) for k, v in self.current_face_values.items()}
        )
        higher_cochain = {
            cell: boundary_sum(cell, lower_cochain) for cell in cells
        }
        self.current_cochains[to_deg] = higher_cochain
        lifted = residual_triple_for_lift(
            self.network, degree=to_deg, cochain_values=higher_cochain, method="l1_gauge"
        )
        self.lift_history.append(
            WindowLiftCert(
                from_degree=from_deg,
                to_degree=to_deg,
                num_higher_cells=len(cells),
                lifted_residuals=lifted,
                trigger_curvature_mass=gamma_kp1,
                lift_kind=lift_kind,
                authority_effect="None",
            )
        )
        bag_data = {f"higher_cell_{i}": str(cell) for i, cell in enumerate(cells)}
        self.current_bag = FingerprintedBag.from_mapping(
            name=f"state_deg_{self.degree_window}", data=bag_data
        )
        return self.lift_or_terminate(lifted, tol=tol, max_lifts=max_lifts)

    def lift_or_terminate(
        self,
        current_residuals: Tuple[float, float, float],
        tol: float = 1e-6,
        max_lifts: int = 1,
    ) -> TerminationCert:
        """Algorithm 3: Evaluate degree fixed point and decide lift vs termination."""
        phi_k, gamma_kp1, chi_k = current_residuals
        all_prior_resolved = all(
            all(abs(x) < tol for x in res)
            for res in self.prior_degree_obligations.values()
        )

        if phi_k < tol and gamma_kp1 < tol and chi_k < tol:
            if all_prior_resolved:
                return TerminationCert(
                    status=TerminationStatus.SOLVED,
                    final_residual=current_residuals,
                    degree_window=self.degree_window,
                    total_steps=len(self.step_history),
                    algebraic_class_id="exact",
                    authority_effect="None",
                )
            return TerminationCert(
                status=TerminationStatus.TYPED_OBSTRUCTION,
                final_residual=current_residuals,
                degree_window=self.degree_window,
                total_steps=len(self.step_history),
                algebraic_class_id=(
                    f"prior-degree-obligation-unresolved:{self.prior_degree_obligations}"
                ),
                authority_effect="None",
            )

        if self.degree_window <= max_lifts:
            from_deg = self.degree_window
            self.prior_degree_obligations[from_deg] = current_residuals
            return self._lift_window(
                from_deg=from_deg,
                to_deg=from_deg + 1,
                current_residuals=current_residuals,
                gamma_kp1=gamma_kp1,
                tol=tol,
                max_lifts=max_lifts,
            )

        if gamma_kp1 < 1e-6 and chi_k > 1e-6:
            alg_class = f"closed-residual:harmonic_h1_norm_{chi_k:.4f}"
        else:
            alg_class = (
                f"open-obstruction:curvature_gamma_{self.degree_window + 1}_{gamma_kp1:.4f}"
            )
        return TerminationCert(
            status=TerminationStatus.TYPED_OBSTRUCTION,
            final_residual=current_residuals,
            degree_window=self.degree_window,
            total_steps=len(self.step_history),
            algebraic_class_id=alg_class,
            authority_effect="None",
        )


DiscreteDescentEngine = DDCEngine

__all__ = [
    "DDCEngine",
    "DDCStepCert",
    "DiscreteDescentEngine",
    "FoundationCert",
    "TerminationCert",
    "TerminationStatus",
    "WindowLiftCert",
]
