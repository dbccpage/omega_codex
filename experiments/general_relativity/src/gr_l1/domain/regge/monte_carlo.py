"""4D Regge-Barbero-Immirzi Lattice Monte Carlo Solver Subsystem.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any, Dict, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class SolverCertificate:
    """Immutable Monte Carlo sampling receipt certificate."""

    certificate_type: str
    witness_data: Mapping[str, Any]
    is_valid: bool
    certificate_hash: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "witness_data", MappingProxyType(dict(self.witness_data)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverCertificate):
            return False
        return (
            self.certificate_type == other.certificate_type
            and dict(self.witness_data) == dict(other.witness_data)
            and self.is_valid == other.is_valid
            and self.certificate_hash == other.certificate_hash
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.certificate_type,
                self.is_valid,
                self.certificate_hash,
                tuple(sorted((k, repr(v)) for k, v in self.witness_data.items())),
            )
        )


@dataclass(frozen=True)
class SolverInput:
    """Immutable solver input envelope for Regge Monte Carlo runs."""

    problem_id: str
    category: str = "LatticeMonteCarlo"
    data: Mapping[str, Any] | None = None
    parameters: Mapping[str, Any] | None = None

    def __post_init__(self) -> None:
        if self.data is not None:
            object.__setattr__(self, "data", MappingProxyType(dict(self.data)))
        if self.parameters is not None:
            object.__setattr__(
                self, "parameters", MappingProxyType(dict(self.parameters))
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverInput):
            return False
        d_self = dict(self.data) if self.data is not None else None
        d_other = dict(other.data) if other.data is not None else None
        p_self = dict(self.parameters) if self.parameters is not None else None
        p_other = dict(other.parameters) if other.parameters is not None else None
        return (self.problem_id, self.category, d_self, p_self) == (
            other.problem_id,
            other.category,
            d_other,
            p_other,
        )

    def __hash__(self) -> int:
        d_key = (
            tuple(sorted((k, repr(v)) for k, v in self.data.items()))
            if self.data is not None
            else None
        )
        p_key = (
            tuple(sorted((k, repr(v)) for k, v in self.parameters.items()))
            if self.parameters is not None
            else None
        )
        return hash((self.problem_id, self.category, d_key, p_key))


@dataclass(frozen=True)
class SolverOutput:
    """Immutable solver output record for Regge Monte Carlo runs."""

    problem_id: str
    solver_id: str
    status: str
    residual_mass: float
    residual_vector: Tuple[float, ...]
    certificate: SolverCertificate
    metadata: Mapping[str, Any]
    authority_effect: str

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "residual_vector",
            tuple(float(x) for x in self.residual_vector),
        )
        object.__setattr__(self, "metadata", MappingProxyType(dict(self.metadata)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverOutput):
            return False
        return (
            self.problem_id == other.problem_id
            and self.solver_id == other.solver_id
            and self.status == other.status
            and self.residual_mass == other.residual_mass
            and self.residual_vector == other.residual_vector
            and self.certificate == other.certificate
            and dict(self.metadata) == dict(other.metadata)
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        meta_key = tuple(sorted((k, repr(v)) for k, v in self.metadata.items()))
        return hash(
            (
                self.problem_id,
                self.solver_id,
                self.status,
                self.residual_mass,
                self.residual_vector,
                self.certificate,
                meta_key,
                self.authority_effect,
            )
        )


def compute_hinge_action(
    k: int,
    area: float = 1.0,
    immirzi_gamma: float = 0.274066,
) -> float:
    """Compute 4D Regge-Barbero-Immirzi action for a single hinge with valency k."""
    theta_hyper = math.acos(0.25)
    epsilon = 2.0 * math.pi - k * theta_hyper
    return area * (epsilon + (1.0 / max(1e-6, immirzi_gamma)) * math.sin(epsilon))


def analytical_boltzmann_distribution(
    beta: float = 1.0,
    immirzi_gamma: float = 0.274066,
    k_range: Sequence[int] = (3, 4, 5, 6, 7, 8),
) -> Dict[int, float]:
    """Exact finite Boltzmann distribution over uncoupled 4D hinge valencies."""
    weights = {
        k: math.exp(
            -beta * compute_hinge_action(k, area=1.0, immirzi_gamma=immirzi_gamma)
        )
        for k in k_range
    }
    z = sum(weights.values())
    return {k: float(w / z) for k, w in weights.items()}


def run_regge_monte_carlo_simulation(
    n_hinges: int = 50,
    n_steps: int = 2000,
    beta: float = 1.0,
    immirzi_gamma: float = 0.274066,
    seed: int = 42,
) -> Dict[str, Any]:
    """Execute Metropolis-Hastings simulation of 4D Regge hinge valencies."""
    rng = np.random.RandomState(seed)
    valencies = rng.randint(3, 8, size=n_hinges)
    areas = np.ones(n_hinges)

    current_actions = np.array(
        [
            compute_hinge_action(int(k), float(area), immirzi_gamma)
            for k, area in zip(valencies, areas, strict=True)
        ]
    )
    total_action = float(np.sum(current_actions))
    n_accepted = 0

    for _ in range(n_steps):
        idx = int(rng.randint(0, n_hinges))
        current_k = int(valencies[idx])
        delta_k = int(rng.choice([-1, 1]))
        proposed_k = current_k + delta_k
        if proposed_k < 3 or proposed_k > 8:
            continue

        proposed_action = compute_hinge_action(
            proposed_k, float(areas[idx]), immirzi_gamma
        )
        delta_s = proposed_action - float(current_actions[idx])
        if delta_s <= 0 or float(rng.rand()) < math.exp(-beta * delta_s):
            valencies[idx] = proposed_k
            total_action += delta_s
            current_actions[idx] = proposed_action
            n_accepted += 1

    mean_valency = float(np.mean(valencies))
    valency_counts = {int(k): int(np.sum(valencies == k)) for k in range(3, 9)}
    p_analytical = analytical_boltzmann_distribution(
        beta=beta, immirzi_gamma=immirzi_gamma
    )
    empirical_dist = {k: valency_counts[k] / len(valencies) for k in range(3, 9)}
    tv_distance = 0.5 * sum(
        abs(empirical_dist[k] - p_analytical[k]) for k in range(3, 9)
    )
    acceptance_rate = n_accepted / max(1, n_steps)
    budget_heuristic_reached = bool(n_steps >= 3 * n_hinges and n_steps > 0)

    return {
        "n_hinges": n_hinges,
        "n_steps": n_steps,
        "beta": beta,
        "acceptance_rate": acceptance_rate,
        "final_mean_valency": mean_valency,
        "valency_counts": valency_counts,
        "empirical_distribution": empirical_dist,
        "analytical_distribution": p_analytical,
        "total_variation_distance": float(tv_distance),
        "final_total_action": total_action,
        "total_action": total_action,
        "mean_action_per_hinge": total_action / max(1, n_hinges),
        "budget_heuristic_reached": budget_heuristic_reached,
        "has_adequate_sampling": budget_heuristic_reached,
        "equilibrium_certified": False,
        "convergence_status": "BUDGET_HEURISTIC_ONLY_UNVERIFIED_EQUILIBRIUM",
        "equilibrium_assertion": "NOT_CERTIFIED_BUDGET_HEURISTIC_ONLY",
        "authority_effect": "None",
    }


class ReggeMonteCarloSolverAdapter:
    """Standalone adapter wrapping 4D Regge-Barbero-Immirzi Monte Carlo simulation."""

    def __init__(self, solver_id: str = "regge_monte_carlo") -> None:
        self.solver_id = solver_id
        self.category = "LatticeMonteCarlo"
        self.solver_version = "v1.0.0"

    def solve(self, solver_input: SolverInput) -> SolverOutput:
        data = solver_input.data or solver_input.parameters or {}
        n_hinges = int(data.get("n_hinges", 50))
        n_steps = int(data.get("n_steps", 2000))
        beta = float(data.get("beta", 1.0))
        immirzi_gamma = float(data.get("immirzi_gamma", 0.274066))
        seed = int(data.get("seed", 42))

        if n_steps <= 0:
            cert_bytes = json.dumps({"error": "No sampling steps"}, sort_keys=True).encode(
                "utf-8"
            )
            cert_hash = hashlib.sha256(cert_bytes).hexdigest()
            return SolverOutput(
                problem_id=solver_input.problem_id,
                solver_id=self.solver_id,
                status="NO_SAMPLING",
                residual_mass=1.0,
                residual_vector=(1.0,),
                certificate=SolverCertificate(
                    certificate_type="MONTE_CARLO_SAMPLING_RECEIPT",
                    witness_data={"n_steps": 0, "sampling_status": "NO_STEPS"},
                    is_valid=False,
                    certificate_hash=cert_hash,
                ),
                metadata={"n_steps": 0, "total_action": 0.0},
                authority_effect="EvidenceOnly",
            )

        mc_res = run_regge_monte_carlo_simulation(
            n_hinges=n_hinges,
            n_steps=n_steps,
            beta=beta,
            immirzi_gamma=immirzi_gamma,
            seed=seed,
        )
        cert_bytes = json.dumps(mc_res, sort_keys=True, default=str).encode("utf-8")
        cert_hash = hashlib.sha256(cert_bytes).hexdigest()
        is_adequate = bool(mc_res.get("budget_heuristic_reached", False))
        status = "SOLVED" if is_adequate else "SAMPLING_COMPLETED_NOT_EQUILIBRATED"
        tv_dist = float(mc_res.get("total_variation_distance", 0.0))

        return SolverOutput(
            problem_id=solver_input.problem_id,
            solver_id=self.solver_id,
            status=status,
            residual_mass=tv_dist,
            residual_vector=(tv_dist,),
            certificate=SolverCertificate(
                certificate_type="MONTE_CARLO_SAMPLING_RECEIPT",
                witness_data={
                    "sampling_data": mc_res,
                    "budget_heuristic_met": is_adequate,
                    "equilibrium_certified": False,
                    "convergence_status": mc_res["convergence_status"],
                    "statistical_assessment": (
                        "Finite MCMC sample trajectory, data identity hashed; "
                        "equilibrium not formally certified."
                    ),
                },
                is_valid=is_adequate,
                certificate_hash=cert_hash,
            ),
            metadata=mc_res,
            authority_effect="EvidenceOnly",
        )


__all__ = [
    "ReggeMonteCarloSolverAdapter",
    "SolverCertificate",
    "SolverInput",
    "SolverOutput",
    "analytical_boltzmann_distribution",
    "compute_hinge_action",
    "run_regge_monte_carlo_simulation",
]
