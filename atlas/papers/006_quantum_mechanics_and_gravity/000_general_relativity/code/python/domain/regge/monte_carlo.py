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


def _require_real_number(value: object, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{name} must be a real number (not bool)")
    out = float(value)
    if not math.isfinite(out):
        raise ValueError(f"{name} must be finite")
    return out


def _require_int(value: object, name: str, *, minimum: int = 0) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be an integer (not bool)")
    if value < minimum:
        raise ValueError(f"{name} must be >= {minimum}")
    return value


def compute_hinge_action(
    k: int,
    area: float = 1.0,
    immirzi_gamma: float = 0.274066,
) -> float:
    """Compute 4D Regge-Barbero-Immirzi action for a single hinge with valency k."""
    k_int = _require_int(k, "k", minimum=1)
    area_val = _require_real_number(area, "area")
    gamma_val = _require_real_number(immirzi_gamma, "immirzi_gamma")
    if area_val <= 0.0:
        raise ValueError("area must be strictly positive")
    if gamma_val <= 0.0:
        raise ValueError("immirzi_gamma must be strictly positive")
    theta_hyper = math.acos(0.25)
    epsilon = 2.0 * math.pi - k_int * theta_hyper
    return area_val * (epsilon + (1.0 / gamma_val) * math.sin(epsilon))


def analytical_boltzmann_distribution(
    beta: float = 1.0,
    immirzi_gamma: float = 0.274066,
    k_range: Sequence[int] = (3, 4, 5, 6, 7, 8),
) -> Dict[int, float]:
    """Exact finite Boltzmann distribution over uncoupled 4D hinge valencies."""
    beta_val = _require_real_number(beta, "beta")
    if beta_val < 0.0:
        raise ValueError("beta must be non-negative")
    gamma_val = _require_real_number(immirzi_gamma, "immirzi_gamma")
    if gamma_val <= 0.0:
        raise ValueError("immirzi_gamma must be strictly positive")
    if not k_range:
        raise ValueError("k_range must be non-empty")
    weights = {
        k: math.exp(
            -beta_val * compute_hinge_action(k, area=1.0, immirzi_gamma=gamma_val)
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
    """Execute Metropolis-Hastings simulation of uncoupled 1-site 4D hinge valencies."""
    n_hinges_val = _require_int(n_hinges, "n_hinges", minimum=1)
    n_steps_val = _require_int(n_steps, "n_steps", minimum=0)
    beta_val = _require_real_number(beta, "beta")
    if beta_val < 0.0:
        raise ValueError("beta must be non-negative")
    gamma_val = _require_real_number(immirzi_gamma, "immirzi_gamma")
    if gamma_val <= 0.0:
        raise ValueError("immirzi_gamma must be strictly positive")
    seed_val = _require_int(seed, "seed", minimum=0)

    rng = np.random.RandomState(seed_val)
    valencies = rng.randint(3, 8, size=n_hinges_val)
    areas = np.ones(n_hinges_val)

    current_actions = np.array(
        [
            compute_hinge_action(int(k), float(area), gamma_val)
            for k, area in zip(valencies, areas, strict=True)
        ]
    )
    total_action = float(np.sum(current_actions))
    n_accepted = 0

    for _ in range(n_steps_val):
        idx = int(rng.randint(0, n_hinges_val))
        current_k = int(valencies[idx])
        delta_k = int(rng.choice([-1, 1]))
        proposed_k = current_k + delta_k
        if proposed_k < 3 or proposed_k > 8:
            continue

        proposed_action = compute_hinge_action(
            proposed_k, float(areas[idx]), gamma_val
        )
        delta_s = proposed_action - float(current_actions[idx])
        if delta_s <= 0 or float(rng.rand()) < math.exp(-beta_val * delta_s):
            valencies[idx] = proposed_k
            total_action += delta_s
            current_actions[idx] = proposed_action
            n_accepted += 1

    mean_valency = float(np.mean(valencies))
    valency_counts = {int(k): int(np.sum(valencies == k)) for k in range(3, 9)}
    p_analytical = analytical_boltzmann_distribution(
        beta=beta_val, immirzi_gamma=gamma_val
    )
    empirical_dist = {k: valency_counts[k] / len(valencies) for k in range(3, 9)}
    tv_distance = 0.5 * sum(
        abs(empirical_dist[k] - p_analytical[k]) for k in range(3, 9)
    )
    acceptance_rate = n_accepted / max(1, n_steps_val)
    budget_heuristic_reached = bool(n_steps_val >= 3 * n_hinges_val and n_steps_val > 0)

    return {
        "n_hinges": n_hinges_val,
        "n_steps": n_steps_val,
        "beta": beta_val,
        "acceptance_rate": acceptance_rate,
        "final_mean_valency": mean_valency,
        "valency_counts": valency_counts,
        "empirical_distribution": empirical_dist,
        "analytical_distribution": p_analytical,
        "total_variation_distance": float(tv_distance),
        "final_total_action": total_action,
        "total_action": total_action,
        "mean_action_per_hinge": total_action / max(1, n_hinges_val),
        "budget_heuristic_reached": budget_heuristic_reached,
        "has_adequate_sampling": budget_heuristic_reached,
        "equilibrium_certified": False,
        "model_scope": "uncoupled_1site_k_in_3_to_8_not_4d_simplicial_mc",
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
        try:
            n_hinges = _require_int(data.get("n_hinges", 50), "n_hinges", minimum=1)
            n_steps = _require_int(data.get("n_steps", 2000), "n_steps", minimum=0)
            beta = _require_real_number(data.get("beta", 1.0), "beta")
            immirzi_gamma = _require_real_number(
                data.get("immirzi_gamma", 0.274066), "immirzi_gamma"
            )
            seed = _require_int(data.get("seed", 42), "seed", minimum=0)
            if beta < 0.0 or immirzi_gamma <= 0.0:
                raise ValueError("beta must be >= 0 and immirzi_gamma must be > 0")
        except ValueError as exc:
            err_payload = {"error": str(exc), "equilibrium_certified": False}
            cert_bytes = json.dumps(err_payload, sort_keys=True).encode("utf-8")
            cert_hash = hashlib.sha256(cert_bytes).hexdigest()
            return SolverOutput(
                problem_id=solver_input.problem_id,
                solver_id=self.solver_id,
                status="INVALID_INPUT",
                residual_mass=1.0,
                residual_vector=(1.0,),
                certificate=SolverCertificate(
                    certificate_type="MONTE_CARLO_SAMPLING_RECEIPT",
                    witness_data=err_payload,
                    is_valid=False,
                    certificate_hash=cert_hash,
                ),
                metadata=err_payload,
                authority_effect="None",
            )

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
                    witness_data={
                        "n_steps": 0,
                        "sampling_status": "NO_STEPS",
                        "equilibrium_certified": False,
                    },
                    is_valid=False,
                    certificate_hash=cert_hash,
                ),
                metadata={"n_steps": 0, "total_action": 0.0},
                authority_effect="None",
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
        equilibrium_certified = bool(mc_res.get("equilibrium_certified", False))
        status = (
            "SAMPLING_BUDGET_REACHED_UNVERIFIED"
            if is_adequate
            else "SAMPLING_COMPLETED_NOT_EQUILIBRATED"
        )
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
                    "equilibrium_certified": equilibrium_certified,
                    "model_scope": mc_res["model_scope"],
                    "convergence_status": mc_res["convergence_status"],
                    "statistical_assessment": (
                        "Finite uncoupled 1-site MCMC sample trajectory, data identity hashed; "
                        "equilibrium not formally certified."
                    ),
                },
                is_valid=equilibrium_certified,
                certificate_hash=cert_hash,
            ),
            metadata=mc_res,
            authority_effect="None",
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
