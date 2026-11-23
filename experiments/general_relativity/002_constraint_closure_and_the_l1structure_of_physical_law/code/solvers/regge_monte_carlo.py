"""4D Regge-Barbero-Immirzi Lattice Monte Carlo Solver Subsystem.

Conforms strictly to contract specification:
    urn:omega:math:solver:v1.0.0

AuthorityEffect: None.

Executes thermal Metropolis-Hastings sweeps over 4D simplicial block hinge valencies k_i
under the Regge-Barbero-Immirzi discrete action:
    S_{BI}^{(4D)} = sum_i A_i * ( epsilon_i^{(4D)} + (1 / gamma) * sin(epsilon_i^{(4D)}) )
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Tuple
import numpy as np

try:
    from universe_anomalonica.omega_engine.solver.solver import (
        BaseSolver,
        SolverCertificate,
        SolverInput,
        SolverOutput,
    )
except ImportError:
    from .solver import (
        BaseSolver,
        SolverCertificate,
        SolverInput,
        SolverOutput,
    )


def compute_hinge_action(
    k: int,
    area: float = 1.0,
    immirzi_gamma: float = 0.274066,
) -> float:
    """Compute 4D Regge-Barbero-Immirzi action for a single hinge with valency k."""
    theta_hyper = math.acos(0.25)  # arccos(1/4) ~ 1.318116 rad
    epsilon = 2.0 * math.pi - k * theta_hyper
    return area * (epsilon + (1.0 / max(1e-6, immirzi_gamma)) * math.sin(epsilon))


def run_regge_monte_carlo_simulation(
    n_hinges: int = 50,
    n_steps: int = 2000,
    beta: float = 1.0,
    immirzi_gamma: float = 0.274066,
    seed: int = 42,
) -> Dict[str, Any]:
    """Execute Metropolis-Hastings thermal simulation of 4D Regge hinge valencies."""
    np.random.seed(seed)
    # Initialize hinges with random initial valencies k in [3, 7]
    valencies = np.random.randint(3, 8, size=n_hinges)
    areas = np.ones(n_hinges)

    current_actions = np.array([
        compute_hinge_action(k, area, immirzi_gamma)
        for k, area in zip(valencies, areas)
    ])
    total_action = float(np.sum(current_actions))

    valency_history = []
    action_history = []
    n_accepted = 0

    for step in range(n_steps):
        # Pick random hinge
        idx = np.random.randint(0, n_hinges)
        current_k = valencies[idx]

        # Propose step delta_k in {-1, +1} with boundaries in [3, 8]
        delta_k = np.random.choice([-1, 1])
        proposed_k = current_k + delta_k
        if proposed_k < 3 or proposed_k > 8:
            continue

        proposed_action = compute_hinge_action(proposed_k, areas[idx], immirzi_gamma)
        delta_s = proposed_action - current_actions[idx]

        # Metropolis-Hastings acceptance rule
        if delta_s <= 0 or np.random.rand() < math.exp(-beta * delta_s):
            valencies[idx] = proposed_k
            total_action += delta_s
            current_actions[idx] = proposed_action
            n_accepted += 1

        if step % 10 == 0:
            valency_history.append(int(valencies[idx]))
            action_history.append(total_action)

    mean_valency = float(np.mean(valencies))
    valency_counts = {int(k): int(np.sum(valencies == k)) for k in range(3, 9)}
    acceptance_rate = n_accepted / max(1, n_steps)

    return {
        "n_hinges": n_hinges,
        "n_steps": n_steps,
        "beta": beta,
        "acceptance_rate": acceptance_rate,
        "final_mean_valency": mean_valency,
        "valency_counts": valency_counts,
        "final_total_action": total_action,
        "mean_action_per_hinge": total_action / max(1, n_hinges),
        "authority_effect": "None",
    }


class ReggeMonteCarloSolverAdapter(BaseSolver):
    """Adapter wrapping 4D Regge-Barbero-Immirzi Lattice Monte Carlo simulation."""

    def __init__(self, solver_id: str = "regge_monte_carlo"):
        super().__init__(
            solver_id=solver_id,
            category="LatticeMonteCarlo",
            solver_version="v1.0.0",
        )

    def solve(self, solver_input: SolverInput) -> SolverOutput:
        data = solver_input.data or solver_input.parameters or {}
        n_hinges = int(data.get("n_hinges", 50))
        n_steps = int(data.get("n_steps", 2000))
        beta = float(data.get("beta", 1.0))
        immirzi_gamma = float(data.get("immirzi_gamma", 0.274066))
        seed = int(data.get("seed", 42))

        mc_res = run_regge_monte_carlo_simulation(
            n_hinges=n_hinges,
            n_steps=n_steps,
            beta=beta,
            immirzi_gamma=immirzi_gamma,
            seed=seed,
        )

        cert_bytes = json.dumps(mc_res, sort_keys=True, default=str).encode("utf-8")
        cert_hash = hashlib.sha256(cert_bytes).hexdigest()

        output = SolverOutput(
            problem_id=solver_input.problem_id,
            solver_id=self.solver_id,
            status="SOLVED",
            residual_mass=float(mc_res.get("final_total_action", 0.0)),
            residual_vector=[float(mc_res.get("mean_action_per_hinge", 0.0))],
            certificate=SolverCertificate(
                certificate_type="MONTE_CARLO_EQUILIBRIUM",
                witness_data=mc_res,
                is_valid=True,
                certificate_hash=cert_hash,
            ),
            metadata=mc_res,
            authority_effect="EvidenceOnly",
        )
        return output


__all__ = [
    "compute_hinge_action",
    "run_regge_monte_carlo_simulation",
    "ReggeMonteCarloSolverAdapter",
]
