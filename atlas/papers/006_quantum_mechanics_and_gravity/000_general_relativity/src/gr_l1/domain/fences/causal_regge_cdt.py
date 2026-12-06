"""SP5d: Quadratic-penalty spike-suppression fixture.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np

THETA_4D = math.acos(0.25)
GAMMA_BI = 0.274066


def bare_action_density(k: int, gamma: float = GAMMA_BI) -> float:
    """Bare 4D Barbero-Immirzi action density: s(k) = eps(k) + (1/gamma) sin(eps(k))."""
    eps = 2 * math.pi - k * THETA_4D
    return eps + (1.0 / gamma) * math.sin(eps)


def causal_slice_penalty(
    k: int, lambda_causal: float = 1.5, k_slice: int = 6
) -> float:
    """Declared quadratic penalty S_penalty(k) = lambda * (k - k_slice)^2."""
    return lambda_causal * float((k - k_slice) ** 2)


def effective_causal_action(
    k: int,
    lambda_causal: float = 1.5,
    gamma: float = GAMMA_BI,
) -> float:
    """Effective action S_eff(k) = s(k) + S_causal(k)."""
    return bare_action_density(k, gamma) + causal_slice_penalty(k, lambda_causal)


def compare_action_profiles(k_max: int = 20, lambda_causal: float = 1.5) -> dict[str, Any]:
    """Compare bare vs penalized action profiles for k in [3, k_max]."""
    ks = list(range(3, k_max + 1))
    bare = [bare_action_density(k) for k in ks]
    causal = [effective_causal_action(k, lambda_causal) for k in ks]

    min_bare_k = ks[int(np.argmin(bare))]
    min_causal_k = ks[int(np.argmin(causal))]
    return {
        "ks": ks,
        "bare_actions": bare,
        "causal_actions": causal,
        "bare_minimum_k": min_bare_k,
        "causal_minimum_k": min_causal_k,
        "bare_plunges": bare[-1] < bare[3],
        "causal_stabilized": min_causal_k == 6,
    }


def mcmc_causal_comparison(
    n_steps: int = 50_000,
    k_range: tuple[int, int] = (3, 20),
    lambda_causal: float = 1.5,
    beta: float = 1.0,
    seed: int = 42,
) -> dict[str, Any]:
    """Run Metropolis-Hastings MCMC comparing bare vs penalized ensembles."""
    if n_steps <= 0:
        raise ValueError(f"n_steps must be positive, got {n_steps}")
    k_min, k_max = k_range
    if k_min > k_max:
        raise ValueError(f"Invalid k_range {k_range}: k_min > k_max")

    def run_mcmc(is_causal: bool) -> dict[int, float]:
        rng = np.random.default_rng(seed)
        k = max(k_min, min(6, k_max))
        visits = {kv: 0 for kv in range(k_min, k_max + 1)}

        def get_s(kv: int) -> float:
            return (
                effective_causal_action(kv, lambda_causal)
                if is_causal
                else bare_action_density(kv)
            )

        current_s = get_s(k)
        for _ in range(n_steps):
            k_prop = int(rng.integers(k_min, k_max + 1))
            s_prop = get_s(k_prop)
            delta_s = s_prop - current_s
            if delta_s <= 0 or float(rng.random()) < math.exp(-beta * delta_s):
                k = k_prop
                current_s = s_prop
            visits[k] += 1

        total = sum(visits.values())
        return {kv: visits[kv] / total for kv in visits}

    unconstrained_fracs = run_mcmc(is_causal=False)
    causal_fracs = run_mcmc(is_causal=True)

    k6_unconstrained = unconstrained_fracs.get(6, 0.0)
    k6_causal = causal_fracs.get(6, 0.0)
    runaway_unconstrained = sum(
        unconstrained_fracs[k] for k in range(max(10, k_min), k_max + 1)
    )
    runaway_causal = sum(causal_fracs[k] for k in range(max(10, k_min), k_max + 1))

    return {
        "k_range": k_range,
        "n_steps": n_steps,
        "lambda_causal": lambda_causal,
        "unconstrained_k6_fraction": k6_unconstrained,
        "causal_k6_fraction": k6_causal,
        "unconstrained_runaway_fraction": runaway_unconstrained,
        "causal_runaway_fraction": runaway_causal,
        "spike_suppressed": k6_causal > 0.70,
        "runaway_eliminated": runaway_causal < 0.05,
    }


__all__ = [
    "GAMMA_BI",
    "THETA_4D",
    "bare_action_density",
    "causal_slice_penalty",
    "compare_action_profiles",
    "effective_causal_action",
    "mcmc_causal_comparison",
]
