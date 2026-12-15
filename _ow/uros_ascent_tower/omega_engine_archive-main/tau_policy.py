from typing import Sequence
from omega_epk.core import ComposedPath
from omega_epk.simulation import simulate_tau_paths


def run_tau_simulation(n: int = 1000, seed: int = 7) -> Sequence[ComposedPath]:
    return simulate_tau_paths(n=n, seed=seed)
