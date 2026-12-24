from typing import Sequence
from omega_epk.core import ComposedPath
from omega_epk.simulation import simulate_hwe_paths


def run_hwe_simulation(n: int = 1000, seed: int = 7) -> Sequence[ComposedPath]:
    return simulate_hwe_paths(n=n, seed=seed)
