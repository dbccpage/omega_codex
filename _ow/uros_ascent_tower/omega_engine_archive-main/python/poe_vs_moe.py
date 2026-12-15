from typing import Any
from omega_epk.simulation import (
    simulate_poe_moe_paths,
)


def run_poe_moe(n: int = 1000, seed: int = 7) -> dict[str, Any]:
    return simulate_poe_moe_paths(n=n, seed=seed)
