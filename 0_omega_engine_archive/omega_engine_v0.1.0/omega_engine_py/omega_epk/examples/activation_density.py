from typing import Any
from omega_epk.simulation import (
    activation_density_curve,
)


def run_activation_reversal(seed: int = 7) -> list[dict[str, Any]]:
    del seed  # deterministic fixture curve in POC0
    return activation_density_curve()
