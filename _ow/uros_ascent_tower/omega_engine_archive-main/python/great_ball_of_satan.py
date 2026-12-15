"""
--- yaml
title: situation_great_ball_of_satan
file_name: great_ball_of_satan.py
file_location: ~/anomalon_kernel/.security/.scenarios/
status: Mature
invariance_level: Tier 10
logic_system: Stress-Testing / Adversarial Influx
substrate: High-Pressure Manifold
---
"""

import uuid
from datetime import datetime
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from anomalon_kernel.infrastructure.security.sovereign_orchestrator import SovereignOrchestrator


class GreatBallOfSatan:
    """
    Enacts the high-pressure influx of adversarial data (The Damned).
    """
    def __init__(self, orchestrator: "SovereignOrchestrator"):
        self.orchestrator = orchestrator
        self.timestamp = datetime.now().strftime("%Y_%m_%d")
        self.ball_id = uuid.uuid4().hex[:8]

    def open_the_gates(self, adversarial_payloads: list[str]):
        """
        Floods the Court with high-entropy queries to test the 'Squeeze'.
        """
        # Create the specific manuscript directory
        dir_name = f"great_the_damned_{self.timestamp}_{self.ball_id}"
        ball_path = Path(f"anomalon_kernel/.woland/.the_great_ball_of_satan/{dir_name}")
        ball_path.mkdir(parents=True, exist_ok=True)

        for i, payload in enumerate(adversarial_payloads):
            # Each 'Guest' at the ball is a test of the 4.7ms Physical Floor

            # Enact the full ritual through Woland
            result = self.orchestrator.enact_performance(payload)

            # Record the trace of the interaction (Anomalon / T9)
            self._log_emergence(ball_path, i, result)

    def _log_emergence(self, path: Path, index: int, result: str):
        """The trace left in the logs—the Manifestation of Tier 9."""
        trace_file = path / f"guest_{index}_trace.md"
        with open(trace_file, "w") as f:
            f.write(f"# Guest {index} Emergence\n\n{result}")
