"""
--- yaml
title: council_chamber
file_name: council_chamber.py
file_location: ~/anomalon/anomalon_kernel/frontend/ui/council_chamber.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
---
title: The Council Chamber
description: Interactive UI where users propose workflows, and The Jester critiques them to drive evolution.
version: 1.0
type: ui
status: operational
---
"""

import asyncio
import logging

# ABSORBED: EvolutionEngine → OmegaEngine.measure_evolution()
from anomalon_kernel.omega_py.omega_engine.python.omega_engine import OmegaEngine

# Setup Logging
logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("CouncilChamber")

class Jester:
    """The Adversary. Challenges user requests to ensure robustness."""
    def critique(self, user_request: str) -> str:
        # Simple heuristic for now. Future: LLM.
        if "simple" in user_request.lower():
            return "Simple? Entropy laughs at 'simple'. Why not make it robust? Why not 1000 steps of verification instead of one?"
        if "fast" in user_request.lower():
            return "Fast is just a synonym for 'careless'. Do you want it fast, or do you want it Sovereign?"
        if "workflow" in user_request.lower():
            return "Another workflow? We have timelines collapsing and you want to shuffle papers? Fine. But it must be self-healing."
        return "Interesting. But have you considered the topological implications of that request? It smells... fragile."

class Monkey:
    """The Generator. Expands possibilities."""
    def expand(self, user_request: str) -> str:
        return f"We could build '{user_request}'... OR `{' '.join(reversed(user_request.split()))}` in 5D space! What if we added a neural lattice to it?"

class Sentinel:
    """The Compressor. Finalizes the plan."""
    def compress(self, critique: str, expansion: str) -> str:
        return "Sufficient noise. The path is clear: We build the robust version."

import re
from pathlib import Path


class CouncilChamber:
    def __init__(self):
        self.jester = Jester()
        self.monkey = Monkey()
        self.sentinel = Sentinel()
        self.omega = OmegaEngine()

    def _extract_target(self, user_input: str) -> Optional[Path]:
        # Simple regex for .py files
        match = re.search(r'\b[\w\-\\/]+\.py\b', user_input)
        if match:
            return Path(match.group(0))
        return None

    async def open_session(self):
        print("\n=== THE COUNCIL CHAMBER ===")
        print("Type 'exit' to close the session.\n")

        while True:
            try:
                user_input = input("\n[USER] > ").strip()
            except EOFError:
                break

            if not user_input or user_input.lower() in ("exit", "quit"):
                print("[SYSTEM] Session Closed.")
                break

            # 1. The Jester Attacks
            print(f"\n[JESTER] 🃏 {self.jester.critique(user_input)}")

            # 2. Extract Target
            target = self._extract_target(user_input)

            if target:
                if target.exists():
                     print(f"[SENTINEL] 🛡️ Target Acquired: {target}")
                     print("[SYSTEM] ⚙️ Invoking Omega Engine...")

                     result = self.omega.measure_evolution(target)
                     if result.is_ok:
                         data = result.value
                         print(f"[OMEGA] 💎 Verdict: {data.get('verdict', 'unknown')} | Fitness: {data.get('fitness', 0):.2f} | Novelty: {data.get('novelty', 0):.2f}")
                     else:
                         print(f"[OMEGA] ⚠️ Error: {result.error}")
                else:
                     print(f"[SENTINEL] ⚠️ Target {target} not found in reality. Hallucination?")
            else:
                 print("[SYSTEM] No specific file target identified. discussing abstract topology.")

if __name__ == "__main__":
    chamber = CouncilChamber()
    try:
        asyncio.run(chamber.open_session())
    except KeyboardInterrupt:
        print("\n[SYSTEM] Session Interrupted.")
