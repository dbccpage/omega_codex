"""
--- yaml
title: grand_codex
file_name: codex.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Goo (Sovereign)
invariance_level: Tier 14 (Constitutional)
logic_system: Diamond Lambda Calculus (301-350)
substrate: Python
---
"""

"""
The Grand Codex (Lambdas 301-350).
The Sovereign Rulebook for Kernel Selection.

Role:
1.  **Lambda 301 (Symmetry Breaking)**: Detect Paradox -> Route to WarEngine.
2.  **Lambda 310 (Diamond Routing)**: Detect Code -> Route to DiamondPress.
3.  **Lambda 350 (Final Observability)**: Detect Crash -> Route to SymmetryHunter.

This engine does not EXECUTE the logic; it SELECTS the path.
"""

from enum import Enum, auto
from typing import Any, Dict


class KernelType(Enum):
    WAR_ENGINE = auto()      # For Paradoxes/Conflict
    DIAMOND_PRESS = auto()   # For Code Generation
    SYMMETRY_HUNTER = auto() # For Audits/Witnessing
    UNKNOWN = auto()

class GrandCodex:
    """
    The Constitutional Router.
    """

    def consult(self, intent: str, context:  Dict[str, Any]) -> KernelType:
        """
        Consult the Codex to determine the correct Kernel.
        Implements Lambdas 301-350.
        """
        intent_lower = intent.lower()

        # Lambda 350: Final Observability (High Priority)
        # If system is crashing or auditing, prioritizing witnessing.
        if "witness" in intent_lower or "audit" in intent_lower or "crash" in intent_lower:
            return KernelType.SYMMETRY_HUNTER

        # Lambda 301: Symmetry Breaking (Paradox Resolution)
        # If conflict, argument, or "break symmetry" is requested.
        if "conflict" in intent_lower or "break symmetry" in intent_lower or "paradox" in intent_lower:
            return KernelType.WAR_ENGINE

        # Lambda 310: Diamond Routing (Code Crystallization)
        # If requested to write code, implement feature, or crystallize.
        if "code" in intent_lower or "implement" in intent_lower or "crystallize" in intent_lower or "press" in intent_lower:
            return KernelType.DIAMOND_PRESS

        # Default Fallback (could be improved)
        return KernelType.UNKNOWN

# Singleton
CODEX = GrandCodex()
