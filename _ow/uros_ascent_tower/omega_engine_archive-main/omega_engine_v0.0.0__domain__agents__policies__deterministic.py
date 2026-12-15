"""
--- yaml
title: deterministic
file_name: deterministic.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/policies/deterministic.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
LEVEL 1: DETERMINISTIC POLICY (The Sentinel).

Low-entropy, compression policy for summarization, verification, and code generation.
Corresponds to 'temperature = 0.0'.

Invariant:
    Entropy(Output) <= Entropy(Input) (Information Compression)
"""

from typing import Any
from .base import IPolicy

class DeterministicPolicy(IPolicy):
    """
    The Zero-Temperature Functor.
    Biased towards stability, formatting, and rule adherence.
    """
    
    @property
    def temperature(self) -> float:
        return 0.0
        
    def select_action(self, observation: dict[str, Any], available_skills: list[str]) -> str:
        """
        Selects the single most likely action (argmax).
        For simplicity, this selects the first skill if available, or a specific 'verify' logic.
        """
        if not available_skills:
            return "noop"
            
        # In a real implementation, this would run the argmax over predictions.
        # Here, we simulate 'Sentinel' behavior: always verify.
        if "verify" in available_skills:
            return "verify"
            
        return available_skills[0]
