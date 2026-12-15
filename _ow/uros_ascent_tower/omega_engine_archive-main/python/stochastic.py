"""
--- yaml
title: stochastic
file_name: stochastic.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/policies/stochastic.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
LEVEL 1: STOCHASTIC POLICY (The Monkey).

High-entropy, exploratory policy for idea generation and brainstorming.
Corresponds to 'temperature > 0.7'.

Invariant:
    Entropy(Output) >= Entropy(Input) (Information Creation)
"""

import random
from typing import Any
from .base import IPolicy

class StochasticPolicy(IPolicy):
    """
    The High-Temperature Functor.
    Biased towards novelty and exploration.
    """
    
    def __init__(self, temperature: float = 0.8):
        self._temperature = max(0.0, min(1.0, temperature))
        
    @property
    def temperature(self) -> float:
        return self._temperature
        
    def select_action(self, observation: dict[str, Any], available_skills: list[str]) -> str:
        """
        Selects an action stochastically based on weighted probabilities derived from observation relevance.
        For simplicity, this implementation uses pure randomness for exploration if no weights are provided.
        """
        if not available_skills:
            return "noop"
            
        # In a real implementation, we would use a softmax over relevance scores.
        # Here, we simulate 'Monkey' behavior: pick something random to try.
        return random.choice(available_skills)
