"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/policies/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


"""
LEVEL 1: THE POLICY FUNCTOR (Interface).

Defines the Policy logic that maps Observations to Actions.
In Category Theory, this is the Functor F: E -> A.

Policies control the "Temperature" and "Bias" of the agent.
"""

from typing import Protocol, TypeVar, Any, runtime_checkable

# O = Observation Type (Input)
# A = Action Type (Skill Selection)

@runtime_checkable
class IPolicy(Protocol):
    """
    The Policy Protocol.
    Determines the next action based on the current state.
    """
    
    @property
    def temperature(self) -> float:
        """Creating entropy level (0.0 = Deterministic, 1.0 = Chaotic)."""
        ...
        
    def select_action(self, observation: dict[str, Any], available_skills: list[str]) -> str:
        """
        Map Observation -> Action (Skill ID).
        
        Args:
            observation: The perceived state of the world.
            available_skills: List of valid skill IDs.
            
        Returns:
            The selected skill ID.
        """
        ...
