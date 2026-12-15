"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/domain/capabilities/meta/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
LEVEL 1: META-SKILLS (The Governance)

This module defines Meta-Skills: Capabilities that modify the system itself.
These are recursive capabilities that operate on other Capabilities.

Invariance: Meta-Skills must be rigorously constrained by Rule 009 (Stack Depth).
Source: Omega-009.
"""

from typing import Protocol, TypeVar, Any
from anomalon_kernel.domain.capabilities.base import Capability
from anomalon_kernel.domain.invariants.constraints import RecursiveDepthLimit
from anomalon_kernel.omega_py.prompt_genealogy import PromptGenealogy, PromptGenealogiesStore, Result
from anomalon_kernel.domain.primitives.result import Result as CoreResult

I = TypeVar("I", contravariant=True)
O = TypeVar("O", covariant=True)

class MetaCapability(Capability[I, O], Protocol):
    """
    Protocol for Meta-Skills (Autoskill, Crystallizer).
    These operate on the codebase, prompts, or configuration of the system.
    """
    
    @property
    def max_recursion_depth(self) -> int:
        """Maximum allowed recursion depth (default 5)."""
        return 5

    def optimize(self, target_capability_id: str) -> CoreResult[bool, str]:
        """
        Optimize another capability based on feedback.
        This is the core loop of the Autoskill agent.
        """
        ...


class IPromptOptimizer(Protocol):
    """
    Interface for the 'Genealogy Feedback Loop'.
    Connects Prompt Genealogy (Learning) to Autoskill (Action).
    """
    
    def analyze_genealogy(self, genealogy: PromptGenealogy) -> str:
        """
        Analyze historic performance to generate improved prompt strategy.
        Returns a new prompt strategy string (e.g. 'kernel-anchored-v2').
        """
        ...
        
    def generate_next_prompt(self, problem_id: str, store: PromptGenealogiesStore) -> str:
        """
        Generate the next prompt iteration based on thermodynamic feedback (Result).
        """
        ...
