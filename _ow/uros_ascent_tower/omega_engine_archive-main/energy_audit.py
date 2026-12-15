"""
--- yaml
title: energy_audit
file_name: energy_audit.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/governance/energy_audit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
INFRASTRUCTURE GOVERNANCE: The Energy Auditor (Thermodynamic Gate).

This module implements the Economic Fitness invariant.
It acts as a physical gatekeeper: No capability executes unless dS > 0 (Information gain exceeds entropy cost).

Source: Omega-013 (Energy Audit).
"""

import logging
from typing import Optional
from anomalon_kernel.domain.invariants.constraints import EconomicFitness, InvariantType
from anomalon_kernel.omega_py.prompt_genealogy import PromptGenealogiesStore
from anomalon_kernel.infrastructure.logging import get_logger

logger = get_logger(__name__)

# Estimated costs (in arbitrary energy units / millicents)
COST_PER_1K_TOKENS_INPUT = 0.01
COST_PER_1K_TOKENS_OUTPUT = 0.03
FIXED_OVERHEAD_COST = 0.005

class EnergyAuditor:
    """
    The Thermodynamic Gatekeeper.
    Enforces EconomicFitness invariant by calculating:
    1. Projected Utility (Revenue)
    2. Compute Cost (Expense)
    """

    def __init__(self, genealogy_store: Optional[PromptGenealogiesStore] = None):
        self.genealogy_store = genealogy_store or PromptGenealogiesStore()

    def check_fitness(self, capability_id: str, estimated_input_tokens: int = 1000) -> bool:
        """
        Verify if the capability execution is economically viable.
        
        Args:
            capability_id: ID of the capability (problem_id or unique name).
            estimated_input_tokens: Expected size of prompt.
            
        Returns:
            True if (Projected Utility > Compute Cost), else False.
        """
        # 1. Calculate Cost
        # Assume output is roughly equal to input for estimation (conservative)
        estimated_cost = (
            (estimated_input_tokens / 1000 * COST_PER_1K_TOKENS_INPUT) +
            (estimated_input_tokens / 1000 * COST_PER_1K_TOKENS_OUTPUT) +
            FIXED_OVERHEAD_COST
        )

        # 2. Calculate Projected Utility
        # Utility = Likelihood of Success * Value of Solution
        # We query the genealogy for historic success rate.
        
        success_rate = 0.5  # Default/Prior probability (Maximum Entropy)
        
        genealogy = self.genealogy_store.load_genealogy(capability_id)
        if genealogy.is_ok:
            gen = genealogy.unwrap()
            # Get max success rate across all tiers
            if gen.effectiveness_by_tier:
                success_rate = max(
                    (eff.success_rate() for eff in gen.effectiveness_by_tier.values()),
                    default=0.5
                )

        # Value of Solution is hard to quantify, but let's assume
        # a successful operation is worth 10x the cost of a standard execution.
        # This is the "profit margin" of the intelligence.
        value_of_solution = 10 * (COST_PER_1K_TOKENS_INPUT + COST_PER_1K_TOKENS_OUTPUT)
        
        projected_utility = success_rate * value_of_solution

        is_viable = projected_utility > estimated_cost

        if not is_viable:
            logger.warning(
                f"ENERGY AUDIT REJECTED {capability_id}: "
                f"Utility({projected_utility:.4f}) < Cost({estimated_cost:.4f})"
            )
        else:
            logger.debug(
                f"ENERGY AUDIT APPROVED {capability_id}: "
                f"Utility({projected_utility:.4f}) > Cost({estimated_cost:.4f})"
            )

        return is_viable
