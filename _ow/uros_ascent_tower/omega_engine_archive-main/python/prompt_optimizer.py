"""
--- yaml
title: prompt_optimizer
file_name: prompt_optimizer.py
file_location: ~/anomalon/anomalon_kernel/domain/capabilities/meta/prompt_optimizer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
DOMAIN CAPABILITY: Prompt Optimizer (The Learning Loop).

This module implements the IPromptOptimizer protocol.
It uses historical genealogy data (PromptGenealogy) to synthesize improved prompts.

Core Logic:
1. Analyze failure patterns in previous attempts.
2. Suggest Missing Operations based on Categorical Signature.
3. Suggest Tactic Shifts (e.g. from "Direct" to "Chain-of-Thought").
"""

from typing import Optional
from anomalon_kernel.domain.capabilities.meta.base import IPromptOptimizer
from anomalon_kernel.omega_py.prompt_genealogy import PromptGenealogy, PromptGenealogiesStore, GeneratedPrompt

class PromptOptimizer(IPromptOptimizer):
    """
    Implements the learning loop for prompt optimization.
    """

    def analyze_genealogy(self, genealogy: PromptGenealogy) -> str:
        """
        Analyze historic performance to generate improved prompt strategy.
        Uses KERNEL-15 (Fusion Colimit) to synthesize perspectives.
        """
        from anomalon_kernel.domain.rules.k15_fusion import k15_fusion, Perspective

        if not genealogy.generated_prompts:
            return "initial-exploration"

        perspectives = []

        # 1. Historical Perspective (Monkey)
        for i, prompt in enumerate(genealogy.generated_prompts):
            outcome = genealogy.llm_outcomes[i] if i < len(genealogy.llm_outcomes) else None
            if outcome:
                content = f"Tried '{prompt.strategy}' -> Result: {outcome.solution_quality}"
                confidence = 0.8 if outcome.solution_quality == "high" else 0.2
                perspectives.append(Perspective("Monkey", content, confidence))

        # 2. Critical Perspective (Jester)
        # Verify if we are looping
        strategies = [p.strategy for p in genealogy.generated_prompts]
        if len(strategies) != len(set(strategies)):
            perspectives.append(Perspective("Jester", "Stop repeating strategies. Try something radical.", 0.9))

        # 3. Sentinel Perspective (Constraints)
        # Sentinel enforces Invariants.
        # If Jester detects a loop, Sentinel enforces "Progress".
        # If Monkey is high-confidence, Sentinel enforces "Optimization".
        
        is_looping = len(strategies) != len(set(strategies))
        last_outcome_quality = "unknown"
        if genealogy.llm_outcomes:
            last_outcome_quality = genealogy.llm_outcomes[-1].solution_quality

        if is_looping:
            perspectives.append(Perspective("Sentinel", "Invariant violation: Progress must be preserved. Radical Reframing required.", 1.0))
        elif last_outcome_quality == "high":
            perspectives.append(Perspective("Sentinel", "Invariant: Optimization. Refine the stable point.", 1.0))
        else:
            # Standard exploration
            perspectives.append(Perspective("Sentinel", "Invariant: Search Space Exploration. Switch tactics.", 1.0))

        # Fuse
        fused_result = k15_fusion.fuse(perspectives)
        
        # Simple parsing of synthesis to strategy (In real system, LLM does this)
        synthesis = fused_result.synthesis.lower()
        
        if "radical" in synthesis or "reframing" in synthesis:
            return "radical-reframing"
        elif "refine" in synthesis and "optimization" in synthesis:
            # If previous worked well, refine it
            last_strategy = genealogy.generated_prompts[-1].strategy
            return f"refine-{last_strategy}"
        else:
            # Default fallbacks
            last_strategy = genealogy.generated_prompts[-1].strategy
            if "direct" in last_strategy:
                return "chain-of-thought"
            elif "chain-of-thought" in last_strategy:
                return "recursive-decomposition"
            else:
                return "simplify-constraints"

    def generate_next_prompt(self, problem_id: str, store: PromptGenealogiesStore) -> str:
        """
        Generate the next prompt iteration based on thermodynamic feedback.
        """
        genealogy = store.load_genealogy(problem_id)
        if genealogy.is_err:
            return "ERROR: Genealogy not found. Start new exploration."

        gen = genealogy.unwrap()
        strategy = self.analyze_genealogy(gen)
        
        base_prompt = f"OBJECTIVE: Solve problem {problem_id}\nSTRATEGY: {strategy}\n"
        
        if "radical" in strategy:
            base_prompt += "Discard previous assumptions. Re-read the problem statement from scratch.\n"
        
        if "chain-of-thought" in strategy:
            base_prompt += "Think step-by-step. Break down the problem into sub-components.\n"
        
        if "recursive" in strategy:
            base_prompt += "Identify the base case and the recursive step.\n"

        return base_prompt
