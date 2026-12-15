"""
--- yaml
title: meta_loop
file_name: meta_loop.py
file_location: anomalon_kernel/application/engines/python/meta_loop.py
status: Liquid
invariance_level: Tier 7
logic_system: Epistemics / Feedback Control
substrate: Python 3.11+
description: |
  Meta-Loop: Recursive Prompt Optimization Engine

  Orchestrates the complete cycle:
    1. Extract categorical signature from problem
    2. Generate tier-stratified prompts
    3. Record LLM execution and outcomes
    4. Update effectiveness metrics
    5. Learn patterns from history
    6. Generate improved prompts for next iteration

  Implements the feedback loop that improves OmegaEngine over time:
    Problem -> CategoricalRouter -> PromptTemplates -> LLM -> Genealogy ->
    Pattern Learning -> Improved PromptTemplates -> ...

  This is where the system becomes self-improving and learns what works.
---
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from pathlib import Path
from typing import Optional, Callable

from anomalon_kernel.domain.primitives.result import Err, Ok, Result
from anomalon_kernel.domain.ports.perception import PerceptionPort

from .categorical_router import (
    CategoricalClassifier, CategoricalDomain, CategoricalSignature,
    OmegaGeometry, CategoricalOp, CategoricalTier, KERNEL_LAMBDA_REGISTRY,
)
from .prompt_genealogy import (
    PromptGenealogiesStore, PromptGenealogy, PromptEffectiveness,
    record_prompt_generation, record_llm_outcome, GeneratedPrompt,
    LLMOutcome
)
from .prompt_templates import (
    select_templates, TemplateStrategy, GeometryClass, classify_geometry,
    generate_meta_prompt
)

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Sovereign Inversion: Attempt Rust Prompt Bridge import
# ---------------------------------------------------------------------------

try:
    from anomalon_kernel.omega_py.prompt_bridge import (
        PromptForgeBridge,
        is_rust_prompt_available,
    )
    _RUST_FORGE_AVAILABLE = is_rust_prompt_available()
    if _RUST_FORGE_AVAILABLE:
        logger.debug("Meta-Loop: Rust forge bridge available.")
except ImportError:
    _RUST_FORGE_AVAILABLE = False
    logger.debug("Meta-Loop: Rust bridge not available. Python-only mode.")



# ---------------------------------------------------------------------------
# Meta-Loop Orchestration
# ---------------------------------------------------------------------------

@dataclass
class MetaLoopConfig:
    """Configuration for the meta-loop."""
    genealogy_store_path: Optional[Path] = None
    learn_from_history: bool = True
    min_effectiveness_threshold: float = 0.70
    enable_meta_prompts: bool = True


class OmegaEngineMetaLoop:
    """
    The Meta-Loop: Orchestrates recursive prompt optimization.

    Enables OmegaEngine to learn what prompt strategies work best
    for different problem classes and improve over time.
    """

    def __init__(
        self,
        config: MetaLoopConfig,
        perception: PerceptionPort,
    ):
        self.config = config
        self.perception = perception
        self.genealogy_store = PromptGenealogiesStore(
            config.genealogy_store_path
        )
        self.patterns_cache: dict[str, dict] = {}

        # Sovereign Inversion: attach Rust forge when available
        self.forge: "PromptForgeBridge | None" = None
        if _RUST_FORGE_AVAILABLE:
            try:
                self.forge = PromptForgeBridge()
                logger.debug("Meta-Loop: PromptForge bridge initialized.")
            except Exception:
                logger.debug("Meta-Loop: PromptForge bridge init failed (non-fatal).")

        self._load_patterns()


    def _load_patterns(self) -> None:
        """Load pattern cache from genealogy store."""
        try:
            ids_result = self.genealogy_store.list_genealogies()
            if ids_result.is_err:
                return
            for pid in ids_result.unwrap():
                gen_result = self.genealogy_store.load_genealogy(pid)
                if gen_result.is_ok:
                    gen = gen_result.unwrap()
                    if hasattr(gen, "patterns") and gen.patterns:
                        for pattern in gen.patterns:
                            self.patterns_cache.setdefault(pattern, {
                                "count": 0, "problem_ids": [],
                            })
                            self.patterns_cache[pattern]["count"] += 1
                            self.patterns_cache[pattern]["problem_ids"].append(pid)
        except Exception:
            logger.debug("Pattern loading skipped (store may be empty)")

    def process_problem(
        self,
        problem_id: str,
        problem_title: str,
        problem_text: str,
        on_llm_execute: Optional[Callable[[int, TemplateStrategy, str], LLMOutcome]] = None,
    ) -> Result[MetaLoopResult]:
        """
        Process a single problem through the meta-loop.

        Args:
            problem_id: Unique identifier for this problem
            problem_title: Human-readable title
            problem_text: The full problem description
            on_llm_execute: Callback to execute LLM on generated prompt.
                          Receives (tier, strategy, prompt) -> LLMOutcome
                          If None, skips LLM execution.

        Returns:
            MetaLoopResult with generated prompts and outcomes (if executed)
        """
        try:
            logger.info(f"Meta-Loop START: {problem_id}")

            # === PHASE 1: Extract Categorical Signature ===
            logger.debug(f"  Phase 1: Extracting categorical signature...")
            sig_result = CategoricalClassifier.classify(problem_text)
            if sig_result.is_err:
                return Err(f"Classification failed: {sig_result.unwrap_err()}")

            sig = sig_result.unwrap()
            logger.debug(
                f"    Required ops: {[op.value for op in sig.required_ops]}"
            )

            # === PHASE 2: Estimate Omega Geometry ===
            # (In practice, this would come from OmegaEngine.perceive())
            # For now, we create a synthetic geometry based on signature quality
            logger.debug(f"  Phase 2: Estimating omega geometry...")
            omega = self._estimate_geometry(sig, problem_text)
            logger.debug(
                f"    Coherence: {omega.coherence:.2f}, "
                f"Entropy: {omega.entropy:.2f}, "
                f"Novelty: {omega.novelty:.2f}"
            )

            # === PHASE 3: Generate Tier-Stratified Prompts ===
            logger.debug(f"  Phase 3: Generating prompts...")
            templates = select_templates(sig, omega)
            logger.info(f"    Generated {len(templates)} prompts across tiers")

            prompts_by_tier: dict[int, list[tuple[TemplateStrategy, str]]] = {}
            for tier, strategy, prompt in templates:
                if tier not in prompts_by_tier:
                    prompts_by_tier[tier] = []
                prompts_by_tier[tier].append((strategy, prompt))
                logger.debug(
                    f"      Tier {tier} ({strategy.value}): "
                    f"{len(prompt)} chars"
                )

            # === PHASE 4: Record Prompt Generation ===
            logger.debug(f"  Phase 4: Recording prompt generation...")
            for tier, strat_prompts in prompts_by_tier.items():
                for strategy, prompt_text in strat_prompts:
                    result = record_prompt_generation(
                        self.genealogy_store,
                        problem_id=problem_id,
                        title=problem_title,
                        omega_geometry=omega,
                        categorical_signature=sig,
                        tier=tier,
                        prompt_content=prompt_text,
                        strategy=strategy.value,
                    )
                    if result.is_err:
                        logger.warning(
                            f"Failed to record prompt: {result.unwrap_err()}"
                        )

            # === PHASE 5: Execute LLM (Optional) ===
            llm_outcomes: list[tuple[int, TemplateStrategy, LLMOutcome]] = []

            if on_llm_execute is not None:
                logger.debug(f"  Phase 5: Executing LLM on prompts...")
                for tier in sorted(prompts_by_tier.keys()):
                    for strategy, prompt_text in prompts_by_tier[tier]:
                        try:
                            logger.debug(
                                f"    Executing Tier {tier} "
                                f"({strategy.value})..."
                            )
                            outcome = on_llm_execute(tier, strategy, prompt_text)
                            llm_outcomes.append((tier, strategy, outcome))
                            logger.debug(
                                f"      Result: {outcome.solution_quality} "
                                f"({outcome.time_seconds:.1f}s)"
                            )
                        except Exception as e:
                            logger.exception(
                                f"LLM execution failed for Tier {tier}: {e}"
                            )

            # === PHASE 6: Record Outcomes and Update Genealogy ===
            logger.debug(f"  Phase 6: Recording outcomes...")
            for tier, strategy, outcome in llm_outcomes:
                result = record_llm_outcome(
                    self.genealogy_store,
                    problem_id=problem_id,
                    outcome=outcome,
                )
                if result.is_err:
                    logger.warning(
                        f"Failed to record outcome: {result.unwrap_err()}"
                    )

            # === PHASE 7: Learn Patterns ===
            logger.debug(f"  Phase 7: Learning patterns...")
            patterns = self._extract_patterns(problem_id, sig, omega)
            logger.info(f"    Discovered {len(patterns)} patterns")

            # === PHASE 8: Generate Meta-Prompt ===
            logger.debug(f"  Phase 8: Generating meta-prompt...")
            meta_prompt = None
            if self.config.enable_meta_prompts:
                meta_prompt = generate_meta_prompt(sig, omega)

            logger.info(f"Meta-Loop COMPLETE: {problem_id}")

            return Ok(MetaLoopResult(
                problem_id=problem_id,
                categorical_signature=sig,
                omega_geometry=omega,
                prompts_by_tier=prompts_by_tier,
                llm_outcomes=llm_outcomes,
                patterns_discovered=patterns,
                meta_prompt=meta_prompt,
            ))

        except Exception as e:
            logger.exception(f"Meta-loop failed for {problem_id}")
            return Err(str(e))

    def _estimate_geometry(
        self,
        sig: CategoricalSignature,
        problem_text: str,
    ) -> OmegaGeometry:
        """
        Estimate omega geometry via sovereign_bridge.perceive().
        
        Refines the raw physical geometry with categorical context.
        """
        # 1. Get Physical Geometry (Intrinsic)
        # This delegates to the injected perception port (SovereignBridge wrapper)
        pg = self.perception.perceive(problem_text)
        
        # 2. Refine with Categorical Context (Extrinsic)
        # Cross-domain problems are inherently more complex/novel
        cross_domain_boost = 0.05 * max(0, sig.domain_count - 1)
        
        # Operation count affects Coherence load
        op_count = len(sig.required_ops)
        coherence_load = op_count * 0.02
        
        # Physics problems have higher novelty baseline
        has_physics = any(
            d in (CategoricalDomain.PHYSICS_CLASSICAL, CategoricalDomain.PHYSICS_QUANTUM)
            for d in sig.domains
        )
        physics_novelty = 0.15 if has_physics else 0.0

        # 3. Fuse Geometries
        # Start with physical geometry
        final_entropy = pg.entropy
        final_coherence = pg.coherence
        final_decidability = pg.decidability
        final_novelty = pg.novelty
        final_cost = pg.cost
        
        # Apply categorical modifiers
        # More domains -> Higher Entropy, Lower Coherence
        final_entropy = min(1.0, final_entropy + cross_domain_boost)
        final_coherence = max(0.1, final_coherence - coherence_load)
        
        # Physics -> Higher Novelty
        final_novelty = min(1.0, final_novelty + physics_novelty)
        
        return OmegaGeometry(
            morphism_type=pg.morphism_type.value if hasattr(pg.morphism_type, "value") else str(pg.morphism_type),
            prompt_class=pg.prompt_class.value if hasattr(pg.prompt_class, "value") else str(pg.prompt_class),
            entropy=final_entropy,
            coherence=final_coherence,
            decidability=final_decidability,
            cost=final_cost,
            novelty=final_novelty,
            intent_clarity=pg.intent_clarity,
            hostility=pg.hostility,
        )

    def _extract_patterns(
        self,
        problem_id: str,
        sig: CategoricalSignature,
        omega: OmegaGeometry,
    ) -> list[str]:
        """
        Extract generalizable patterns from the problem and its solutions.

        Returns list of pattern strings that can improve future prompts.
        """
        patterns = []

        # Pattern 1: Geometry class -> template effectiveness
        geom_class = classify_geometry(omega)
        patterns.append(
            f"geometry_class_{geom_class.value}_responds_well_to_kernel_anchors"
        )

        # Pattern 2: Operation count -> tier effectiveness
        op_count = len(sig.required_ops)
        if op_count >= 3:
            patterns.append(
                f"multi_op_problems_with_{op_count}_ops_benefit_from_tier_composition"
            )

        # Pattern 3: Coherence + Novelty -> strategy effectiveness
        if omega.coherence > 0.80 and omega.novelty > 0.40:
            patterns.append(
                "high_coherence_novel_reframing_responds_to_"
                "kernel_anchored_plus_kan_bridge"
            )

        # Pattern 4: Decidability -> diagnostic value
        if omega.decidability > 0.85:
            patterns.append(
                "high_decidability_problems_can_use_sheaf_descent_as_quality_gate"
            )

        # Pattern 5: Cross-domain composition
        if sig.is_cross_domain:
            domain_names = "_".join(sorted(d.value for d in sig.domains))
            patterns.append(
                f"cross_domain_{domain_names}_requires_adjunction_bridges"
            )
            for i, d1 in enumerate(sig.domains):
                for d2 in sig.domains[i + 1:]:
                    patterns.append(
                        f"domain_pair_{d1.value}_{d2.value}_needs_inter_functor"
                    )

        # Pattern 6: Physics-grounded problems
        has_classical = CategoricalDomain.PHYSICS_CLASSICAL in sig.domains
        has_quantum = CategoricalDomain.PHYSICS_QUANTUM in sig.domains
        if has_classical and has_quantum:
            patterns.append(
                "classical_quantum_bridge_requires_semiclassical_limit_verification"
            )
        if has_quantum:
            patterns.append(
                "quantum_problems_benefit_from_physics_grounded_template"
            )

        # Pattern 7: Exploratory Lambda refs (no concrete implementation yet)
        exploratory_ops = [
            op for op in sig.required_ops
            if op in KERNEL_LAMBDA_REGISTRY
            and KERNEL_LAMBDA_REGISTRY[op].get("status") == "exploratory"
        ]
        if exploratory_ops:
            patterns.append(
                f"problem_requires_exploratory_lambdas_"
                f"{'_'.join(op.value for op in exploratory_ops)}"
            )

        return patterns

    def query_effective_prompts(
        self, min_success_rate: float = 0.80
    ) -> Result[list[tuple[str, float]]]:
        """
        Query genealogy store for problems with effective prompts.

        Returns list of (problem_id, effectiveness) sorted by effectiveness.
        """
        return self.genealogy_store.query_by_effectiveness(min_success_rate)

    def get_genealogy_stats(self) -> Result[dict]:
        """Get statistics about all genealogies."""
        try:
            problem_ids_result = self.genealogy_store.list_genealogies()
            if problem_ids_result.is_err:
                return problem_ids_result

            problem_ids = problem_ids_result.unwrap()
            total_problems = len(problem_ids)

            total_prompts = 0
            total_outcomes = 0
            avg_effectiveness = 0.0

            for pid in problem_ids:
                gen_result = self.genealogy_store.load_genealogy(pid)
                if gen_result.is_ok:
                    gen = gen_result.unwrap()
                    total_prompts += len(gen.generated_prompts)
                    total_outcomes += len(gen.llm_outcomes)
                    if gen.effectiveness_by_tier:
                        avg_eff = sum(
                            e.success_rate()
                            for e in gen.effectiveness_by_tier.values()
                        ) / len(gen.effectiveness_by_tier)
                        avg_effectiveness = (
                            (avg_effectiveness * (total_problems - 1) + avg_eff)
                            / total_problems
                        )

            return Ok({
                "total_problems": total_problems,
                "total_prompts_generated": total_prompts,
                "total_llm_outcomes": total_outcomes,
                "average_effectiveness": avg_effectiveness,
            })

        except Exception as e:
            logger.exception("Failed to compute genealogy stats")
            return Err(str(e))


# ---------------------------------------------------------------------------
# Meta-Loop Result
# ---------------------------------------------------------------------------

@dataclass
class MetaLoopResult:
    """Complete result from one meta-loop iteration."""
    problem_id: str
    categorical_signature: CategoricalSignature
    omega_geometry: OmegaGeometry
    prompts_by_tier: dict[int, list[tuple[TemplateStrategy, str]]]
    llm_outcomes: list[tuple[int, TemplateStrategy, LLMOutcome]]
    patterns_discovered: list[str]
    meta_prompt: Optional[str]

    def summary(self) -> str:
        """Human-readable summary of the result."""
        lines = [
            f"\n{'='*70}",
            f"META-LOOP RESULT: {self.problem_id}",
            f"{'='*70}",
            f"\nCategorical Signature:",
            f"  Operations: {[op.value for op in self.categorical_signature.required_ops]}",
            f"  Confidence: {self.categorical_signature.confidence:.0%}",
            f"\nOmega Geometry:",
            f"  Coherence: {self.omega_geometry.coherence:.0%}",
            f"  Entropy: {self.omega_geometry.entropy:.0%}",
            f"  Novelty: {self.omega_geometry.novelty:.0%}",
            f"  Decidability: {self.omega_geometry.decidability:.0%}",
            f"\nPrompts Generated:",
        ]

        for tier in sorted(self.prompts_by_tier.keys()):
            strategies = self.prompts_by_tier[tier]
            lines.append(f"  Tier {tier}: {len(strategies)} prompts")
            for strategy, _ in strategies:
                lines.append(f"    ? {strategy.value}")

        if self.llm_outcomes:
            lines.append(f"\nLLM Outcomes: {len(self.llm_outcomes)}")
            for tier, strategy, outcome in self.llm_outcomes:
                lines.append(
                    f"  Tier {tier} ({strategy.value}): "
                    f"{outcome.solution_quality} "
                    f"({outcome.time_seconds:.1f}s)"
                )

        lines.append(f"\nPatterns Discovered: {len(self.patterns_discovered)}")
        for pattern in self.patterns_discovered:
            lines.append(f"  ? {pattern}")

        lines.append(f"\n{'='*70}\n")

        return "\n".join(lines)


if __name__ == "__main__":
    import tempfile

    with tempfile.TemporaryDirectory() as tmpdir:
        config = MetaLoopConfig(
            genealogy_store_path=Path(tmpdir) / "genealogy.json",
            learn_from_history=True,
            enable_meta_prompts=True,
        )

        config = MetaLoopConfig(
            genealogy_store_path=Path(tmpdir) / "genealogy.json",
            learn_from_history=True,
            enable_meta_prompts=True,
        )
        
        # Inject dependency for testing
        from anomalon_kernel.omega_py.omega_engine.python.sovereign_bridge import SovereignBridge
        bridge = SovereignBridge()
        meta_loop = OmegaEngineMetaLoop(config, perception=bridge)

        # --- Problem 000000001 ---
        result = meta_loop.process_problem(
            problem_id="000000001_causal_set_theory",
            problem_title="Causal Set Theory as Sheaf Extension",
            problem_text="""
            Define a sheaf over the causal category where objects are spacetime
            events and morphisms are causal links. Compute left Kan extensions
            of geometric data to extend the sheaf to a smooth Lorentzian manifold.
            Use the adjunction to formalize descent.
            """,
            on_llm_execute=None,  # Don't execute LLM
        )

        if result.is_ok:
            meta_result = result.unwrap()
            logger.info("meta_loop_main_result", extra={"summary": meta_result.summary()})
        else:
            logger.warning("meta_loop_main_problem_failed", extra={"problem": "1", "error": result.unwrap_err()})

        # --- Problem 000000002 (cross-domain) ---
        result2 = meta_loop.process_problem(
            problem_id="000000002_emergence_of_time",
            problem_title="Emergence of Time from Entanglement (ER=EPR)",
            problem_text="""
            Derive causal order from entanglement structure via an adjunction
            between Caus (causal sets) and Hilb (Hilbert spaces). Show ER=EPR
            as a sheaf condition: entanglement entropy satisfies descent over
            causal diamonds iff Ryu-Takayanagi holds. Use Kan extensions to
            extend partial trace from finite subsystems to the continuum. The
            conformal field theory on the boundary provides OPE coefficients
            via the holographic dictionary.
            """,
            on_llm_execute=None,
        )
        if result2.is_ok:
            meta_result = result2.unwrap()
            sig = meta_result.categorical_signature
            logger.info(
                "meta_loop_main_result2",
                extra={
                    "summary": meta_result.summary(),
                    "is_cross_domain": sig.is_cross_domain,
                    "domains": [d.value for d in sig.domains],
                },
            )
        else:
            logger.warning("meta_loop_main_problem_failed", extra={"problem": "2", "error": result2.unwrap_err()})

        stats = meta_loop.get_genealogy_stats()
        if stats.is_ok:
            logger.info("meta_loop_main_genealogy_stats", extra=stats.unwrap())
