"""
--- yaml
title: prompt_templates
file_name: prompt_templates.py
file_location: anomalon_kernel/application/engines/python/prompt_templates.py
status: Liquid
invariance_level: Tier 5
logic_system: Epistemics / Template Theory
substrate: Python 3.11+
description: |
  Prompt Template Library: Stratified by categorical structure and tier level.

  Templates for:
  1. Tier 0 (Crystallized): Kernel-anchored guidance with concrete Lambda refs
  2. Tier 1 (Mature): Instantiation patterns for problem mapping
  3. Tier 2 (Stable): Composition patterns and diagnostic guidance
  4. Meta-level: Recursive prompt generation and pattern discovery

  Each template is designed to guide LLM search in sub-space constrained by
  categorical structure, coherence metrics, and proven patterns.
---
"""

from __future__ import annotations

import logging
from enum import Enum
from typing import Optional

from .categorical_router import (
    KERNEL_LAMBDA_REGISTRY,
    OP_DOMAIN_MAP,
    CategoricalDomain,
    CategoricalSignature,
    KernelRouter,
    OmegaGeometry,
)

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Template Strategy Enums
# ---------------------------------------------------------------------------

class TemplateStrategy(str, Enum):
    """Strategy for generating prompts at each tier."""
    KERNEL_ANCHORED = "kernel_anchored"       # Tier 0: Direct Lambda refs
    COHERENCE_STRATIFIED = "coherence_stratified"  # Tier 1: Geometry-aware
    INSTANTIATION = "instantiation"           # Tier 1: Map problem to types
    KAN_BRIDGE = "kan_bridge"                 # Tier 2: Composition via Kan
    DIAGNOSTIC = "diagnostic"                 # Tier 2: Verification via sandwich
    CROSS_DOMAIN = "cross_domain"             # Tier 3: Cross-domain composition
    PHYSICS_GROUNDED = "physics_grounded"     # Tier 3: Physics-specific guidance
    META_RECURSIVE = "meta_recursive"         # Meta: Generate better prompts


class GeometryClass(str, Enum):
    """Classifications of problem geometry."""
    WELL_POSED_WELL_STRUCTURED = "well_posed_well_structured"
    WELL_POSED_NOVEL = "well_posed_novel"
    ILL_POSED_STRUCTURED = "ill_posed_structured"
    EXPLORATORY = "exploratory"
    NOISY = "noisy"


# ---------------------------------------------------------------------------
# Template Generator
# ---------------------------------------------------------------------------

def classify_geometry(omega: OmegaGeometry) -> GeometryClass:
    """Classify problem geometry for template selection."""
    if omega.hostility > 0.5 or omega.entropy > 0.85:
        return GeometryClass.NOISY

    if not omega.is_well_posed():
        if omega.coherence > 0.6:
            return GeometryClass.ILL_POSED_STRUCTURED
        else:
            return GeometryClass.EXPLORATORY

    if omega.is_well_posed():
        if omega.novelty > 0.6:
            return GeometryClass.WELL_POSED_NOVEL
        else:
            return GeometryClass.WELL_POSED_WELL_STRUCTURED

    return GeometryClass.EXPLORATORY


# ---------------------------------------------------------------------------
# Template Library
# ---------------------------------------------------------------------------

PROMPT_TEMPLATES = {
    # =========================================================================
    # TIER 0: CRYSTALLIZED PRIMITIVES
    # =========================================================================

    (TemplateStrategy.KERNEL_ANCHORED, 0): """
CATEGORICAL ANCHOR (Tier 0: Crystallized Primitives)
================================================================

This problem requires the following CRYSTALLIZED categorical operations:

{operations}

KERNEL IMPLEMENTATIONS:
{kernel_refs}

ACTION PLAN:
1. Read each Lambda module in the order specified above
2. Understand the type signatures and key invariants
3. Map your problem domain onto the existing types
4. Use the key functions to solve your problem

QUALITY GATE:
- High coherence ({coherence:.0%}) + High decidability ({decidability:.0%})
  -> Prioritize existing primitives over derivation

- Novelty {novelty:.0%} -> Reframing existing results, not starting from scratch
- Entropy {entropy:.0%} -> Problem is well-structured (will respond well to kernel guidance)

START HERE: Open {first_lambda}
""",

    # =========================================================================
    # TIER 1: COHERENCE-STRATIFIED SEARCH
    # =========================================================================

    (TemplateStrategy.COHERENCE_STRATIFIED, 1): """
COHERENCE-STRATIFIED SEARCH STRATEGY (Tier 1)
===============================================================

Problem Metrics:
   * Coherence: {coherence:.0%} (how well-structured)
   * Entropy: {entropy:.0%} (how noisy)
   * Decidability: {decidability:.0%} (how much ambiguity)
   * Novelty: {novelty:.0%} (reframing vs. derivation?)

SEARCH ALLOCATION:
{search_guidance}

CONFIDENCE LEVEL: {confidence:.0%}

Coherence {coherence:.0%} + Decidability {decidability:.0%} ->
  High confidence this problem has a known categorical structure.

Entropy {entropy:.0%} < 0.75 -> Problem is not noise.
Novelty {novelty:.0%} -> {novelty_interpretation}

STRATEGY:
  DO prioritize: Existing theorems from causal set theory, sheaf theory,
    differential geometry, and quantum logic in the canon literature.

  DO use: The kernel's categorical primitives as a bridge to known results.

  AVOID: Deriving from first principles (already done; focus on unifying
    existing conditions as a single categorical insight).
""",

    (TemplateStrategy.INSTANTIATION, 1): """
INSTANTIATION: Map Problem to Kernel Types (Tier 1)
===============================================================

Your problem instantiates categorical operations as follows:

{instantiation_mapping}

KERNEL PRIMITIVES YOU WILL USE:
{primitives_list}

CONCRETE STEPS:
1. Define your domain types to match kernel signatures
   Example: If problem uses "intervals", map to kernel's "Interval[E]" type

2. Implement required functions/methods
   {concrete_steps}

3. Verify your implementation using kernel's verification functions
   {verification_functions}

EXAMPLE CODE STRUCTURE:
  from {first_module} import {first_primitive}

  # Your domain instantiation
  class MyProblem({first_primitive}):
      # Implement required methods
      pass

  # Use kernel verification
  verify_result = {first_kernel_function}(my_problem)
""",

    # =========================================================================
    # TIER 2: COMPOSITION VIA KAN EXTENSIONS
    # =========================================================================

    (TemplateStrategy.KAN_BRIDGE, 2): """
COMPOSITION: Kan Extensions as Bridges (Tier 2)
===============================================================

Your problem involves extending structure from a smaller category to a larger one.
Use KAN EXTENSIONS (Lambda-051) as the bridge.

LEFT KAN EXTENSION (Optimistic):
  Best-fit interpretation of your data in the larger category
  Formula: Lan_K(F) = the "best manifold" that your data supports
  Compute using: KanExtensionPair.left_kan_extension()

RIGHT KAN EXTENSION (Pessimistic):
  Worst-case bound on valid interpretations
  Formula: Ran_K(F) = the loosest interpretation that still respects structure
  Compute using: KanExtensionPair.right_kan_extension()

CONFIDENCE INTERVAL:
  Width = Ran_K(F) - Lan_K(F)

   * Width -> 0: Your data strongly determines the extension (high confidence)
   * Width -> O(1): Your data is ambiguous (low confidence)

  Use: KanExtensionPair.confidence_width() to measure this

DIAGNOSTIC FRAMEWORK:
  For {min_tier} problems:
     * Manifold-like structure: width -> 0 as scale -> infinity
     * Random noise: width stays O(1) regardless of scale

  Apply this as your TEST for whether the problem is well-posed.

ACTION:
  1. Compute left and right Kan extensions
  2. Check confidence_width()
  3. If width is shrinking with scale -> your structure is real
  4. If width is constant -> might be noise or underdetermined
""",

    (TemplateStrategy.DIAGNOSTIC, 2): """
DIAGNOSTIC: Sheaf Descent as Quality Test (Tier 2)
===============================================================

A presheaf is a SHEAF (truly glues together) if and only if:

  For all covering families {{U_i}} of an object U:
    The canonical map
      F(U) -> lim_i F(U_i)
    is an isomorphism.

VERIFICATION STEPS:

1. Extract local data (on sub-intervals)
   Using: SheafCondition.extract_local_sections()

2. Verify gluing condition
   Using: SheafCondition.verify_gluing()

   Result: SHEAF iff no "tears" detected

3. If gluing fails:
   - Identify WHERE it fails (which overlaps don't glue?)
   - Use that to identify noise regions

4. Quality Score:
   score = (verified_intervals / total_intervals)

   score > 0.95: Excellent structure (manifold-like)
   0.80 < score < 0.95: Good structure (mostly smooth)
   score < 0.80: Weak structure (possibly noisy or underdetermined)

DIAGNOSTICS:
  Problem description emphasizes {problem_aspects}
  -> These MUST satisfy sheaf descent for the problem to be well-posed.

  If gluing fails on these aspects:
    1. The problem is not well-understood
    2. You need more data / constraints
    3. Or the problem is inherently noisy
""",

    # =========================================================================
    # TIER 3: CROSS-DOMAIN COMPOSITION
    # =========================================================================

    (TemplateStrategy.CROSS_DOMAIN, 3): """
CROSS-DOMAIN COMPOSITION (Tier 3: Domain Bridging)
================================================================

This problem spans MULTIPLE categorical domains:

{domain_listing}

BRIDGING STRATEGY:
  Cross-domain problems require ADJUNCTIONS between domain categories.
  Each domain has its own internal structure; the problem lives in the overlap.

DOMAIN CONNECTIONS:
{domain_connections}

COMPOSITION PLAN:
  1. For each domain, identify the relevant kernel primitives
  2. Construct functors BETWEEN domains (not just within)
  3. Verify that inter-domain functors preserve relevant structure
  4. Use Kan extensions to mediate where direct functors don't exist

SPECIFIC KERNEL ANCHORS BY DOMAIN:
{domain_anchors}

WARNING:
  Cross-domain problems have wider Kan confidence intervals.
  Expected width: O(1/sqrt(n)) where n = data points per domain.
  If width doesn't shrink: the domains may not compose cleanly.
  This itself is a result worth reporting.
""",

    (TemplateStrategy.PHYSICS_GROUNDED, 3): """
PHYSICS-GROUNDED GUIDANCE (Tier 3: Physical Constraints)
================================================================

This problem involves PHYSICAL structure. Physical constraints provide
verification that pure category theory cannot.

PHYSICS DOMAINS DETECTED:
{physics_domains}

PHYSICAL CONSTRAINTS:
{physical_constraints}

CATEGORICAL-PHYSICAL BRIDGE:
  Abstract Category  <--adjunction-->  Physical Category
  (Caus, Hilb, etc.)                  (Manifolds, Observables, etc.)

  UNIT embeds physics into category theory.
  COUNIT projects category theory back to physics.
  Triangle identities ensure no information is lost in the round-trip.

VERIFICATION PROTOCOL:
  1. Verify categorical structure (sheaf descent, Kan widths)
  2. Verify physical constraints ({physics_checks})
  3. Check categorical predictions match known physics
  4. Any DISAGREEMENT between 1 and 2 is the interesting result

KNOWN RESULTS TO BUILD ON:
{known_results}

ACTION:
  Start with physical constraints (harder to get wrong).
  Use categorical structure to ORGANIZE, not REPLACE, the physics.
""",

    # =========================================================================
    # META-LEVEL: RECURSIVE PROMPT GENERATION
    # =========================================================================

    (TemplateStrategy.META_RECURSIVE, 99): """
META-LEVEL: Recursive Prompt Optimization (Meta)
===============================================================

This problem can help generate BETTER PROMPTS for similar problems.

PATTERN EXTRACTION:
  Your problem has:
     * Coherence {coherence:.0%} + Novelty {novelty:.0%}
     * Requires: {required_ops_count} categorical operations
     * Kernel lambdas involved: {kernel_count}

  PATTERN: "{pattern_label}"

  This pattern suggests: "{pattern_interpretation}"

GENERALIZABLE INSIGHTS:
  1. High-coherence ({coherence:.0%}) + novel synthesis ({novelty:.0%})
     -> Kernel-anchored prompts are highly effective

  2. This problem involves {required_ops_count} operations
     -> Multi-operation problems benefit from Tier 1 composition guidance

  3. Decidability {decidability:.0%} + Coherence {coherence:.0%}
     -> Should emphasize sheaf descent verification as quality gate

SUGGESTED IMPROVEMENTS TO PROMPTS:
  For problems with similar metrics:
    ? Start with kernel anchors (Tier 0)
    ? Use coherence to weight search allocation (Tier 1)
    ? Emphasize Kan extensions for composition (Tier 2)
    ? End with diagnostic questions (sheaf descent)

FEEDBACK LOOP:
  Next time you see coherence > 0.85 + novelty 0.4-0.6:
    -> Use THIS template structure
    -> Measure effectiveness
    -> Refine if needed

This problem is contributing to the meta-learning corpus.
""",
}


# ---------------------------------------------------------------------------
# Template Selection and Rendering
# ---------------------------------------------------------------------------

def select_templates(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
) -> list[tuple[int, TemplateStrategy, str]]:
    """
    Select and render prompts for tiers 0-2 based on signature and geometry.

    Returns:
        List of (tier, strategy, rendered_prompt) tuples
    """
    templates = []

    # Classify geometry for interpretation
    geom_class = classify_geometry(omega)

    # Tier 0: Kernel anchors (always)
    if True:  # Always generate
        tier_0_prompt = _render_tier_0(sig, omega, geom_class)
        templates.append((0, TemplateStrategy.KERNEL_ANCHORED, tier_0_prompt))

    # Tier 1: Coherence-stratified (if geometry supports it)
    if not (geom_class == GeometryClass.NOISY):
        tier_1a_prompt = _render_tier_1_coherence(sig, omega, geom_class)
        templates.append((1, TemplateStrategy.COHERENCE_STRATIFIED, tier_1a_prompt))

        tier_1b_prompt = _render_tier_1_instantiation(sig, omega, geom_class)
        templates.append((1, TemplateStrategy.INSTANTIATION, tier_1b_prompt))

    # Tier 2: Composition and diagnostics (if geometry is high-quality)
    if omega.is_high_quality() or geom_class == GeometryClass.WELL_POSED_NOVEL:
        tier_2a_prompt = _render_tier_2_kan(sig, omega, geom_class)
        templates.append((2, TemplateStrategy.KAN_BRIDGE, tier_2a_prompt))

        tier_2b_prompt = _render_tier_2_diagnostic(sig, omega, geom_class)
        templates.append((2, TemplateStrategy.DIAGNOSTIC, tier_2b_prompt))

    # Tier 3: Cross-domain composition (if problem spans multiple domains)
    if sig.is_cross_domain:
        tier_3a_prompt = _render_tier_3_cross_domain(sig, omega)
        templates.append((3, TemplateStrategy.CROSS_DOMAIN, tier_3a_prompt))

    # Tier 3: Physics-grounded guidance (if physics domains detected)
    physics_domains = [
        d for d in sig.domains
        if d in (CategoricalDomain.PHYSICS_CLASSICAL, CategoricalDomain.PHYSICS_QUANTUM)
    ]
    if physics_domains:
        tier_3b_prompt = _render_tier_3_physics(sig, omega, physics_domains)
        templates.append((3, TemplateStrategy.PHYSICS_GROUNDED, tier_3b_prompt))

    return templates


def _render_tier_0(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    geom_class: GeometryClass,
) -> str:
    """Render Tier 0: Kernel anchors."""
    anchors_result = KernelRouter.get_kernel_anchors(sig)
    if anchors_result.is_err:
        anchors = {"modules": [], "lambda_ids": [], "primitives": [], "functions": []}
    else:
        anchors = anchors_result.unwrap()
    kernel_refs_text = "\n".join([
        f"   * {KERNEL_LAMBDA_REGISTRY[op]['lambda_id']}: "
        f"{KERNEL_LAMBDA_REGISTRY[op]['module']}"
        for op in sig.required_ops
        if op in KERNEL_LAMBDA_REGISTRY
    ])

    first_lambda = KERNEL_LAMBDA_REGISTRY.get(
        sig.required_ops[0], {}
    ).get("lambda_id", "Lambda-??")

    operations_text = "\n".join([
        f"   * {op.value.upper()}"
        for op in sig.required_ops
    ])

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.KERNEL_ANCHORED, 0
    )]

    return template.format(
        operations=operations_text,
        kernel_refs=kernel_refs_text,
        coherence=omega.coherence * 100,
        decidability=omega.decidability * 100,
        novelty=omega.novelty * 100,
        entropy=omega.entropy * 100,
        first_lambda=first_lambda,
    )


def _render_tier_1_coherence(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    geom_class: GeometryClass,
) -> str:
    """Render Tier 1: Coherence-stratified."""
    if geom_class == GeometryClass.WELL_POSED_NOVEL:
        search_guidance = """
  Since coherence > 0.70 AND novelty > 0.40:
    -> You are reframing KNOWN results in a NEW categorical structure
    -> Search for: Existing theorems you can compose via Kan extensions
    -> Allocate 70% effort to literature (existing work)
    -> Allocate 30% effort to compositional structure (how do they fit?)
        """
        novelty_interp = "Reframing existing results (not derivation from first principles)"
    else:
        search_guidance = """
  Since coherence > 0.70 AND novelty < 0.40:
    -> You are solving a KNOWN PROBLEM with known structure
    -> Search for: Canonical solutions in the kernel
    -> High confidence you can find cached/proven results
        """
        novelty_interp = "Problem is well-established"

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.COHERENCE_STRATIFIED, 1
    )]

    return template.format(
        coherence=omega.coherence * 100,
        entropy=omega.entropy * 100,
        decidability=omega.decidability * 100,
        novelty=omega.novelty * 100,
        confidence=min(0.95, 0.5 + omega.coherence + omega.decidability),
        search_guidance=search_guidance.strip(),
        novelty_interpretation=novelty_interp,
    )


def _render_tier_1_instantiation(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    geom_class: GeometryClass,
) -> str:
    """Render Tier 1: Instantiation mapping."""
    anchors_result = KernelRouter.get_kernel_anchors(sig)
    if anchors_result.is_err:
        anchors = {"modules": [], "lambda_ids": [], "primitives": [], "functions": []}
    else:
        anchors = anchors_result.unwrap()

    instantiation_text = "\n".join([
        f"  {i+1}. {op.value.upper()} instantiation"
        for i, op in enumerate(sig.required_ops[:3])
    ])

    primitives_text = "\n".join([
        f"   * {p}"
        for p in anchors["primitives"][:5]
    ])

    concrete_steps = "\n".join([
        f"   - Implement: {fn.replace('()', '')}"
        for fn in anchors["functions"][:3]
    ])

    verification_fns = " -> ".join([
        fn for fn in anchors["functions"][-2:]
    ])

    first_module = anchors["modules"][0] if anchors["modules"] else "..."
    first_prim = anchors["primitives"][0] if anchors["primitives"] else "PrimitiveBase"

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.INSTANTIATION, 1
    )]

    return template.format(
        instantiation_mapping=instantiation_text,
        primitives_list=primitives_text,
        concrete_steps=concrete_steps,
        verification_functions=verification_fns,
        first_module=first_module,
        first_primitive=first_prim,
        first_kernel_function=anchors["functions"][0] if anchors["functions"] else "verify()",
    )


def _render_tier_2_kan(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    geom_class: GeometryClass,
) -> str:
    """Render Tier 2: Kan extension bridge."""
    min_tier = sig.min_tier.value

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.KAN_BRIDGE, 2
    )]

    return template.format(
        min_tier=f"Tier {min_tier}+",
    )


def _render_tier_2_diagnostic(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    geom_class: GeometryClass,
) -> str:
    """Render Tier 2: Diagnostic (sheaf descent)."""
    problem_aspects = " + ".join([op.value for op in sig.required_ops[:2]])

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.DIAGNOSTIC, 2
    )]

    return template.format(
        problem_aspects=problem_aspects,
    )


def _render_tier_3_cross_domain(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
) -> str:
    """Render Tier 3: Cross-domain composition guidance."""
    domain_listing = "\n".join([
        f"   * {d.value.upper()}: "
        + ", ".join(
            op.value for op in sig.required_ops
            if OP_DOMAIN_MAP.get(op) == d
        )
        for d in sig.domains
    ])

    connections = []
    for i, d1 in enumerate(sig.domains):
        for d2 in sig.domains[i + 1:]:
            d1_ops = [op for op in sig.required_ops if OP_DOMAIN_MAP.get(op) == d1]
            d2_ops = [op for op in sig.required_ops if OP_DOMAIN_MAP.get(op) == d2]
            connections.append(
                f"   {d1.value} <-> {d2.value}:\n"
                f"     Bridge via: Adjunction between "
                f"{d1_ops[0].value if d1_ops else '?'} and "
                f"{d2_ops[0].value if d2_ops else '?'}"
            )
    domain_connections = "\n".join(connections) if connections else "   (single domain)"

    domain_anchors_parts = []
    for d in sig.domains:
        d_ops = [op for op in sig.required_ops if OP_DOMAIN_MAP.get(op) == d]
        d_refs = []
        for op in d_ops:
            if op in KERNEL_LAMBDA_REGISTRY:
                ref = KERNEL_LAMBDA_REGISTRY[op]
                d_refs.append(f"     {ref['lambda_id']}: {ref['module']}")
        domain_anchors_parts.append(
            f"   [{d.value.upper()}]\n"
            + ("\n".join(d_refs) if d_refs else "     (no kernel Lambda yet)")
        )
    domain_anchors = "\n".join(domain_anchors_parts)

    template = PROMPT_TEMPLATES[(TemplateStrategy.CROSS_DOMAIN, 3)]
    return template.format(
        domain_listing=domain_listing,
        domain_connections=domain_connections,
        domain_anchors=domain_anchors,
    )


_PHYSICS_CONSTRAINTS = {
    CategoricalDomain.PHYSICS_CLASSICAL: [
        "Lorentz invariance (causal order preserved under boosts)",
        "Hauptvermutung (manifold-likeness from discrete structure)",
        "Benincasa-Dowker action converges to Einstein-Hilbert",
        "Ward identities for conformal symmetry",
    ],
    CategoricalDomain.PHYSICS_QUANTUM: [
        "Unitarity (quantum evolution preserves probabilities)",
        "Strong subadditivity (entanglement entropy inequality)",
        "Ryu-Takayanagi (holographic entanglement entropy)",
        "ER=EPR (entanglement creates spacetime connectivity)",
        "Page curve (unitarity of black hole evaporation)",
        "Monogamy of entanglement",
    ],
}

_KNOWN_RESULTS = {
    CategoricalDomain.PHYSICS_CLASSICAL: [
        "Bombelli et al. (1987): Causal sets from Lorentzian manifolds",
        "Benincasa-Dowker (2010): Discrete Einstein-Hilbert action",
        "Myrheim-Meyer dimension estimator for causal sets",
    ],
    CategoricalDomain.PHYSICS_QUANTUM: [
        "Ryu-Takayanagi (2006): S = Area/(4G_N)",
        "Maldacena-Susskind (2013): ER=EPR conjecture",
        "Van Raamsdonk (2010): Entanglement builds spacetime",
        "Swingle (2012): Tensor networks and AdS/CFT",
        "Pastawski et al. (2015): Holographic error correcting codes",
    ],
}


def _render_tier_3_physics(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    physics_domains: list[CategoricalDomain],
) -> str:
    """Render Tier 3: Physics-grounded guidance."""
    physics_domains_text = "\n".join([
        f"   * {d.value.upper()}" for d in physics_domains
    ])

    constraints = []
    for d in physics_domains:
        constraints.extend(_PHYSICS_CONSTRAINTS.get(d, []))
    physical_constraints = "\n".join([
        f"   {i+1}. {c}" for i, c in enumerate(constraints)
    ])

    physics_checks = ", ".join(constraints[:3]) if constraints else "none detected"

    known = []
    for d in physics_domains:
        known.extend(_KNOWN_RESULTS.get(d, []))
    known_results = "\n".join([f"   * {r}" for r in known])

    template = PROMPT_TEMPLATES[(TemplateStrategy.PHYSICS_GROUNDED, 3)]
    return template.format(
        physics_domains=physics_domains_text,
        physical_constraints=physical_constraints,
        physics_checks=physics_checks,
        known_results=known_results,
    )


def generate_meta_prompt(
    sig: CategoricalSignature,
    omega: OmegaGeometry,
    effectiveness_history: Optional[dict] = None,
) -> str:
    """Generate meta-level prompt for recursive optimization."""
    pattern_label = "high-coherence + novelty + multi-op"
    pattern_interp = (
        "Kernel-anchored + Tier-stratified + Kan composition "
        "is effective for this problem class"
    )

    template = PROMPT_TEMPLATES[(
        TemplateStrategy.META_RECURSIVE, 99
    )]

    return template.format(
        coherence=omega.coherence * 100,
        novelty=omega.novelty * 100,
        decidability=omega.decidability * 100,
        required_ops_count=len(sig.required_ops),
        kernel_count=len(sig.kernel_refs),
        pattern_label=pattern_label,
        pattern_interpretation=pattern_interp,
    )


if __name__ == "__main__":
    # Self-test: Generate all prompts for a sample problem
    from .categorical_router import CategoricalClassifier

    problem = """
    Define a sheaf over the causal category where objects are spacetime events
    and morphisms are causal links. Compute the left Kan extension of geometric data
    to extend the sheaf to a smooth manifold. Use the adjunction to determine when
    the sheaf satisfies descent.
    """

    sig_result = CategoricalClassifier.classify(problem)
    if sig_result.is_ok:
        sig = sig_result.unwrap()

        omega = OmegaGeometry(
            morphism_type="compute",
            prompt_class="assertion",
            entropy=0.70,
            coherence=0.90,
            decidability=0.90,
            cost=1.0,
            novelty=0.50,
            intent_clarity=0.99,
            hostility=0.0,
        )

        prompts = select_templates(sig, omega)
        logger.info("prompt_templates_main_generated", extra={"count": len(prompts)})

        for tier, strategy, prompt in prompts:
            logger.info(
                "prompt_templates_main_tier",
                extra={
                    "tier": tier,
                    "strategy": strategy.value.upper(),
                    "prompt_preview": prompt[:200] if len(prompt) > 200 else prompt,
                },
            )
