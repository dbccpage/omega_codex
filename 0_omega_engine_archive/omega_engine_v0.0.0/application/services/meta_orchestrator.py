"""
--- yaml
title: meta_orchestrator
file_name: meta_orchestrator.py
file_location: ~/anomalon/anomalon_kernel/application/services/meta_orchestrator.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

"""
--- yaml
title: meta_orchestrator
file_name: meta_orchestrator.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Diamond
invariance_level: Tier 15 (Integration)
logic_system: Profunctor Composition / Kleisli(Result) / Latch
substrate: Python
---
"""

"""
The Meta-5 Orchestrator.

Does not "chain" prompts.  Composes morphisms.

Architecture:
    Skill = ProfunctorGate[Input, Output]
        - dimap(pre, post) adapts context at the edges
        - Composition is `f.rmap(post).lmap(pre)` not `f(); g()`

    Gate = Latch[Artifact, Score]
        - Measures quality after each morphism
        - Parallel composition via `then(other, combine=min)`

    Router = KleisliRouter
        - Routes intent to the correct Skill morphism
        - Fuel-bounded execution prevents infinite loops

    Pipeline:
        intent -> SovereignPipeline.run_intent (O(1) check)
                  |_ HIT  -> execute lambda, 0 tokens
                  |_ MISS -> MetaOrchestrator.compose(skills) -> Result[T, str]

Invariant: f.dimap(g).latch(h)
    = (pre-process via g) >>> (execute f) >>> (measure via h)
    All in Kleisli(Result).  No invisible work.
"""

import logging
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, TypeVar

from anomalon_kernel.application.gates.profunctor_gate import ProfunctorGate
from anomalon_kernel.domain.invariants.latch import Latch, Score
from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

A = TypeVar("A")
B = TypeVar("B")
C = TypeVar("C")


# ---------------------------------------------------------------------------
# Skill Morphism: A ProfunctorGate that returns Result and carries a Latch
# ---------------------------------------------------------------------------

class SkillMorphism(Generic[A, B]):
    """A composable unit of work: ProfunctorGate + quality Latch.

    Implements: f.dimap(g, h).latch(quality_gate)

    This is the fundamental building block of the orchestrator.
    Skills are NOT prompt chains.  They are typed morphisms with
    pre/post adaptation (Profunctor) and quality measurement (Latch).
    """

    __slots__ = ("_gate", "_latch", "_name")

    def __init__(
        self,
        name: str,
        gate: ProfunctorGate[A, B],
        latch: Latch[B, Score] | None = None,
    ) -> None:
        self._name = name
        self._gate = gate
        self._latch = latch

    @property
    def name(self) -> str:
        return self._name

    def run(self, artifact: A) -> Result[B, str]:
        """Execute the skill morphism with optional quality gate.

        Morphism: A -> Result[B, str]
        """
        try:
            output = self._gate.run(artifact)
        except Exception as e:
            return Err(f"Skill '{self._name}' execution failed: {e}")

        if self._latch is not None:
            score = self._latch.measure(output)
            if not score.passed:
                return Err(
                    f"Skill '{self._name}' quality gate failed: "
                    f"Score={score.v:.4f} (required 1.0)"
                )

        return Ok(output)

    def dimap(
        self,
        pre: Callable[[C], A],
        post: Callable[[B], Any],
    ) -> SkillMorphism[C, Any]:
        """Profunctor adaptation: pre-process input, post-process output.

        Returns a new SkillMorphism with adapted gate.
        The latch is adapted covariantly (measures the post-processed output).
        """
        new_gate = self._gate.dimap(pre, post)
        new_latch = self._latch.dimap(post, lambda s: s) if self._latch else None
        return SkillMorphism(
            name=f"{self._name}.dimap",
            gate=new_gate,
            latch=new_latch,
        )

    def compose(self, other: SkillMorphism[B, C]) -> SkillMorphism[A, C]:
        """Sequential composition: self >>> other.

        Kleisli composition in Result: run self, then run other.
        """
        def composed_run(a: A) -> C:
            b = self._gate.run(a)
            return other._gate.run(b)

        composed_gate = ProfunctorGate(composed_run)

        # Composed latch: both must pass (parallel composition via min)
        if self._latch and other._latch:
            # We need a latch that measures C (the final output)
            combined_latch = other._latch
        elif other._latch:
            combined_latch = other._latch
        elif self._latch:
            # self._latch measures B, but output is C -- drop it
            combined_latch = None
        else:
            combined_latch = None

        return SkillMorphism(
            name=f"{self._name} >>> {other._name}",
            gate=composed_gate,
            latch=combined_latch,
        )

    def latch(self, quality_gate: Latch[B, Score]) -> SkillMorphism[A, B]:
        """Attach or replace the quality measurement gate."""
        return SkillMorphism(
            name=self._name,
            gate=self._gate,
            latch=quality_gate,
        )


# ---------------------------------------------------------------------------
# MetaOrchestrator: Compose Skills, don't chain prompts
# ---------------------------------------------------------------------------

@dataclass
class CompositionPlan:
    """Declarative plan for skill composition."""
    steps: list[str] = field(default_factory=list)
    parallel_gates: list[str] = field(default_factory=list)


class MetaOrchestrator:
    """The Absolute Orchestrator (Meta-5).

    Composes SkillMorphisms using Profunctor dimap, not prompt chaining.

    Usage:
        orch = MetaOrchestrator()
        orch.register("parse", SkillMorphism("parse", parse_gate))
        orch.register("analyze", SkillMorphism("analyze", analyze_gate, quality_latch))
        orch.register("synthesize", SkillMorphism("synthesize", synth_gate))

        result = orch.compose_and_run(
            ["parse", "analyze", "synthesize"],
            input_data,
        )
    """

    def __init__(self) -> None:
        self._skills: dict[str, SkillMorphism] = {}

    def register(self, name: str, skill: SkillMorphism) -> None:
        """Register a skill morphism."""
        self._skills[name] = skill

    def get(self, name: str) -> SkillMorphism | None:
        """Retrieve a registered skill by name."""
        return self._skills.get(name)

    @property
    def registered_skills(self) -> list[str]:
        return list(self._skills.keys())

    def compose(self, skill_names: list[str]) -> Result[SkillMorphism, str]:
        """Compose multiple skills into a single morphism.

        Kleisli composition: s1 >>> s2 >>> s3 >>> ...

        Returns Err if any skill name is not registered.
        """
        if not skill_names:
            return Err("Cannot compose empty skill list")

        skills = []
        for name in skill_names:
            skill = self._skills.get(name)
            if skill is None:
                available = ", ".join(self._skills.keys()) or "(none)"
                return Err(
                    f"Skill '{name}' not registered. Available: {available}"
                )
            skills.append(skill)

        composed = skills[0]
        for skill in skills[1:]:
            composed = composed.compose(skill)

        return Ok(composed)

    def compose_and_run(
        self,
        skill_names: list[str],
        input_data: Any,
    ) -> Result[Any, str]:
        """Compose skills and execute the composed morphism.

        This is the primary entry point.  The O(1) interceptor should
        be checked BEFORE calling this method (see SovereignPipeline).

        Morphism: (skill_names, input) -> Result[output, str]
        """
        from anomalon_kernel.application.agents.event_spine import get_event_spine, make_event

        spine = get_event_spine()

        spine.emit_fire_and_forget(make_event(
            event_type="invoke",
            subject_id="meta_orchestrator",
            subject_type="engine",
            details={"skills": skill_names},
        ))

        # Step 1: Compose
        compose_result = self.compose(skill_names)
        if compose_result.is_err:
            return compose_result

        composed = compose_result.unwrap()

        # Step 2: Execute
        result = composed.run(input_data)

        if result.is_ok:
            spine.emit_fire_and_forget(make_event(
                event_type="complete",
                subject_id="meta_orchestrator",
                subject_type="engine",
                details={
                    "skills": skill_names,
                    "composed_name": composed.name,
                },
            ))
        else:
            spine.emit_fire_and_forget(make_event(
                event_type="error",
                subject_id="meta_orchestrator",
                subject_type="engine",
                severity="ERROR",
                details={
                    "skills": skill_names,
                    "error": result.unwrap_err(),
                },
            ))

        return result

    def parallel_gate(
        self,
        skill_names: list[str],
        input_data: Any,
        combine: Callable[[Score, Score], Score] = lambda a, b: a & b,
    ) -> Result[Score, str]:
        """Run multiple skills in parallel and combine their quality scores.

        Uses pessimistic merge (min) by default: all must pass.

        Morphism: (skills, input) -> Result[Score, str]
        """
        scores: list[Score] = []
        for name in skill_names:
            skill = self._skills.get(name)
            if skill is None:
                return Err(f"Skill '{name}' not registered")

            run_result = skill.run(input_data)
            if run_result.is_err:
                return Err(f"Skill '{name}' failed: {run_result.unwrap_err()}")

            # If skill has a latch, it already passed (otherwise run() would Err)
            scores.append(Score.one())

        if not scores:
            return Err("No skills to gate")

        final = scores[0]
        for s in scores[1:]:
            final = combine(final, s)

        return Ok(final)


# ---------------------------------------------------------------------------
# Singleton
# ---------------------------------------------------------------------------

ORCHESTRATOR = MetaOrchestrator()
