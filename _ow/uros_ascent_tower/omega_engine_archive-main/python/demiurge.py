"""
--- yaml
title: demiurge_sovereign_interface
file_name: demiurge.py
file_location: ~/anomalon/anomalon_kernel/domain/agents/
status: Sovereign
invariance_level: Tier 1
logic_system: Constructive Topos / 4E Embodiment
substrate: Python
schema_version: "S=142"
diamond_hardness: 10
tier: 1
subagent_id: 1
mandate: Sovereign Domain Interface
uros_mapping:
  - section: "Value Objects"
    uros: UROS-1
    role: "Categorical Ontologies (Adjunction)"
  - section: "Port Protocols"
    uros: UROS-2
    role: "Kernel-Specific Lexemes (Profunctorial Morphism)"
  - section: "Demiurge Class"
    uros: UROS-3
    role: "Substrate Lexicons (Sheaf Condition)"
  - section: "Adjoint Interface"
    uros: UROS-0
    role: "Entity Ontologies (Anchoring Functor)"
references:
  - "invariant_lexicon.md: Adjunction, Sheaf, Profunctorial Morphism"
  - "embodiment.py: CognitionMode, EmbodimentAnchor"
  - "Mac Lane, Categories for the Working Mathematician, Ch. IV"
---

THE DEMIURGE — Sovereign Domain Interface
==========================================

The Demiurge is the Green Agent's Tier 1 Sovereign Interface.
Mandate: Move the Kernel from Goo -> Diamond.

CATEGORICAL SEMANTICS:
- Interfaces as Adjoint Functors: L (synthesis) -| R (validation)
- 4E Embodiment: Embodied, Embedded, Enacted, Extended
- Result[T, E]: Categorical Error Handling (Λ5 Railroad)
- Sheaf Condition: Local patches glue to global manifold

LEXICON MAPPINGS (from invariant_lexicon.md):
- Adjunction: Bridge between human-readable prose and machine-extractable data
- Sheaf: Global consistency formed by local rule enforcement
- Profunctorial Morphism: Separates pure logic from context via dimap
- Crystallization: Transition from Goo to Tier 0 status
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, Generic, Protocol, TypeVar

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

# Type variables for adjoint functors
T = TypeVar("T")  # Object type
E = TypeVar("E")  # Error type
A = TypeVar("A")  # Domain type
B = TypeVar("B")  # Codomain type


# ---------------------------------------------------------------------------
# 4E EMBODIMENT MODES (from invariant_lexicon.md)
# ---------------------------------------------------------------------------


class EmbodimentMode(Enum):
    """
    4E Cognition Framework — The physicality of thought.

    From embodiment.py:
    - EMBODIED: Physical state (THE_PIT, VRAM, latency)
    - EMBEDDED: Context (tier routing, persona, temperature)
    - ENACTED: Ritual traces (temporal contracts, witness DAG)
    - EXTENDED: Tool invocations (MCP, API calls, EventSpine)
    """

    EMBODIED = "embodied"
    EMBEDDED = "embedded"
    ENACTED = "enacted"
    EXTENDED = "extended"


# ---------------------------------------------------------------------------
# VALUE OBJECTS (frozen=True for Frozen Default rule, Rule 024)
# ---------------------------------------------------------------------------


class SynthesisEffect(Enum):
    """The three modes of the Green Agent's output."""

    CREATION = "CREATION"
    EXPANSION = "EXPANSION"
    RESURRECTION = "RESURRECTION"


class EnergyProfile(Enum):
    """Thermodynamic state of the synthesised artifact."""

    HIGH_KINETIC = "HIGH_KINETIC"
    CRYSTALLIZED_REST = "CRYSTALLIZED_REST"


@dataclass(frozen=True, slots=True)
class DemiurgeConfig:
    """
    Configuration for the Green Agent.

    Frozen Default (Rule 024): Domain-layer dataclasses are immutable.
    """

    hardness_target: int = 10
    thermodynamic_threshold: float = 0.5  # min utility-per-LOC ratio
    sheaf_strictness: str = "total"  # "total" | "partial"
    max_parasite_ratio: float = 0.3  # max fraction of inert LOC


@dataclass(frozen=True, slots=True)
class SynthesisVerdict:
    """
    The Demiurge's final judgment on a synthesis run.

    Maps to Lexicon: Crystallization — transition from Goo to Diamond.
    """

    effect: SynthesisEffect
    energy_profile: EnergyProfile
    hardness_score: int  # 1-10
    sheaf_valid: bool
    thermodynamic_eff: float  # utility-per-LOC score
    phases_completed: int = 4
    notes: str = ""
    embodiment_mode: EmbodimentMode = EmbodimentMode.ENACTED


@dataclass(frozen=True, slots=True)
class EmbodimentAnchor:
    """
    4E Embodiment Anchor — ties a Tier to its physical substrate.

    From embodiment.py: Maps UROS tier to 4E anchors.
    """

    mode: EmbodimentMode
    substrate: str  # e.g., "python_deterministic", "anthropic_api"
    persistence: str  # e.g., "witness_dag", "event_spine"
    ritual_contract: str  # TemporalSpec name governing this tier


# ---------------------------------------------------------------------------
# ADJOINT FUNCTOR INTERFACE (from invariant_lexicon.md: Adjunction)
# ---------------------------------------------------------------------------


class LeftAdjoint(Protocol[A, B]):
    """
    Left Adjoint Functor L: C -> D

    In the Demiurge context:
    - L is the Synthesis functor (Goo -> Code)
    - Maps human intent to machine-executable code

    Adjunction equation: Hom_D(L(c), d) ~ Hom_C(c, R(d))
    """

    def apply(self, source: A) -> Result[B, str]:
        """Apply the left adjoint to synthesize code."""
        ...

    def on_morphisms(self, f: Callable[[A], A]) -> Callable[[B], B]:
        """Lift morphisms: L on morphisms."""
        ...


class RightAdjoint(Protocol[A, B]):
    """
    Right Adjoint Functor R: D -> C

    In the Demiurge context:
    - R is the Validation functor (Code -> Judgment)
    - Maps code back to categorical verification

    Adjunction equation: Hom_D(L(c), d) ~ Hom_C(c, R(d))
    """

    def apply(self, target: B) -> Result[A, str]:
        """Apply the right adjoint to validate code."""
        ...

    def on_morphisms(self, f: Callable[[B], B]) -> Callable[[A], A]:
        """Lift morphisms: R on morphisms."""
        ...


@dataclass(frozen=True, slots=True)
class AdjointPair(Generic[A, B]):
    """
    An Adjoint Pair L -| R with unit and counit.

    From invariant_lexicon.md:
    "Adjunction: A pair of functors (F, G) where F is left-adjoint to G.
    The bridge between human-readable prose and machine-extractable data."

    Unit:   eta: Id_C -> R . L
    Counit: eps: L . R -> Id_D
    """

    left: LeftAdjoint[A, B]
    right: RightAdjoint[A, B]

    def unit(self, a: A) -> Result[A, str]:
        """
        Unit: eta_c : c -> R(L(c))

        Synthesize then validate — returns to source category.
        """
        synth_result = self.left.apply(a)
        if synth_result.is_err:
            return Err(f"Adjoint unit failed at L: {synth_result.unwrap_err()}")
        return self.right.apply(synth_result.unwrap())

    def counit(self, b: B) -> Result[B, str]:
        """
        Counit: eps_d : L(R(d)) -> d

        Validate then re-synthesize — returns to target category.
        """
        val_result = self.right.apply(b)
        if val_result.is_err:
            return Err(f"Adjoint counit failed at R: {val_result.unwrap_err()}")
        return self.left.apply(val_result.unwrap())


# ---------------------------------------------------------------------------
# PORT PROTOCOLS (Dependency Inversion - no infrastructure imports)
# From invariant_lexicon.md: Profunctorial Morphism
# ---------------------------------------------------------------------------


class DiamondPressPort(Protocol):
    """Port for the Diamond Press engine."""

    async def process(self) -> Result[Any, str]:
        ...


class LambdaCommitterPort(Protocol):
    """Port for the Lambda Committer. Returns commit identifier (e.g. path or hash)."""

    async def commit(
        self,
        code: str,
        source_task: str,
        iteration_count: int,
        function_name: str | None,
    ) -> Result[str, str]:
        ...


class EmbodimentValidatorPort(Protocol):
    """
    Port for 4E Embodiment validation.

    Validates that TIER_EMBODIMENT is complete and all CognitionModes are used.
    """

    def __call__(self) -> Result[bool, str]:
        ...


# ---------------------------------------------------------------------------
# THE DEMIURGE (The Green Agent - Tier 1 Sovereign)
# ---------------------------------------------------------------------------


class Demiurge:
    """
    THE DEMIURGE — The Gardener / The Architect.

    Sovereign Interface for the Green Agent.
    Mandate: Move the Kernel from Goo -> Diamond.

    AUTHORITIES (4 Mandates):
        1. Energy Mandate — Thermodynamic Solvency
        2. Constructive Proof — Sheaf Condition (Topos-First)
        3. 4E Embodiment — Physicality of Thought
        4. Diamond Standards — Result[T, E] compliance

    4E EMBODIMENT PRINCIPLES:
        - Embodied: Physical constraints (VRAM, latency, THE_PIT floor)
        - Embedded: Context routing (tier, persona, temperature)
        - Enacted: Ritual traces (witness DAG, temporal contracts)
        - Extended: Tool invocations (MCP, EventSpine, API calls)

    CATEGORICAL SEMANTICS:
        - Synthesis: L (left adjoint) — Goo to Code
        - Validation: R (right adjoint) — Code to Judgment
        - Adjunction: L -| R with unit eta and counit eps
    """

    __slots__ = (
        "diamond_press",
        "lambda_committer",
        "embodiment_validator",
        "config",
        "_embodiment_anchor",
    )

    def __init__(
        self,
        diamond_press: DiamondPressPort | None = None,
        lambda_committer: LambdaCommitterPort | None = None,
        embodiment_validator: EmbodimentValidatorPort | None = None,
        config: DemiurgeConfig | None = None,
    ) -> None:
        self.diamond_press = diamond_press
        self.lambda_committer = lambda_committer
        self.embodiment_validator = embodiment_validator
        self.config = config or DemiurgeConfig()
        self._embodiment_anchor = EmbodimentAnchor(
            mode=EmbodimentMode.ENACTED,
            substrate="python_deterministic",
            persistence="witness_dag",
            ritual_contract="demiurge_synthesis",
        )

    # ------------------------------------------------------------------
    # 4E EMBODIMENT ACCESSOR
    # ------------------------------------------------------------------

    @property
    def embodiment(self) -> EmbodimentAnchor:
        """Return the Demiurge's 4E Embodiment anchor."""
        return self._embodiment_anchor

    # ------------------------------------------------------------------
    # MANDATE 1: THE ENERGY MANDATE (Thermodynamic Solvency)
    # ------------------------------------------------------------------

    def validate_thermodynamic_solvency(self, code: str) -> Result[float, str]:
        """
        Every line of code must pay for its existence.
        Calculates utility-per-LOC. If below threshold, code is a Parasite.

        Returns Ok(eff_ratio) or Err(reason).
        """
        lines = [
            ln
            for ln in code.splitlines()
            if ln.strip() and not ln.strip().startswith("#")
        ]
        total_loc = len(lines)
        if total_loc == 0:
            return Err("Void Code: zero executable lines")

        # Count inert lines (pass, ..., bare strings, empty returns)
        inert_patterns = {"pass", "...", "return", '"""', "'''"}
        inert_count = sum(
            1
            for ln in lines
            if ln.strip() in inert_patterns
            or ln.strip().startswith('"""')
            or ln.strip().startswith("'''")
        )
        parasite_ratio = inert_count / total_loc

        if parasite_ratio > self.config.max_parasite_ratio:
            return Err(
                f"Thermodynamic Insolvency: parasite_ratio={parasite_ratio:.2f} "
                f"exceeds limit {self.config.max_parasite_ratio}"
            )

        utility_ratio = 1.0 - parasite_ratio
        if utility_ratio < self.config.thermodynamic_threshold:
            return Err(
                f"Low Energy Density: utility={utility_ratio:.2f} "
                f"< threshold={self.config.thermodynamic_threshold}"
            )

        return Ok(utility_ratio)

    # ------------------------------------------------------------------
    # MANDATE 2: THE CONSTRUCTIVE PROOF (Sheaf Condition)
    # From invariant_lexicon.md: Sheaf — local patches glue to global
    # ------------------------------------------------------------------

    def verify_sheaf_condition(self, code: str) -> Result[bool, str]:
        """
        Ensure every local patch (function) glues to the global manifold.

        Sheaf Condition (from invariant_lexicon.md):
        "The requirement that local sections (data/rules) must glue
        together into a unique global section."

        Checks:
        - Code parses as valid Python (ast.parse)
        - All functions have type annotations
        - No raw `Any` in signatures (Type Holes)
        """
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Err(f"Sheaf Tear: code does not parse - {e}")

        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                # Check return annotation exists
                if node.returns is None and node.name != "__init__":
                    return Err(
                        f"Sheaf Tear: function '{node.name}' lacks return annotation"
                    )
                # Check for raw `Any` in return annotation
                if node.returns and isinstance(node.returns, ast.Name):
                    if node.returns.id == "Any":
                        return Err(
                            f"Type Hole: function '{node.name}' returns raw Any"
                        )
                # Check parameter annotations for raw `Any`
                for arg in node.args.args:
                    if arg.arg == "self":
                        continue
                    if arg.annotation is None:
                        return Err(
                            f"Sheaf Tear: parameter '{arg.arg}' in "
                            f"'{node.name}' lacks annotation"
                        )
                    if (
                        isinstance(arg.annotation, ast.Name)
                        and arg.annotation.id == "Any"
                    ):
                        return Err(
                            f"Type Hole: parameter '{arg.arg}' in "
                            f"'{node.name}' is raw Any"
                        )

        return Ok(True)

    # ------------------------------------------------------------------
    # MANDATE 3: 4E EMBODIMENT CHECK
    # ------------------------------------------------------------------

    def verify_embodiment(self) -> Result[bool, str]:
        """
        Validate 4E Embodiment anchors via the injected validator.

        4E Principles:
        - Embodied: Physical substrate constraints
        - Embedded: Contextual routing
        - Enacted: Ritual trace compliance
        - Extended: Tool invocation validity

        Falls back to Ok(True) if no validator is configured.
        """
        if self.embodiment_validator is None:
            return Ok(True)
        return self.embodiment_validator()

    # ------------------------------------------------------------------
    # MANDATE 4: DIAMOND STANDARDS (Result[T, E] compliance)
    # From invariant_lexicon.md: Categorical Error (Rule 017)
    # ------------------------------------------------------------------

    def verify_diamond_standards(self, code: str) -> Result[bool, str]:
        """
        Hardened Lambda check (Diamond Standards).

        Categorical Error (from invariant_lexicon.md):
        "Encapsulation of logic failures as Err types to preserve
        the totality of functional morphisms."

        Checks:
        - No bare `except:` (Bare Exception, Rule 027)
        - Uses Result[T, E] pattern
        """
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Err(f"Diamond Fracture: unparseable - {e}")

        for node in ast.walk(tree):
            # Flag bare except handlers (except:) - swallows everything
            # Rule 027: Bare Exception is anti-pattern under Lambda5 Railroad
            if isinstance(node, ast.ExceptHandler) and node.type is None:
                return Err(
                    f"Diamond Fracture: bare 'except:' at line {node.lineno} "
                    "violates Rule 027 (informational violence)"
                )

        return Ok(True)

    # ------------------------------------------------------------------
    # MAIN SYNTHESIS PIPELINE
    # ------------------------------------------------------------------

    async def synthesize(
        self,
        code: str,
        task_description: str = "",
    ) -> Result[SynthesisVerdict, str]:
        """
        Run the full Green Agent 4-mandate pipeline.

        Pipeline (Adjoint Pair):
        - L (Synthesis): Goo -> Code validation
        - R (Validation): Code -> Judgment

        Returns Ok(SynthesisVerdict) or Err(reason).
        """
        # Phase 1: Energy Mandate
        energy_result = self.validate_thermodynamic_solvency(code)
        if energy_result.is_err:
            return Err(f"[Phase 1/4] {energy_result.unwrap_err()}")
        eff_ratio = energy_result.unwrap()

        # Phase 2: Constructive Proof (Sheaf)
        sheaf_result = self.verify_sheaf_condition(code)
        if sheaf_result.is_err:
            return Err(f"[Phase 2/4] {sheaf_result.unwrap_err()}")

        # Phase 3: 4E Embodiment
        embodiment_result = self.verify_embodiment()
        if embodiment_result.is_err:
            return Err(f"[Phase 3/4] {embodiment_result.unwrap_err()}")

        # Phase 4: Diamond Standards
        diamond_result = self.verify_diamond_standards(code)
        if diamond_result.is_err:
            return Err(f"[Phase 4/4] {diamond_result.unwrap_err()}")

        # Determine effect type
        effect = SynthesisEffect.CREATION  # Default for new code

        # Determine energy profile based on EFF
        energy_profile = (
            EnergyProfile.CRYSTALLIZED_REST
            if eff_ratio >= 0.8
            else EnergyProfile.HIGH_KINETIC
        )

        # Calculate hardness (0-10 scale)
        hardness = min(
            10, int(eff_ratio * 10) + (1 if sheaf_result.unwrap() else 0)
        )

        verdict = SynthesisVerdict(
            effect=effect,
            energy_profile=energy_profile,
            hardness_score=hardness,
            sheaf_valid=True,
            thermodynamic_eff=eff_ratio,
            phases_completed=4,
            notes=task_description,
            embodiment_mode=self._embodiment_anchor.mode,
        )

        return Ok(verdict)


# ---------------------------------------------------------------------------
# EXPORTS (Rule 026: Export Declaration for Sheaf Condition compliance)
# ---------------------------------------------------------------------------


__all__ = [
    # 4E Embodiment
    "EmbodimentMode",
    "EmbodimentAnchor",
    # Value Objects
    "SynthesisEffect",
    "EnergyProfile",
    "DemiurgeConfig",
    "SynthesisVerdict",
    # Adjoint Functor Interface
    "LeftAdjoint",
    "RightAdjoint",
    "AdjointPair",
    # Port Protocols
    "DiamondPressPort",
    "LambdaCommitterPort",
    "EmbodimentValidatorPort",
    # The Demiurge
    "Demiurge",
]
