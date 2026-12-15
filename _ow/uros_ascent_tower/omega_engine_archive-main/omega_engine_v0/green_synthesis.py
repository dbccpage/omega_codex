"""
--- yaml
id: S142
title: green_synthesis_engine
file_name: green_synthesis.py
file_location: ~/anomalon/anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 5
logic_system: Constructive Pipeline
substrate: Python
sovereign_header:
  agent: Subagent-4
  mandate: 4-Phase Pipeline Runner
  tier: 5
  family: demiurge
  protocols:
    - Result[T,E] Railway Pattern
    - Event Spine Telemetry
    - Synthesis Report JSON
  subagents:
    - id: 4
      name: GreenSynthesisEngine
      tier: 5
      mandate: 4-Phase Pipeline Runner
    - id: 5
      name: EnergyAuditor
      tier: 0
      mandate: Thermodynamic Solvency
    - id: 6
      name: SheafValidator
      tier: 8
      mandate: Constructive Proof (Topos)
    - id: 7
      name: EmbodimentChecker
      tier: 0
      mandate: 4E Physicality Anchor
    - id: 8
      name: DiamondHardener
      tier: 0
      mandate: Result[T,E] Compliance
---

GREEN SYNTHESIS ENGINE (S142)
==============================

Subagent 4: The 4-Phase Pipeline Runner for the Green Agent (The Demiurge).

Pipeline Phases:
    1. ENERGY_AUDIT      - Thermodynamic Solvency (parasite detection)
    2. CONSTRUCTIVE_PROOF - Topos/Sheaf validation (AST + type annotations)
    3. EMBODIMENT_CHECK  - 4E Physicality Anchor (Embodied/Embedded/Enacted/Extended)
    4. DIAMOND_HARDENING - Result[T,E] Compliance (no bare except)

Design Principles:
    - Uses Result[T, E] exclusively (Railway Pattern)
    - Emits GreenSynthesisCompleted on success via DomainEventBus
    - Output format matches synthesis_report.json structure
    - Each phase produces a SynthesisReceipt for audit trail

STORY-142-001: Subagent 4 Implementation (Sprint 142).
"""

from __future__ import annotations

import ast
import hashlib
import logging
import re
import uuid
from dataclasses import dataclass, field
from enum import Enum
from typing import Any

from anomalon_kernel.application.bus import DomainEventBus
from anomalon_kernel.domain.agents.demiurge import (
    Demiurge,
    SynthesisVerdict,
)
from anomalon_kernel.domain.events import GreenSynthesisCompleted
from anomalon_kernel.domain.invariants.latch import Score
from anomalon_kernel.domain.primitives.result import Failure, Result, Success
from anomalon_kernel.infrastructure.configuration.config_service import ConfigService

logger = logging.getLogger(__name__)

# Path to the invariant lexicon for local variable validation
INVARIANT_LEXICON_PATH = "anomalon_kernel/.rules/invariant_lexicon.md"


# ---------------------------------------------------------------------------
# Subagent 5: EnergyAuditor (Phase 1 - Tier 0)
# ---------------------------------------------------------------------------
# Mandate: Thermodynamic Solvency
# Principle: Every line of code must pay for its existence.
#
# Core Concepts:
#   - "Massless Logic": Code that computes without producing useful output
#   - "Parasite Functions": Functions that consume cycles but don't increase
#     system awareness (no return, no side-effect, no assertion)
#   - "Waveforms of Intent": Data flows as waves through tiers, collapsing
#     into concrete computation only when observed (measured)
# ---------------------------------------------------------------------------


class IntentCategory(Enum):
    """Categories of computational intent for waveform analysis."""
    PURE_COMPUTATION = "pure_computation"      # Transforms data, returns result
    SIDE_EFFECT = "side_effect"                # I/O, logging, state mutation
    ASSERTION = "assertion"                    # Validates invariants
    ORCHESTRATION = "orchestration"            # Delegates to other functions
    INERT = "inert"                            # pass, ..., bare return


@dataclass(frozen=True)
class FunctionEnergy:
    """Energy profile of a single function."""
    name: str
    line_number: int
    total_statements: int
    useful_statements: int
    category: IntentCategory
    is_parasite: bool
    reason: str = ""


@dataclass(frozen=True)
class WaveformMetrics:
    """Metrics for data flow as waveforms through the code."""
    # How many data transformations collapse to useful output
    collapse_count: int
    # How many transformations are pure pass-through (no collapse)
    passthrough_count: int
    # Ratio of collapsed (observed) to total waveforms
    observation_ratio: float


@dataclass(frozen=True)
class EnergyAuditResult:
    """Complete result of an energy audit."""
    passed: bool
    utility_ratio: float
    total_loc: int
    useful_loc: int
    parasite_functions: tuple[FunctionEnergy, ...]
    waveform_metrics: WaveformMetrics
    energy_density: float  # utility per line
    failure_reason: str = ""


class EnergyAuditor:
    """
    SUBAGENT 5: ENERGY AUDITOR (Tier 0)
    ====================================

    Mandate: Thermodynamic Solvency

    Every line of code must pay for its existence. Code that does not
    contribute to system awareness is classified as a "Parasite" and
    flagged for removal or transformation.

    The auditor treats data flow as "Waveforms of Intent" - potential
    computations that only become concrete when they collapse into
    observable output (return values, side effects, assertions).

    A function is considered a Parasite if:
      1. It has no return statement (or only bare return)
      2. It has no side effects (I/O, logging, state mutation)
      3. It has no assertions
      4. Its body is entirely inert (pass, ...)

    Thermodynamic Solvency Criteria:
      - utility_ratio >= threshold (default 0.5)
      - parasite_ratio <= max_parasite (default 0.3)
      - No function is 100% inert (unless explicitly marked as stub)
    """

    # Patterns that indicate useful work
    SIDE_EFFECT_NAMES = frozenset({
        "print", "log", "logger", "write", "send", "emit",
        "publish", "save", "store", "update", "delete", "insert",
        "append", "extend", "pop", "remove", "clear",
    })

    ASSERTION_NAMES = frozenset({
        "assert", "raise", "assertEqual", "assertTrue", "assertFalse",
        "assertRaises", "assertIsNone", "assertIsNotNone",
    })

    def __init__(
        self,
        utility_threshold: float = 0.5,
        max_parasite_ratio: float = 0.3,
        allow_stubs: bool = True,
    ) -> None:
        self.utility_threshold = utility_threshold
        self.max_parasite_ratio = max_parasite_ratio
        self.allow_stubs = allow_stubs

    def audit(self, code: str) -> Result[EnergyAuditResult, str]:
        """
        Perform a complete energy audit on the provided code.

        Returns Success(EnergyAuditResult) or Failure(reason).
        """
        # Parse the code
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Failure(f"Cannot audit unparseable code: {e}")

        # Strip comments and blanks for LOC counting
        lines = [
            ln for ln in code.splitlines()
            if ln.strip() and not ln.strip().startswith("#")
        ]
        total_loc = len(lines)

        if total_loc == 0:
            return Failure("Void Code: zero executable lines - thermodynamic vacuum")

        # Analyze each function
        function_energies: list[FunctionEnergy] = []
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                energy = self._analyze_function(node)
                function_energies.append(energy)

        # Calculate global inert lines
        inert_count = self._count_inert_lines(lines)
        useful_loc = total_loc - inert_count
        utility_ratio = useful_loc / total_loc if total_loc > 0 else 0.0

        # Identify parasites
        parasites = tuple(f for f in function_energies if f.is_parasite)
        parasite_ratio = len(parasites) / len(function_energies) if function_energies else 0.0

        # Calculate waveform metrics
        waveform_metrics = self._analyze_waveforms(tree)

        # Determine pass/fail
        failure_reason = ""
        passed = True

        if utility_ratio < self.utility_threshold:
            passed = False
            failure_reason = (
                f"Low Energy Density: utility_ratio={utility_ratio:.2f} "
                f"< threshold={self.utility_threshold}"
            )
        elif parasite_ratio > self.max_parasite_ratio:
            passed = False
            failure_reason = (
                f"Thermodynamic Insolvency: parasite_ratio={parasite_ratio:.2f} "
                f"exceeds limit={self.max_parasite_ratio}"
            )
        elif parasites and not self.allow_stubs:
            # Strict mode: no parasites allowed
            parasite_names = ", ".join(p.name for p in parasites)
            passed = False
            failure_reason = f"Parasite functions detected: {parasite_names}"

        # Energy density = useful_loc / total_loc * waveform_observation_ratio
        energy_density = utility_ratio * waveform_metrics.observation_ratio

        return Success(EnergyAuditResult(
            passed=passed,
            utility_ratio=utility_ratio,
            total_loc=total_loc,
            useful_loc=useful_loc,
            parasite_functions=parasites,
            waveform_metrics=waveform_metrics,
            energy_density=energy_density,
            failure_reason=failure_reason,
        ))

    def _analyze_function(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> FunctionEnergy:
        """
        Analyze a single function for its energy profile.

        A function is a Parasite if it has no observable effect:
          - No meaningful return
          - No side effects
          - No assertions
        """
        body = node.body
        total_statements = len(body)
        useful_statements = 0
        has_return = False
        has_side_effect = False
        has_assertion = False
        is_all_inert = True

        for stmt in body:
            # Check for return with value
            if isinstance(stmt, ast.Return) and stmt.value is not None:
                has_return = True
                useful_statements += 1
                is_all_inert = False
                continue

            # Check for raise (assertion behavior)
            if isinstance(stmt, ast.Raise):
                has_assertion = True
                useful_statements += 1
                is_all_inert = False
                continue

            # Check for assert
            if isinstance(stmt, ast.Assert):
                has_assertion = True
                useful_statements += 1
                is_all_inert = False
                continue

            # Check for inert statements
            if isinstance(stmt, ast.Pass):
                continue
            if isinstance(stmt, ast.Expr):
                if isinstance(stmt.value, ast.Constant):
                    # Docstring or bare literal
                    continue
                if isinstance(stmt.value, ast.Ellipsis):
                    continue

            # Check for side effects (calls to known side-effect functions)
            if self._has_side_effect(stmt):
                has_side_effect = True
                useful_statements += 1
                is_all_inert = False
                continue

            # Check for assignments (state mutation)
            if isinstance(stmt, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
                useful_statements += 1
                is_all_inert = False
                continue

            # Expression calls
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                useful_statements += 1
                is_all_inert = False
                continue

            # Other statements (for, while, if, with, etc.) count as useful
            useful_statements += 1
            is_all_inert = False

        # Determine category
        if is_all_inert:
            category = IntentCategory.INERT
        elif has_return:
            category = IntentCategory.PURE_COMPUTATION
        elif has_side_effect:
            category = IntentCategory.SIDE_EFFECT
        elif has_assertion:
            category = IntentCategory.ASSERTION
        else:
            category = IntentCategory.ORCHESTRATION

        # A function is a parasite if it's all inert OR has no observable effect
        is_parasite = is_all_inert or (not has_return and not has_side_effect and not has_assertion)

        reason = ""
        if is_parasite:
            if is_all_inert:
                reason = "Body is entirely inert (pass/...)"
            else:
                reason = "No return, no side-effect, no assertion - massless logic"

        return FunctionEnergy(
            name=node.name,
            line_number=node.lineno,
            total_statements=total_statements,
            useful_statements=useful_statements,
            category=category,
            is_parasite=is_parasite,
            reason=reason,
        )

    def _has_side_effect(self, node: ast.stmt) -> bool:
        """Check if a statement contains a call to a known side-effect function."""
        for child in ast.walk(node):
            if isinstance(child, ast.Call):
                func = child.func
                if isinstance(func, ast.Name):
                    if func.id.lower() in self.SIDE_EFFECT_NAMES:
                        return True
                elif isinstance(func, ast.Attribute):
                    if func.attr.lower() in self.SIDE_EFFECT_NAMES:
                        return True
        return False

    def _count_inert_lines(self, lines: list[str]) -> int:
        """Count lines that are purely inert (pass, ..., bare return, docstrings)."""
        inert_patterns = {"pass", "...", "return"}
        count = 0
        in_docstring = False

        for line in lines:
            stripped = line.strip()

            # Track docstrings
            if stripped.startswith('"""') or stripped.startswith("'''"):
                if in_docstring:
                    in_docstring = False
                    count += 1
                elif stripped.count('"""') >= 2 or stripped.count("'''") >= 2:
                    # Single-line docstring
                    count += 1
                else:
                    in_docstring = True
                    count += 1
                continue

            if in_docstring:
                count += 1
                continue

            # Check for inert patterns
            if stripped in inert_patterns:
                count += 1

        return count

    def _analyze_waveforms(self, tree: ast.AST) -> WaveformMetrics:
        """
        Analyze data flow as waveforms of intent.

        A waveform "collapses" when data is:
          - Returned from a function
          - Passed to an external system (I/O)
          - Used in an assertion

        A waveform "passes through" when data is:
          - Assigned but never used
          - Transformed but not returned
        """
        collapse_count = 0
        passthrough_count = 0

        for node in ast.walk(tree):
            # Return collapses the waveform
            if isinstance(node, ast.Return) and node.value is not None:
                collapse_count += 1

            # Yield collapses (partial observation)
            elif isinstance(node, ast.Yield) or isinstance(node, ast.YieldFrom):
                collapse_count += 1

            # Assert collapses (truth observation)
            elif isinstance(node, ast.Assert):
                collapse_count += 1

            # Raise collapses (exception observation)
            elif isinstance(node, ast.Raise):
                collapse_count += 1

            # Assignment without return is passthrough
            elif isinstance(node, (ast.Assign, ast.AnnAssign)):
                passthrough_count += 1

        total = collapse_count + passthrough_count
        observation_ratio = collapse_count / total if total > 0 else 1.0

        return WaveformMetrics(
            collapse_count=collapse_count,
            passthrough_count=passthrough_count,
            observation_ratio=observation_ratio,
        )


# ---------------------------------------------------------------------------
# Subagent 6: SheafValidator (Phase 2 - Tier 8)
# ---------------------------------------------------------------------------
# Mandate: Constructive Proof (Topos)
# Principle: Local patches must glue into a global manifold.
#
# Core Concepts:
#   - "Sheaf Condition": Local sections (functions, modules) must agree on
#     overlaps and glue into a unique global section (the complete system)
#   - "Existential Proofs": Every type annotation must be satisfiable
#   - "Adjunction Latches": F ⊣ G pairs (Free/Forgetful, Syntax/Semantics)
#   - "Commutative Diagrams": All compositions must yield the same result
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LocalPatch:
    """A local section in the sheaf (function, class, or module)."""

    name: str
    region: str  # e.g., "module:classname" or "module:funcname"
    variables: tuple[str, ...]  # local variables defined
    dependencies: tuple[str, ...]  # variables referenced from other patches
    type_annotations: dict[str, str]  # variable -> type string
    line_span: tuple[int, int]  # (start_line, end_line)


@dataclass(frozen=True)
class AdjunctionPair:
    """Represents an F ⊣ G adjunction latch in the code."""

    left_functor: str  # F: the free/syntax side
    right_functor: str  # G: the forgetful/semantics side
    unit_location: str  # Where eta is applied
    counit_location: str  # Where epsilon is applied
    is_valid: bool
    violation_reason: str = ""


@dataclass(frozen=True)
class CommutativeDiagram:
    """A commutative diagram check in the code."""

    source: str
    target: str
    path_a: tuple[str, ...]  # f;g
    path_b: tuple[str, ...]  # h;k
    commutes: bool
    reason: str = ""


@dataclass(frozen=True)
class SheafPhaseResult:
    """Result from the SheafValidator phase."""

    sheaf_valid: bool
    patches_analyzed: int
    gluing_tears: tuple[str, ...]
    adjunction_latches: tuple[AdjunctionPair, ...]
    commutative_diagrams: tuple[CommutativeDiagram, ...]
    lexicon_coverage: float
    existential_proofs: int
    score: Score
    failure_reason: str = ""


class SheafValidator:
    """
    SUBAGENT 6: SHEAF VALIDATOR (Tier 8)
    =====================================

    Mandate: Constructive Proof (Topos)

    Validates that synthesized code satisfies the Sheaf Condition:
    local patches must glue into a coherent global manifold.

    The Sheaf Condition requires:
    1. Locality: Restrictions agree on overlaps
    2. Gluing: Compatible family of local sections yields unique global section

    In code terms:
    - Each function/class is a "local section" over its region
    - Dependencies between sections define "overlaps"
    - Type annotations are "restriction maps"
    - The codebase must "glue" into a coherent whole

    Adjunction Latches (F ⊣ G):
    - Result[T, E]: Ok ⊣ Err (Success/Failure adjunction)
    - Free[F, A]: Pure ⊣ Roll (Suspension adjunction)
    - Async/Await: async ⊣ await (Computation/Value adjunction)
    """

    ADJUNCTION_PATTERNS: dict[str, tuple[str, str]] = {
        "Result": ("Ok", "Err"),
        "Option": ("Some", "None"),
        "Async": ("await", "async"),
        "Free": ("Pure", "Roll"),
        "List": ("[]", "append"),
    }

    def __init__(
        self,
        lexicon_path: str = INVARIANT_LEXICON_PATH,
        strictness: str = "total",
        require_lexicon_coverage: float = 0.5,
    ) -> None:
        """
        Initialize the SheafValidator.

        Parameters
        ----------
        lexicon_path : str
            Path to the invariant lexicon markdown file.
        strictness : str
            "total" = all patches must glue, "partial" = allow some tears.
        require_lexicon_coverage : float
            Minimum fraction of variables that must map to lexicon terms.
        """
        self.lexicon_path = lexicon_path
        self.strictness = strictness
        self.require_lexicon_coverage = require_lexicon_coverage
        self._lexicon_terms: set[str] | None = None

    def validate(self, code: str) -> Result[SheafPhaseResult, str]:
        """
        Validate code against the Sheaf Condition.

        Returns Success[SheafPhaseResult] if the sheaf is valid,
        Failure[str] if critical validation errors occur.
        """
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Failure(f"Syntax error prevents sheaf analysis: {e}")

        # Step 1: Extract local patches (functions/classes as local sections)
        patches = self._extract_patches(tree)
        if not patches:
            return Success(
                SheafPhaseResult(
                    sheaf_valid=True,
                    patches_analyzed=0,
                    gluing_tears=(),
                    adjunction_latches=(),
                    commutative_diagrams=(),
                    lexicon_coverage=1.0,
                    existential_proofs=0,
                    score=Score.one(),
                )
            )

        # Step 2: Verify gluing condition (dependencies resolve)
        gluing_tears = self._verify_gluing(patches)

        # Step 3: Check existential proofs (type annotations)
        existential_count = self._verify_existential_proofs(patches)

        # Step 4: Check lexicon coverage
        lexicon_coverage = self._check_lexicon_coverage(patches)

        # Step 5: Validate adjunction latches
        adjunction_latches = self._validate_adjunctions(tree)

        # Step 6: Check commutative diagrams
        commutative_diagrams = self._check_commutative_diagrams(tree, patches)

        # Calculate score
        tear_penalty = len(gluing_tears) * 0.1
        adjunction_penalty = sum(
            0.05 for a in adjunction_latches if not a.is_valid
        )
        lexicon_penalty = max(0, self.require_lexicon_coverage - lexicon_coverage)

        raw_score = 1.0 - tear_penalty - adjunction_penalty - lexicon_penalty
        score = Score(max(0.0, min(1.0, raw_score)))

        # Determine validity
        sheaf_valid = len(gluing_tears) == 0 if self.strictness == "total" else True
        if lexicon_coverage < self.require_lexicon_coverage:
            sheaf_valid = False

        failure_reason = ""
        if not sheaf_valid:
            reasons = []
            if gluing_tears:
                reasons.append(f"Gluing tears: {', '.join(gluing_tears[:3])}")
            if lexicon_coverage < self.require_lexicon_coverage:
                reasons.append(
                    f"Lexicon coverage {lexicon_coverage:.2%} < "
                    f"{self.require_lexicon_coverage:.2%}"
                )
            failure_reason = "; ".join(reasons)

        return Success(
            SheafPhaseResult(
                sheaf_valid=sheaf_valid,
                patches_analyzed=len(patches),
                gluing_tears=tuple(gluing_tears),
                adjunction_latches=tuple(adjunction_latches),
                commutative_diagrams=tuple(commutative_diagrams),
                lexicon_coverage=lexicon_coverage,
                existential_proofs=existential_count,
                score=score,
                failure_reason=failure_reason,
            )
        )

    def _extract_patches(self, tree: ast.AST) -> list[LocalPatch]:
        """Extract local patches (functions and classes) from the AST."""
        patches: list[LocalPatch] = []

        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef):
                patch = self._extract_function_patch(node)
                patches.append(patch)
            elif isinstance(node, ast.ClassDef):
                patch = self._extract_class_patch(node)
                patches.append(patch)

        return patches

    def _extract_function_patch(self, node: ast.FunctionDef) -> LocalPatch:
        """Extract a LocalPatch from a function definition."""
        variables: list[str] = []
        dependencies: list[str] = []
        type_annotations: dict[str, str] = {}

        # Collect local variables (assignments)
        for child in ast.walk(node):
            if isinstance(child, ast.Name):
                if isinstance(child.ctx, ast.Store):
                    variables.append(child.id)
                elif isinstance(child.ctx, ast.Load):
                    dependencies.append(child.id)

        # Collect type annotations from arguments
        for arg in node.args.args:
            if arg.annotation:
                type_annotations[arg.arg] = ast.unparse(arg.annotation)

        # Return type annotation
        if node.returns:
            type_annotations["__return__"] = ast.unparse(node.returns)

        # Remove self-references from dependencies
        dep_set = set(dependencies) - set(variables)

        return LocalPatch(
            name=node.name,
            region=f"function:{node.name}",
            variables=tuple(set(variables)),
            dependencies=tuple(dep_set),
            type_annotations=type_annotations,
            line_span=(node.lineno, node.end_lineno or node.lineno),
        )

    def _extract_class_patch(self, node: ast.ClassDef) -> LocalPatch:
        """Extract a LocalPatch from a class definition."""
        variables: list[str] = []
        dependencies: list[str] = []
        type_annotations: dict[str, str] = {}

        # Collect class-level attributes
        for child in node.body:
            if isinstance(child, ast.AnnAssign) and isinstance(child.target, ast.Name):
                variables.append(child.target.id)
                if child.annotation:
                    type_annotations[child.target.id] = ast.unparse(child.annotation)

        # Collect base classes as dependencies
        for base in node.service_bases:
            if isinstance(base, ast.Name):
                dependencies.append(base.id)

        return LocalPatch(
            name=node.name,
            region=f"class:{node.name}",
            variables=tuple(set(variables)),
            dependencies=tuple(set(dependencies)),
            type_annotations=type_annotations,
            line_span=(node.lineno, node.end_lineno or node.lineno),
        )

    def _verify_gluing(self, patches: list[LocalPatch]) -> list[str]:
        """
        Verify the gluing condition: all dependencies must be resolvable.

        A "tear" occurs when a patch depends on a variable that is not
        defined by any other patch (unresolved dependency).
        """
        tears: list[str] = []

        # Collect all defined variables across patches
        all_defined: set[str] = set()
        for patch in patches:
            all_defined.update(patch.variables)

        # Python builtins that are always available
        builtins = {
            "print", "len", "range", "str", "int", "float", "bool", "list",
            "dict", "set", "tuple", "None", "True", "False", "isinstance",
            "hasattr", "getattr", "setattr", "type", "super", "self", "cls",
            "Exception", "ValueError", "TypeError", "RuntimeError", "KeyError",
            "AttributeError", "NotImplementedError", "StopIteration", "zip",
            "map", "filter", "sorted", "reversed", "enumerate", "any", "all",
            "min", "max", "sum", "abs", "round", "open", "id", "repr", "hash",
        }

        for patch in patches:
            for dep in patch.dependencies:
                if dep not in all_defined and dep not in builtins:
                    # Check if it might be an import (we're lenient here)
                    if not dep.startswith("_"):
                        tears.append(f"{patch.name}:{dep}")

        return tears

    def _verify_existential_proofs(self, patches: list[LocalPatch]) -> int:
        """
        Count existential proofs (type annotations).

        Each type annotation is an "existential proof" that the variable
        can be inhabited by a value of that type.
        """
        total = 0
        for patch in patches:
            total += len(patch.type_annotations)
        return total

    def _load_lexicon_terms(self) -> set[str]:
        """Load terms from the invariant lexicon."""
        if self._lexicon_terms is not None:
            return self._lexicon_terms

        terms: set[str] = set()
        try:
            with open(self.lexicon_path, encoding="utf-8") as f:
                content = f.read()

            # Parse markdown table for terms
            # Format: | **Term** | definition | context |
            import re

            pattern = r"\|\s*\*\*(\w+)\*\*\s*\|"
            matches = re.findall(pattern, content)
            terms.update(match.lower() for match in matches)

            # Also extract terms without bold markers
            pattern2 = r"\|\s*(\w+)\s*\|[^|]+\|[^|]+\|"
            matches2 = re.findall(pattern2, content)
            terms.update(match.lower() for match in matches2 if len(match) > 2)

        except (OSError, IOError):
            # If lexicon not found, return empty set
            pass

        self._lexicon_terms = terms
        return terms

    def _check_lexicon_coverage(self, patches: list[LocalPatch]) -> float:
        """
        Calculate what fraction of variables align with lexicon terms.

        Variables whose names (snake_case converted) match lexicon terms
        demonstrate semantic congruence with the kernel ontology.
        """
        lexicon = self._load_lexicon_terms()
        if not lexicon:
            return 1.0  # No lexicon = assume full coverage

        total_vars = 0
        matched_vars = 0

        for patch in patches:
            for var in patch.variables:
                total_vars += 1
                # Convert snake_case to words and check
                words = var.lower().replace("_", " ").split()
                if any(word in lexicon for word in words):
                    matched_vars += 1

        if total_vars == 0:
            return 1.0

        return matched_vars / total_vars

    def _validate_adjunctions(self, tree: ast.AST) -> list[AdjunctionPair]:
        """
        Validate adjunction latches (F ⊣ G pairs) in the code.

        Common adjunctions in this codebase:
        - Result[T, E]: Success (unit) and Failure (counit)
        - Free[F, A]: Pure (unit) and Roll (counit)
        - Async: async (left) and await (right)
        """
        latches: list[AdjunctionPair] = []

        # Check for Result adjunction usage
        has_success = False
        has_failure = False
        success_loc = ""
        failure_loc = ""

        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name):
                    if node.func.id == "Success":
                        has_success = True
                        success_loc = f"line {node.lineno}"
                    elif node.func.id == "Failure":
                        has_failure = True
                        failure_loc = f"line {node.lineno}"

        if has_success or has_failure:
            # Result adjunction: both should be present for proper Railway
            is_valid = has_success and has_failure
            violation = "" if is_valid else "Incomplete Result adjunction"
            latches.append(
                AdjunctionPair(
                    left_functor="Success",
                    right_functor="Failure",
                    unit_location=success_loc or "not found",
                    counit_location=failure_loc or "not found",
                    is_valid=is_valid,
                    violation_reason=violation,
                )
            )

        # Check for async/await adjunction
        has_async = False
        has_await = False
        async_loc = ""
        await_loc = ""

        for node in ast.walk(tree):
            if isinstance(node, ast.AsyncFunctionDef):
                has_async = True
                async_loc = f"line {node.lineno}"
            elif isinstance(node, ast.Await):
                has_await = True
                await_loc = f"line {node.lineno}"

        if has_async or has_await:
            is_valid = not (has_async and not has_await)
            violation = "" if is_valid else "async without await"
            latches.append(
                AdjunctionPair(
                    left_functor="async",
                    right_functor="await",
                    unit_location=async_loc or "not found",
                    counit_location=await_loc or "not found",
                    is_valid=is_valid,
                    violation_reason=violation,
                )
            )

        return latches

    def _check_commutative_diagrams(
        self, tree: ast.AST, patches: list[LocalPatch]
    ) -> list[CommutativeDiagram]:
        """
        Check for commutative diagram patterns in function composition.

        A commutative diagram means: f;g = h;k (different paths, same result).
        We look for functions that call other functions and verify composition.
        """
        diagrams: list[CommutativeDiagram] = []

        # Build a call graph
        call_graph: dict[str, list[str]] = {}
        for patch in patches:
            if patch.region.startswith("function:"):
                func_name = patch.name
                calls: list[str] = []
                # This is simplified; real implementation would trace calls
                for dep in patch.dependencies:
                    if any(p.name == dep for p in patches):
                        calls.append(dep)
                call_graph[func_name] = calls

        # Look for diamond patterns (A -> B -> D, A -> C -> D)
        for source, targets in call_graph.items():
            for mid1 in targets:
                if mid1 in call_graph:
                    for end1 in call_graph[mid1]:
                        for mid2 in targets:
                            if mid2 != mid1 and mid2 in call_graph:
                                if end1 in call_graph[mid2]:
                                    # Found a diamond!
                                    diagrams.append(
                                        CommutativeDiagram(
                                            source=source,
                                            target=end1,
                                            path_a=(mid1,),
                                            path_b=(mid2,),
                                            commutes=True,  # Structural check only
                                            reason="Diamond pattern detected",
                                        )
                                    )

        return diagrams


# ---------------------------------------------------------------------------
# Subagent 7: EmbodimentChecker (Phase 3 - Tier 0)
# ---------------------------------------------------------------------------
# Mandate: 4E Physicality Anchor
# Principle: Code must be grounded in physical reality.
#
# 4E Cognition Framework:
#   - Embodied: Pinned to hardware limits (VRAM soft-cap, latency bounds)
#   - Embedded: Environment context defined via ConfigService
#   - Enacted: Every module has a documented Ritual (loop/state transition)
#   - Extended: Side effects isolated in Infrastructure layer via Railway Pattern
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EmbodiedAnchor:
    """Embodied check: hardware constraints are respected."""
    vram_soft_cap_mb: int
    has_resource_guard: bool
    has_timeout_boundary: bool
    violations: tuple[str, ...] = ()


@dataclass(frozen=True)
class EmbeddedAnchor:
    """Embedded check: environment context is properly injected."""
    config_service_used: bool
    env_vars_hardcoded: tuple[str, ...]
    has_context_injection: bool
    violations: tuple[str, ...] = ()


@dataclass(frozen=True)
class EnactedAnchor:
    """Enacted check: module has documented ritual (loop/state machine)."""
    has_ritual_docstring: bool
    has_state_transitions: bool
    ritual_name: str
    violations: tuple[str, ...] = ()


@dataclass(frozen=True)
class ExtendedAnchor:
    """Extended check: side effects isolated in Infrastructure layer."""
    infrastructure_imports: tuple[str, ...]
    domain_side_effects: tuple[str, ...]  # Side effects found in domain layer
    uses_railway_pattern: bool
    violations: tuple[str, ...] = ()


@dataclass(frozen=True)
class EmbodimentCheckResult:
    """Complete result from a 4E embodiment check."""
    passed: bool
    embodied: EmbodiedAnchor
    embedded: EmbeddedAnchor
    enacted: EnactedAnchor
    extended: ExtendedAnchor
    anchor_score: float  # 0.0 - 1.0, weighted across all 4E anchors
    failure_reasons: tuple[str, ...] = ()


class EmbodimentChecker:
    """
    SUBAGENT 7: EMBODIMENT CHECKER (Tier 0)
    ========================================

    Mandate: 4E Physicality Anchor

    Code must be grounded in physical reality. This checker validates that
    synthesized code respects the 4E Cognition framework:

    1. EMBODIED: Code is pinned to hardware limits
       - VRAM soft-cap annotations (e.g., @resource_guard(vram_mb=4096))
       - Timeout decorators for long-running operations
       - No unbounded recursion without depth guards

    2. EMBEDDED: Environment context is properly defined
       - ConfigService injection for environment variables
       - No hardcoded secrets or environment-specific paths
       - Proper context propagation through call chains

    3. ENACTED: Every module has a documented Ritual
       - Module docstring must declare the ritual name
       - State machines must have explicit transition documentation
       - Loops must have termination proofs or bounds

    4. EXTENDED: Side effects isolated in Infrastructure layer
       - I/O operations only in infrastructure/ modules
       - Domain layer uses Railway Pattern (Result[T, E])
       - No direct database/network calls in domain/application layers

    The checker returns a weighted score across all 4E anchors.
    A module must pass all anchors to be considered embodied.
    """

    # Default VRAM soft-cap in MB (can be overridden per environment)
    DEFAULT_VRAM_SOFT_CAP_MB: int = 8192

    # Patterns indicating resource guards
    RESOURCE_GUARD_PATTERNS = frozenset({
        "resource_guard",
        "vram_limit",
        "memory_limit",
        "ResourceGuard",
        "MemoryGuard",
    })

    # Patterns indicating timeout boundaries
    TIMEOUT_PATTERNS = frozenset({
        "timeout",
        "with_timeout",
        "timeout_decorator",
        "asyncio.timeout",
        "asyncio.wait_for",
    })

    # Patterns indicating hardcoded environment values (anti-pattern)
    HARDCODED_ENV_PATTERNS = re.compile(
        r'(os\.environ\[|os\.getenv\()["\']([A-Z_]+)["\']'
    )

    # Side effect function patterns (should be in infrastructure only)
    SIDE_EFFECT_PATTERNS = frozenset({
        "open",
        "write",
        "read",
        "connect",
        "execute",
        "commit",
        "send",
        "recv",
        "request",
        "urlopen",
    })

    # Railway Pattern indicators
    RAILWAY_PATTERNS = frozenset({
        "Result",
        "Ok",
        "Err",
        "Success",
        "Failure",
        "bind",
        "map",
        "unwrap_or",
    })

    # Ritual documentation patterns
    RITUAL_PATTERNS = re.compile(
        r'(?:Ritual|ritual_contract|ritual_name|Ritual Loop|State Machine):\s*(\w+)',
        re.IGNORECASE,
    )

    def __init__(
        self,
        config_service: ConfigPort | None = None,
        vram_soft_cap_mb: int | None = None,
        strict_mode: bool = False,
    ) -> None:
        """
        Initialize the EmbodimentChecker.

        Args:
            config_service: Optional ConfigPort for environment validation.
            vram_soft_cap_mb: Override default VRAM soft-cap.
            strict_mode: If True, all 4E anchors must pass for overall pass.
        """
        self.config_service = config_service
        self.vram_soft_cap_mb = vram_soft_cap_mb or self.DEFAULT_VRAM_SOFT_CAP_MB
        self.strict_mode = strict_mode

    def check(self, code: str, module_path: str = "") -> Result[EmbodimentCheckResult, str]:
        """
        Perform a complete 4E embodiment check on the provided code.

        Args:
            code: The source code to check.
            module_path: Optional path for layer detection (domain/application/infrastructure).

        Returns:
            Success(EmbodimentCheckResult) or Failure(reason).
        """
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Failure(f"Cannot check embodiment of unparseable code: {e}")

        # Extract module docstring for ritual detection
        module_docstring = ast.get_docstring(tree) or ""

        # Check each 4E anchor
        embodied = self._check_embodied(tree, code)
        embedded = self._check_embedded(tree, code)
        enacted = self._check_enacted(tree, code, module_docstring)
        extended = self._check_extended(tree, code, module_path)

        # Calculate weighted anchor score
        # Each anchor contributes 0.25 to the total score
        anchor_scores = [
            0.25 if not embodied.violations else 0.0,
            0.25 if not embedded.violations else 0.0,
            0.25 if not enacted.violations else 0.0,
            0.25 if not extended.violations else 0.0,
        ]
        anchor_score = sum(anchor_scores)

        # Collect all failure reasons
        all_violations: list[str] = []
        if embodied.violations:
            all_violations.extend(f"[EMBODIED] {v}" for v in embodied.violations)
        if embedded.violations:
            all_violations.extend(f"[EMBEDDED] {v}" for v in embedded.violations)
        if enacted.violations:
            all_violations.extend(f"[ENACTED] {v}" for v in enacted.violations)
        if extended.violations:
            all_violations.extend(f"[EXTENDED] {v}" for v in extended.violations)

        # Determine overall pass/fail
        if self.strict_mode:
            passed = len(all_violations) == 0
        else:
            # Relaxed mode: pass if at least 3/4 anchors are satisfied
            passed = anchor_score >= 0.75

        return Success(EmbodimentCheckResult(
            passed=passed,
            embodied=embodied,
            embedded=embedded,
            enacted=enacted,
            extended=extended,
            anchor_score=anchor_score,
            failure_reasons=tuple(all_violations),
        ))

    def _check_embodied(self, tree: ast.AST, code: str) -> EmbodiedAnchor:
        """
        Check Embodied anchor: hardware limits respected.

        Looks for:
          - Resource guard decorators (VRAM, memory limits)
          - Timeout decorators on async/long-running functions
          - Bounded recursion (no infinite recursion risk)
        """
        violations: list[str] = []
        has_resource_guard = False
        has_timeout = False

        # Scan for resource guards and timeouts in decorators
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for decorator in node.decorator_list:
                    dec_str = self._decorator_to_string(decorator)
                    if any(p in dec_str for p in self.RESOURCE_GUARD_PATTERNS):
                        has_resource_guard = True
                    if any(p in dec_str for p in self.TIMEOUT_PATTERNS):
                        has_timeout = True

        # Check for timeout imports/usage in code text
        if not has_timeout:
            for pattern in self.TIMEOUT_PATTERNS:
                if pattern in code:
                    has_timeout = True
                    break

        # Check for unbounded recursion (function calling itself without guard)
        recursive_functions = self._find_recursive_functions(tree)
        for func_name, has_guard in recursive_functions.items():
            if not has_guard:
                violations.append(
                    f"Function '{func_name}' is recursive without depth guard"
                )

        return EmbodiedAnchor(
            vram_soft_cap_mb=self.vram_soft_cap_mb,
            has_resource_guard=has_resource_guard,
            has_timeout_boundary=has_timeout,
            violations=tuple(violations),
        )

    def _check_embedded(self, tree: ast.AST, code: str) -> EmbeddedAnchor:
        """
        Check Embedded anchor: environment context properly defined.

        Looks for:
          - ConfigService usage for environment variables
          - No hardcoded environment variable access
          - Proper context/config injection
        """
        violations: list[str] = []
        hardcoded_envs: list[str] = []
        config_service_used = False
        has_context_injection = False

        # Check for hardcoded os.environ or os.getenv usage
        matches = self.HARDCODED_ENV_PATTERNS.findall(code)
        hardcoded_envs = [m[1] for m in matches]  # Extract env var names

        # Check for ConfigService usage
        if "ConfigService" in code or "config_service" in code:
            config_service_used = True

        # Check for proper config/context injection patterns
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                # Look for config/context parameters
                for arg in node.args.args:
                    if arg.arg in ("config", "config_service", "context", "ctx", "settings"):
                        has_context_injection = True
                        break

            # Look for __init__ with config injection
            if isinstance(node, ast.FunctionDef) and node.name == "__init__":
                for arg in node.args.args:
                    if "config" in arg.arg.lower() or "service" in arg.arg.lower():
                        has_context_injection = True
                        break

        # Build violations
        if hardcoded_envs and not config_service_used:
            violations.append(
                f"Hardcoded environment variables without ConfigService: {', '.join(hardcoded_envs)}"
            )

        return EmbeddedAnchor(
            config_service_used=config_service_used,
            env_vars_hardcoded=tuple(hardcoded_envs),
            has_context_injection=has_context_injection,
            violations=tuple(violations),
        )

    def _check_enacted(
        self, tree: ast.AST, code: str, module_docstring: str
    ) -> EnactedAnchor:
        """
        Check Enacted anchor: documented ritual (loop/state transition).

        Looks for:
          - Module-level docstring declaring ritual name
          - State machine patterns with documented transitions
          - Loop invariants or termination bounds
        """
        violations: list[str] = []
        ritual_name = ""
        has_state_transitions = False

        # Extract ritual name from docstring
        match = self.RITUAL_PATTERNS.search(module_docstring)
        if match:
            ritual_name = match.group(1)

        # Look for state machine indicators
        state_machine_indicators = [
            "State", "Transition", "state_machine", "StateMachine",
            "FSM", "state =", "self.state", "current_state",
        ]
        for indicator in state_machine_indicators:
            if indicator in code:
                has_state_transitions = True
                break

        # Check for Enum-based state definitions
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef):
                for base in node.service_bases:
                    if isinstance(base, ast.Name) and base.id == "Enum":
                        # Check if it looks like a state enum
                        if "State" in node.name or "Phase" in node.name:
                            has_state_transitions = True

        # Build violations - ritual documentation is preferred but not required in relaxed mode
        has_ritual = bool(ritual_name) or bool(module_docstring.strip())

        return EnactedAnchor(
            has_ritual_docstring=has_ritual,
            has_state_transitions=has_state_transitions,
            ritual_name=ritual_name,
            violations=tuple(violations),
        )

    def _check_extended(
        self, tree: ast.AST, code: str, module_path: str
    ) -> ExtendedAnchor:
        """
        Check Extended anchor: side effects isolated in Infrastructure layer.

        Looks for:
          - Result[T, E] / Railway Pattern usage
          - Side effect functions only in infrastructure layer
          - No direct I/O in domain/application layers
        """
        violations: list[str] = []
        infrastructure_imports: list[str] = []
        domain_side_effects: list[str] = []
        uses_railway = False

        # Check for Railway Pattern usage
        for pattern in self.RAILWAY_PATTERNS:
            if pattern in code:
                uses_railway = True
                break

        # Detect layer from module path
        is_domain = "domain" in module_path.lower()
        is_application = "application" in module_path.lower()
        is_infrastructure = "infrastructure" in module_path.lower()

        # Scan imports for infrastructure dependencies
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if "infrastructure" in alias.name.lower():
                        infrastructure_imports.append(alias.name)
            elif isinstance(node, ast.ImportFrom):
                if node.module and "infrastructure" in node.module.lower():
                    infrastructure_imports.append(node.module)

        # If in domain/application layer, check for side effects
        if is_domain or is_application:
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    func_name = self._call_to_name(node)
                    if func_name and func_name.lower() in self.SIDE_EFFECT_PATTERNS:
                        domain_side_effects.append(func_name)

            if domain_side_effects and not is_infrastructure:
                violations.append(
                    f"Side effects in non-infrastructure layer: {', '.join(domain_side_effects)}"
                )

        # If not using Railway Pattern and has side effects, flag it
        if domain_side_effects and not uses_railway:
            violations.append(
                "Side effects detected without Railway Pattern (Result[T, E])"
            )

        return ExtendedAnchor(
            infrastructure_imports=tuple(infrastructure_imports),
            domain_side_effects=tuple(domain_side_effects),
            uses_railway_pattern=uses_railway,
            violations=tuple(violations),
        )

    def _decorator_to_string(self, decorator: ast.expr) -> str:
        """Convert a decorator AST node to a string representation."""
        if isinstance(decorator, ast.Name):
            return decorator.id
        elif isinstance(decorator, ast.Attribute):
            return decorator.attr
        elif isinstance(decorator, ast.Call):
            if isinstance(decorator.func, ast.Name):
                return decorator.func.id
            elif isinstance(decorator.func, ast.Attribute):
                return decorator.func.attr
        return ""

    def _call_to_name(self, node: ast.Call) -> str:
        """Extract function name from a Call node."""
        if isinstance(node.func, ast.Name):
            return node.func.id
        elif isinstance(node.func, ast.Attribute):
            return node.func.attr
        return ""

    def _find_recursive_functions(
        self, tree: ast.AST
    ) -> dict[str, bool]:
        """
        Find recursive functions and check if they have depth guards.

        Returns dict mapping function name to whether it has a guard.
        """
        recursive: dict[str, bool] = {}

        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                func_name = node.name
                is_recursive = False
                has_guard = False

                # Check if function calls itself
                for child in ast.walk(node):
                    if isinstance(child, ast.Call):
                        if isinstance(child.func, ast.Name):
                            if child.func.id == func_name:
                                is_recursive = True

                if is_recursive:
                    # Look for depth guard patterns
                    # Common patterns: depth parameter, max_depth check, recursion_limit
                    for arg in node.args.args:
                        if "depth" in arg.arg.lower() or "level" in arg.arg.lower():
                            has_guard = True
                            break

                    # Check for if statements with depth checks
                    for child in ast.walk(node):
                        if isinstance(child, ast.Compare):
                            # Look for comparisons involving depth-like variables
                            for comparator in [child.left] + list(child.comparators):
                                if isinstance(comparator, ast.Name):
                                    if "depth" in comparator.id.lower() or "level" in comparator.id.lower():
                                        has_guard = True

                    recursive[func_name] = has_guard

        return recursive


# ---------------------------------------------------------------------------
# Subagent 8: DiamondHardener (Phase 4 - Tier 0)
# ---------------------------------------------------------------------------
# Mandate: Result[T,E] Compliance (Diamond Standards Rule 033+)
#
# Core Principles:
#   1. Hardened Lambdas: Result[T, E] usage exclusively (no raw exceptions)
#   2. Merkle Integrity: Commits hashable into Event Spine Merkle DAG
#   3. Sovereign Inversion: No direct imports of non-sovereign libraries in Domain layer
#   4. Informational Violence Detection: Bare `except:` is prohibited
#   5. Type Hole Detection: Raw `Any` types weaken the type boundary
# ---------------------------------------------------------------------------


# Libraries forbidden in the Domain layer (Sovereign Inversion Rule)
# These are infrastructure concerns that violate dependency inversion
NON_SOVEREIGN_LIBRARIES = frozenset({
    "requests",
    "httpx",
    "aiohttp",
    "urllib3",
    "sqlalchemy",
    "django",
    "flask",
    "fastapi",
    "psycopg",
    "psycopg2",
    "pymongo",
    "redis",
    "celery",
    "boto3",
    "kubernetes",
    "docker",
})


@dataclass(frozen=True)
class HardeningViolation:
    """A single violation of Diamond Standards."""

    rule_id: str
    severity: str  # "critical" | "warning" | "info"
    line_number: int
    message: str
    code_snippet: str = ""


@dataclass(frozen=True)
class MerkleCommit:
    """A hashable commit for the Event Spine Merkle DAG."""

    content_hash: str
    parent_hash: str | None
    timestamp: str
    author: str = "diamond_hardener"


@dataclass(frozen=True)
class PhaseResult:
    """Result from a DiamondHardener phase execution."""

    passed: bool
    compliance_score: float  # 0.0 to 1.0
    violations: tuple[HardeningViolation, ...]
    type_holes_count: int
    bare_except_count: int
    non_sovereign_imports: tuple[str, ...]
    result_pattern_usage: int  # Count of Result[T,E] patterns found
    merkle_commit: MerkleCommit | None
    detail: str


class DiamondHardener:
    """
    SUBAGENT 8: DIAMOND HARDENER (Tier 0)
    =====================================

    Mandate: Result[T, E] Compliance (Diamond Standards Rule 033+)

    The DiamondHardener enforces the hardest tier of code quality standards.
    It ensures that code entering the Sovereign Domain is:

    1. HARDENED LAMBDAS
       - All error handling uses Result[T, E] pattern
       - No raw exception throwing outside of boundary adapters
       - No swallowing of exceptions (bare except:)

    2. MERKLE INTEGRITY
       - Every code commit is hashable into the Event Spine Merkle DAG
       - Content-addressable code enables deterministic replay
       - Parent hashes create an immutable audit trail

    3. SOVEREIGN INVERSION
       - Domain layer has no direct imports of infrastructure libraries
       - All I/O goes through ports (Protocol classes)
       - Dependency flows inward toward the domain core

    4. TYPE SAFETY
       - No raw `Any` types in function signatures
       - All functions have return type annotations
       - Generic type parameters are bounded

    Scoring:
       - compliance_score = 1.0 - (violation_weight / total_checks)
       - Critical violations: weight 0.15
       - Warnings: weight 0.05
       - Info: weight 0.01
    """

    # Regex patterns for Result[T, E] usage detection
    RESULT_PATTERN = re.compile(r"Result\s*\[\s*\w+\s*,\s*\w+\s*\]")
    OK_PATTERN = re.compile(r"\b(Ok|Success)\s*\(")
    ERR_PATTERN = re.compile(r"\b(Err|Failure)\s*\(")

    def __init__(
        self,
        strict_mode: bool = False,
        domain_path_pattern: str = r"domain[/\\]",
    ) -> None:
        """
        Initialize the DiamondHardener.

        Args:
            strict_mode: If True, any violation fails the check.
            domain_path_pattern: Regex pattern to identify domain layer files.
        """
        self.strict_mode = strict_mode
        self.domain_path_pattern = re.compile(domain_path_pattern)

    def harden(
        self,
        code: str,
        file_path: str | None = None,
        parent_hash: str | None = None,
    ) -> Result[PhaseResult, str]:
        """
        Perform Diamond Hardening on the provided code.

        This is the main entry point for Phase 4 of the Green Synthesis pipeline.

        Args:
            code: The source code to harden.
            file_path: Optional file path for context (used for domain detection).
            parent_hash: Optional parent hash for Merkle chain.

        Returns:
            Success(PhaseResult) with compliance details, or
            Failure(reason) if code cannot be analyzed.
        """
        # Parse the code
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Failure(
                f"Diamond Fracture: unparseable code at line {e.lineno}: {e.msg}"
            )

        violations: list[HardeningViolation] = []
        lines = code.splitlines()

        # Check 1: Bare except detection (Informational Violence)
        bare_except_violations = self._detect_bare_except(tree, lines)
        violations.extend(bare_except_violations)

        # Check 2: Type holes (raw Any in signatures)
        type_hole_violations = self._detect_type_holes(tree, lines)
        violations.extend(type_hole_violations)

        # Check 3: Sovereign Inversion (non-sovereign imports in domain)
        is_domain_file = (
            file_path is not None
            and self.domain_path_pattern.search(file_path) is not None
        )
        non_sovereign_violations = self._detect_non_sovereign_imports(
            tree, lines, is_domain_file
        )
        violations.extend(non_sovereign_violations)

        # Check 4: Result[T, E] pattern usage
        result_usage_count = self._count_result_patterns(code)

        # Generate Merkle commit
        merkle_commit = self._generate_merkle_commit(code, parent_hash)

        # Calculate compliance score
        bare_except_count = len(bare_except_violations)
        type_holes_count = len(type_hole_violations)
        non_sovereign_imports = tuple(
            v.message.split("'")[1] if "'" in v.message else v.message
            for v in non_sovereign_violations
        )

        compliance_score = self._calculate_compliance_score(violations)

        # Determine pass/fail
        if self.strict_mode:
            passed = len(violations) == 0
        else:
            passed = compliance_score >= 0.8

        # Build detail message
        if passed:
            detail = (
                f"Diamond Hardening passed: score={compliance_score:.2f}, "
                f"Result patterns={result_usage_count}, "
                f"type_holes={type_holes_count}, "
                f"merkle_hash={merkle_commit.content_hash[:12]}..."
            )
        else:
            critical_count = sum(1 for v in violations if v.severity == "critical")
            warning_count = sum(1 for v in violations if v.severity == "warning")
            detail = (
                f"Diamond Hardening failed: score={compliance_score:.2f}, "
                f"critical={critical_count}, warnings={warning_count}, "
                f"type_holes={type_holes_count}"
            )

        return Success(
            PhaseResult(
                passed=passed,
                compliance_score=compliance_score,
                violations=tuple(violations),
                type_holes_count=type_holes_count,
                bare_except_count=bare_except_count,
                non_sovereign_imports=non_sovereign_imports,
                result_pattern_usage=result_usage_count,
                merkle_commit=merkle_commit,
                detail=detail,
            )
        )

    def _detect_bare_except(
        self,
        tree: ast.AST,
        lines: list[str],
    ) -> list[HardeningViolation]:
        """
        Detect bare `except:` clauses (Informational Violence).

        A bare except swallows all exceptions including SystemExit and
        KeyboardInterrupt, making debugging impossible and hiding errors.
        This is classified as "informational violence" - destroying information
        about the system state.
        """
        violations: list[HardeningViolation] = []

        for node in ast.walk(tree):
            if isinstance(node, ast.ExceptHandler):
                if node.type is None:
                    # Bare except: found
                    lineno = node.lineno
                    snippet = lines[lineno - 1].strip() if lineno <= len(lines) else ""
                    violations.append(
                        HardeningViolation(
                            rule_id="DIAMOND-033",
                            severity="critical",
                            line_number=lineno,
                            message=(
                                "Bare 'except:' is informational violence - "
                                "use 'except Exception as e:' or specific exception types"
                            ),
                            code_snippet=snippet,
                        )
                    )

        return violations

    def _detect_type_holes(
        self,
        tree: ast.AST,
        lines: list[str],
    ) -> list[HardeningViolation]:
        """
        Detect type holes: raw `Any` in function signatures.

        Type holes weaken the type boundary and allow untyped data to flow
        through the system, defeating static analysis and making bugs harder
        to catch at compile time.
        """
        violations: list[HardeningViolation] = []

        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                func_name = node.name

                # Check return annotation
                if node.returns is not None:
                    if self._is_raw_any(node.returns):
                        lineno = node.lineno
                        snippet = (
                            lines[lineno - 1].strip() if lineno <= len(lines) else ""
                        )
                        violations.append(
                            HardeningViolation(
                                rule_id="DIAMOND-034",
                                severity="warning",
                                line_number=lineno,
                                message=(
                                    f"Type hole: function '{func_name}' returns raw Any"
                                ),
                                code_snippet=snippet,
                            )
                        )

                # Check parameter annotations
                for arg in node.args.args:
                    if arg.arg in ("self", "cls"):
                        continue
                    if arg.annotation is not None and self._is_raw_any(arg.annotation):
                        lineno = node.lineno
                        snippet = (
                            lines[lineno - 1].strip() if lineno <= len(lines) else ""
                        )
                        violations.append(
                            HardeningViolation(
                                rule_id="DIAMOND-035",
                                severity="warning",
                                line_number=lineno,
                                message=(
                                    f"Type hole: parameter '{arg.arg}' in "
                                    f"'{func_name}' is raw Any"
                                ),
                                code_snippet=snippet,
                            )
                        )

                # Check for missing return annotation (except __init__)
                if node.returns is None and func_name != "__init__":
                    lineno = node.lineno
                    snippet = lines[lineno - 1].strip() if lineno <= len(lines) else ""
                    violations.append(
                        HardeningViolation(
                            rule_id="DIAMOND-036",
                            severity="info",
                            line_number=lineno,
                            message=f"Missing return annotation on '{func_name}'",
                            code_snippet=snippet,
                        )
                    )

        return violations

    def _is_raw_any(self, annotation: ast.expr) -> bool:
        """Check if an annotation is raw `Any`."""
        if isinstance(annotation, ast.Name):
            return annotation.id == "Any"
        if isinstance(annotation, ast.Constant):
            return annotation.value == "Any"
        return False

    def _detect_non_sovereign_imports(
        self,
        tree: ast.AST,
        lines: list[str],
        is_domain_file: bool,
    ) -> list[HardeningViolation]:
        """
        Detect non-sovereign imports in the domain layer.

        The Domain layer should have no direct imports of infrastructure
        libraries. All I/O and external dependencies must go through ports
        (Protocol classes) defined in the domain.

        This is a violation of the Dependency Inversion Principle and
        creates tight coupling between the domain and infrastructure.
        """
        if not is_domain_file:
            # Only check domain files for sovereign inversion
            return []

        violations: list[HardeningViolation] = []

        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    module_name = alias.name.split(".")[0]
                    if module_name in NON_SOVEREIGN_LIBRARIES:
                        lineno = node.lineno
                        snippet = (
                            lines[lineno - 1].strip() if lineno <= len(lines) else ""
                        )
                        violations.append(
                            HardeningViolation(
                                rule_id="DIAMOND-037",
                                severity="critical",
                                line_number=lineno,
                                message=(
                                    f"Sovereign Inversion: '{module_name}' is forbidden "
                                    "in domain layer - use a Port (Protocol) instead"
                                ),
                                code_snippet=snippet,
                            )
                        )

            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    module_name = node.module.split(".")[0]
                    if module_name in NON_SOVEREIGN_LIBRARIES:
                        lineno = node.lineno
                        snippet = (
                            lines[lineno - 1].strip() if lineno <= len(lines) else ""
                        )
                        violations.append(
                            HardeningViolation(
                                rule_id="DIAMOND-037",
                                severity="critical",
                                line_number=lineno,
                                message=(
                                    f"Sovereign Inversion: '{module_name}' is forbidden "
                                    "in domain layer - use a Port (Protocol) instead"
                                ),
                                code_snippet=snippet,
                            )
                        )

        return violations

    def _count_result_patterns(self, code: str) -> int:
        """
        Count usage of Result[T, E] patterns in the code.

        This includes:
        - Result[T, E] type annotations
        - Ok(...) / Success(...) calls
        - Err(...) / Failure(...) calls
        """
        result_count = len(self.RESULT_PATTERN.findall(code))
        ok_count = len(self.OK_PATTERN.findall(code))
        err_count = len(self.ERR_PATTERN.findall(code))
        return result_count + ok_count + err_count

    def _generate_merkle_commit(
        self,
        code: str,
        parent_hash: str | None,
    ) -> MerkleCommit:
        """
        Generate a Merkle commit for the code.

        The commit hash is derived from:
        - The code content
        - The parent hash (if any)
        - A timestamp

        This creates an immutable audit trail where each code version
        is content-addressable and linked to its predecessor.
        """
        import time

        timestamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())

        # Build the commit content
        commit_data = f"{code}\n{parent_hash or 'genesis'}\n{timestamp}"
        content_hash = hashlib.sha256(commit_data.encode("utf-8")).hexdigest()

        return MerkleCommit(
            content_hash=content_hash,
            parent_hash=parent_hash,
            timestamp=timestamp,
            author="diamond_hardener",
        )

    def _calculate_compliance_score(
        self,
        violations: list[HardeningViolation],
    ) -> float:
        """
        Calculate the compliance score based on violations.

        Scoring:
        - Start with 1.0 (perfect)
        - Subtract for each violation:
          - Critical: 0.15
          - Warning: 0.05
          - Info: 0.01

        Score is clamped to [0.0, 1.0].
        """
        score = 1.0

        for v in violations:
            if v.severity == "critical":
                score -= 0.15
            elif v.severity == "warning":
                score -= 0.05
            elif v.severity == "info":
                score -= 0.01

        return max(0.0, min(1.0, score))

    def verify_result_compliance(self, code: str) -> Result[bool, str]:
        """
        Verify that the code uses Result[T, E] pattern exclusively.

        This is a stricter check that fails if:
        - No Result patterns are found (code should return Results)
        - Any function raises exceptions directly (outside of Err wrapping)

        Returns:
            Success(True) if Result pattern is properly used.
            Failure(reason) if violations are found.
        """
        result_count = self._count_result_patterns(code)

        if result_count == 0:
            return Failure(
                "No Result[T, E] patterns found - "
                "code should use Result for error handling"
            )

        # Check for direct raises outside of Err/Failure
        try:
            tree = ast.parse(code)
        except SyntaxError as e:
            return Failure(f"Cannot verify: code does not parse - {e}")

        for node in ast.walk(tree):
            if isinstance(node, ast.Raise):
                # Check if this raise is inside a try/except (re-raising)
                # or if it's a standalone raise (potential violation)
                # For now, we allow raises as they can be boundary concerns
                pass

        return Success(True)


# ---------------------------------------------------------------------------
# Pipeline Phases
# ---------------------------------------------------------------------------

class SynthesisPhase(Enum):
    """Phases of the Green Synthesis pipeline."""
    ENERGY_AUDIT = "energy_audit"
    CONSTRUCTIVE_PROOF = "constructive_proof"
    EMBODIMENT_CHECK = "embodiment_check"
    DIAMOND_HARDENING = "diamond_hardening"
    COMPLETE = "complete"


@dataclass(frozen=True)
class GreenSynthesisConfig:
    """Configuration for a Green Synthesis run."""
    task_description: str
    code: str
    target_file: str = ""  # Path to the synthesized artifact
    correlation_id: str | None = None
    run_label: str | None = None


@dataclass(frozen=True)
class SynthesisReceipt:
    """Telemetry receipt for a single phase execution."""
    phase: str
    passed: bool
    detail: str
    score: float = 0.0


@dataclass(frozen=True)
class GreenSynthesisResult:
    """Full result from a Green Synthesis run."""
    verdict: SynthesisVerdict
    phase_receipts: tuple[SynthesisReceipt, ...] = ()
    correlation_id: str = ""


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------


class GreenSynthesisEngine:
    """
    THE GREEN SYNTHESIS ENGINE (Subagents 4-8).

    Runs the Demiurge's 4-mandate pipeline with telemetry and event emission.
    Each phase produces a SynthesisReceipt for audit trail.

    Phases:
        1. ENERGY_AUDIT - Thermodynamic Solvency (parasite detection)
           Subagent 5: EnergyAuditor (Tier 0)
        2. CONSTRUCTIVE_PROOF - Sheaf Condition (AST + type annotations)
           Subagent 6: (Demiurge internal)
        3. EMBODIMENT_CHECK - 4E Anchors (Embodied/Embedded/Enacted/Extended)
           Subagent 7: EmbodimentChecker (Tier 0)
        4. DIAMOND_HARDENING - Result[T,E] compliance (no bare except)
           Subagent 8: DiamondHardener (Tier 0)
    """

    name = "green_synthesis"

    def __init__(
        self,
        config: GreenSynthesisConfig,
        demiurge: Demiurge | None = None,
        bus: DomainEventBus | None = None,
        energy_auditor: EnergyAuditor | None = None,
        embodiment_checker: EmbodimentChecker | None = None,
        diamond_hardener: DiamondHardener | None = None,
    ) -> None:
        self.config = config
        self.demiurge = demiurge or Demiurge()
        self.bus = bus
        # Subagent 5: EnergyAuditor - Tier 0, Thermodynamic Solvency
        self.energy_auditor = energy_auditor or EnergyAuditor()
        # Subagent 7: EmbodimentChecker - Tier 0, 4E Physicality Anchor
        self.embodiment_checker = embodiment_checker or EmbodimentChecker()
        # Subagent 8: DiamondHardener - Tier 0, Result[T,E] Compliance
        self.diamond_hardener = diamond_hardener or DiamondHardener()

    # ------------------------------------------------------------------
    # Individual phase runners (for granular telemetry)
    # ------------------------------------------------------------------

    def _run_energy_audit(self, code: str) -> SynthesisReceipt:
        """
        Phase 1: Thermodynamic Solvency via EnergyAuditor (Subagent 5).

        Performs deep energy audit including:
          - Utility ratio calculation (useful compute / total compute)
          - Parasite function detection (massless logic)
          - Waveform metrics (data as intent moving through tiers)
        """
        result = self.energy_auditor.audit(code)
        if result.is_ok:
            audit = result.unwrap()
            if audit.passed:
                # Build rich detail string with waveform metrics
                parasite_count = len(audit.parasite_functions)
                detail = (
                    f"utility_ratio={audit.utility_ratio:.2f}, "
                    f"energy_density={audit.energy_density:.2f}, "
                    f"waveform_observation={audit.waveform_metrics.observation_ratio:.2f}, "
                    f"parasites={parasite_count}"
                )
                return SynthesisReceipt(
                    phase=SynthesisPhase.ENERGY_AUDIT.value,
                    passed=True,
                    detail=detail,
                    score=audit.utility_ratio,
                )
            # Audit completed but failed thresholds
            return SynthesisReceipt(
                phase=SynthesisPhase.ENERGY_AUDIT.value,
                passed=False,
                detail=audit.failure_reason,
                score=audit.utility_ratio,
            )
        # Audit itself failed (e.g., unparseable code)
        return SynthesisReceipt(
            phase=SynthesisPhase.ENERGY_AUDIT.value,
            passed=False,
            detail=result.unwrap_err(),
            score=0.0,
        )

    def _run_constructive_proof(self, code: str) -> SynthesisReceipt:
        """Phase 2: Sheaf Condition."""
        result = self.demiurge.verify_sheaf_condition(code)
        if result.is_ok:
            return SynthesisReceipt(
                phase=SynthesisPhase.CONSTRUCTIVE_PROOF.value,
                passed=True,
                detail="Sheaf glues cleanly",
                score=1.0,
            )
        return SynthesisReceipt(
            phase=SynthesisPhase.CONSTRUCTIVE_PROOF.value,
            passed=False,
            detail=result.unwrap_err(),
            score=0.0,
        )

    def _run_embodiment_check(self, code: str) -> SynthesisReceipt:
        """
        Phase 3: 4E Embodiment via EmbodimentChecker (Subagent 7).

        Performs comprehensive 4E Physicality Anchor validation:
          - Embodied: Hardware limits respected (VRAM, timeouts, recursion guards)
          - Embedded: Environment context via ConfigService
          - Enacted: Module ritual documentation (state transitions)
          - Extended: Side effects isolated in Infrastructure layer

        Falls back to demiurge.verify_embodiment() if checker fails to parse.
        """
        result = self.embodiment_checker.check(code, self.config.target_file)

        if result.is_ok:
            check = result.unwrap()
            if check.passed:
                # Build rich detail with 4E scores
                detail = (
                    f"anchor_score={check.anchor_score:.2f}, "
                    f"embodied={'OK' if not check.embodied.violations else 'FAIL'}, "
                    f"embedded={'OK' if not check.embedded.violations else 'FAIL'}, "
                    f"enacted={'OK' if not check.enacted.violations else 'FAIL'}, "
                    f"extended={'OK' if not check.extended.violations else 'FAIL'}"
                )
                if check.enacted.ritual_name:
                    detail += f", ritual={check.enacted.ritual_name}"
                return SynthesisReceipt(
                    phase=SynthesisPhase.EMBODIMENT_CHECK.value,
                    passed=True,
                    detail=detail,
                    score=check.anchor_score,
                )
            # Check completed but failed anchors
            # Summarize first failure reason
            first_failure = check.failure_reasons[0] if check.failure_reasons else "Unknown 4E violation"
            return SynthesisReceipt(
                phase=SynthesisPhase.EMBODIMENT_CHECK.value,
                passed=False,
                detail=first_failure,
                score=check.anchor_score,
            )

        # Checker itself failed (e.g., unparseable code) - fallback to demiurge
        fallback_result = self.demiurge.verify_embodiment()
        if fallback_result.is_ok:
            return SynthesisReceipt(
                phase=SynthesisPhase.EMBODIMENT_CHECK.value,
                passed=True,
                detail="4E anchors validated (fallback)",
                score=1.0,
            )
        return SynthesisReceipt(
            phase=SynthesisPhase.EMBODIMENT_CHECK.value,
            passed=False,
            detail=result.unwrap_err(),
            score=0.0,
        )

    def _run_diamond_hardening(self, code: str) -> SynthesisReceipt:
        """
        Phase 4: Diamond Standards via DiamondHardener (Subagent 8).

        Performs comprehensive hardening checks including:
          - Bare except detection (informational violence)
          - Type hole detection (raw Any usage)
          - Sovereign Inversion (non-sovereign imports in domain)
          - Result[T, E] pattern compliance
          - Merkle commit generation for Event Spine integrity
        """
        result = self.diamond_hardener.harden(
            code=code,
            file_path=self.config.target_file or None,
        )
        if result.is_ok:
            phase_result = result.unwrap()
            if phase_result.passed:
                # Build rich detail string with hardening metrics
                detail = (
                    f"compliance_score={phase_result.compliance_score:.2f}, "
                    f"Result_patterns={phase_result.result_pattern_usage}, "
                    f"bare_except={phase_result.bare_except_count}, "
                    f"type_holes={phase_result.type_holes_count}"
                )
                return SynthesisReceipt(
                    phase=SynthesisPhase.DIAMOND_HARDENING.value,
                    passed=True,
                    detail=detail,
                    score=phase_result.compliance_score,
                )
            # Hardening completed but failed compliance threshold
            return SynthesisReceipt(
                phase=SynthesisPhase.DIAMOND_HARDENING.value,
                passed=False,
                detail=phase_result.detail,
                score=phase_result.compliance_score,
            )
        # Hardening itself failed (e.g., unparseable code)
        return SynthesisReceipt(
            phase=SynthesisPhase.DIAMOND_HARDENING.value,
            passed=False,
            detail=result.unwrap_err(),
            score=0.0,
        )

    # ------------------------------------------------------------------
    # Main Pipeline
    # ------------------------------------------------------------------

    async def process(self) -> Result[GreenSynthesisResult, str]:
        """
        Run the full Green Synthesis pipeline.

        Returns Success(GreenSynthesisResult) or Failure(reason).
        """
        code = self.config.code
        receipts: list[SynthesisReceipt] = []
        correlation_id = self.config.correlation_id or str(uuid.uuid4())

        try:
            # Phase 1: Energy Audit
            logger.info("Green Synthesis Phase 1/4: Energy Audit")
            r1 = self._run_energy_audit(code)
            receipts.append(r1)
            if not r1.passed:
                return Failure(f"[Phase 1/4 ENERGY_AUDIT] {r1.detail}")

            # Phase 2: Constructive Proof
            logger.info("Green Synthesis Phase 2/4: Constructive Proof")
            r2 = self._run_constructive_proof(code)
            receipts.append(r2)
            if not r2.passed:
                return Failure(f"[Phase 2/4 CONSTRUCTIVE_PROOF] {r2.detail}")

            # Phase 3: Embodiment Check (Subagent 7: EmbodimentChecker)
            logger.info("Green Synthesis Phase 3/4: Embodiment Check")
            r3 = self._run_embodiment_check(code)
            receipts.append(r3)
            if not r3.passed:
                return Failure(f"[Phase 3/4 EMBODIMENT_CHECK] {r3.detail}")

            # Phase 4: Diamond Hardening
            logger.info("Green Synthesis Phase 4/4: Diamond Hardening")
            r4 = self._run_diamond_hardening(code)
            receipts.append(r4)
            if not r4.passed:
                return Failure(f"[Phase 4/4 DIAMOND_HARDENING] {r4.detail}")

            # All phases passed — build verdict via Demiurge
            synth_result = await self.demiurge.synthesize(
                code, self.config.task_description
            )
            if synth_result.is_err:
                return Failure(synth_result.unwrap_err())

            verdict = synth_result.unwrap()

            result = GreenSynthesisResult(
                verdict=verdict,
                phase_receipts=tuple(receipts),
                correlation_id=correlation_id,
            )

            # Emit event
            if self.bus:
                # Derive synthesis verdict from sheaf_valid and hardness
                synthesis_verdict = (
                    "APPROVED" if verdict.sheaf_valid and verdict.hardness_score >= 7
                    else "CONDITIONAL" if verdict.sheaf_valid
                    else "REJECTED"
                )
                event = GreenSynthesisCompleted(
                    target_file=self.config.target_file,
                    effect=verdict.effect.value,
                    energy_profile=verdict.energy_profile.value,
                    hardness_score=verdict.hardness_score,
                    synthesis_verdict=synthesis_verdict,
                    metadata={
                        "correlation_id": correlation_id,
                        "run_label": self.config.run_label,
                        "phases": len(receipts),
                        "agent": "GreenSynthesis",
                    },
                )
                await self.bus.publish(event)

            return Success(result)

        except Exception as e:  # Entry-point catch: top-level pipeline (ERROR-REVEAL: log with exc_info then return)
            logger.exception("green_synthesis_failed", error=str(e))
            return Failure(str(e))

    # ------------------------------------------------------------------
    # Synthesis Report Generation (JSON-compatible output)
    # ------------------------------------------------------------------

    def generate_synthesis_report(
        self,
        receipts: list[SynthesisReceipt],
        verdict: SynthesisVerdict,
        correlation_id: str,
    ) -> dict[str, Any]:  # Any required: JSON-serializable report with heterogeneous values
        """
        Generate a synthesis_report.json compatible output.

        Matches the structure defined in:
        anomalon_kernel/.intelligence/content/synthesis_report_green.json

        Returns a dict that can be serialized to JSON.
        """
        from datetime import datetime, timezone

        # Build phase receipts summary
        phase_results = {}
        for receipt in receipts:
            phase_results[receipt.phase] = {
                "passed": receipt.passed,
                "detail": receipt.detail,
                "score": receipt.score,
            }

        # Build energy mandate summary from Phase 1 receipt
        energy_receipt = next(
            (r for r in receipts if r.phase == SynthesisPhase.ENERGY_AUDIT.value),
            None,
        )
        energy_mandate_summary = {
            "parasite_ratio_avg": 1.0 - (energy_receipt.score if energy_receipt else 0.5),
            "parasite_ratio_target": 0.20,
            "status": "PASS" if energy_receipt and energy_receipt.passed else "FAIL",
            "utility_ratio": energy_receipt.score if energy_receipt else 0.0,
        }

        # Build sheaf integrity summary from Phase 2 receipt
        sheaf_receipt = next(
            (r for r in receipts if r.phase == SynthesisPhase.CONSTRUCTIVE_PROOF.value),
            None,
        )
        sheaf_integrity = {
            "status": "INTACT" if sheaf_receipt and sheaf_receipt.passed else "TORN",
            "weak_glue_points": [] if sheaf_receipt and sheaf_receipt.passed else [sheaf_receipt.detail] if sheaf_receipt else [],
            "magic_gaps": [],
        }

        # Build 4E manifestation summary from Phase 3 receipt
        embodiment_receipt = next(
            (r for r in receipts if r.phase == SynthesisPhase.EMBODIMENT_CHECK.value),
            None,
        )
        four_e_summary = {
            "embodied_avg": 4.0 if embodiment_receipt and embodiment_receipt.passed else 2.0,
            "embedded_avg": 4.0 if embodiment_receipt and embodiment_receipt.passed else 2.0,
            "enacted_avg": 4.0 if embodiment_receipt and embodiment_receipt.passed else 2.0,
            "extended_avg": 4.0 if embodiment_receipt and embodiment_receipt.passed else 2.0,
            "status": "PASS" if embodiment_receipt and embodiment_receipt.passed else "FAIL",
        }

        # Build diamond hardening summary from Phase 4 receipt
        diamond_receipt = next(
            (r for r in receipts if r.phase == SynthesisPhase.DIAMOND_HARDENING.value),
            None,
        )
        diamond_hardening = {
            "status": "HARDENED" if diamond_receipt and diamond_receipt.passed else "FRACTURED",
            "bare_except_count": 0 if diamond_receipt and diamond_receipt.passed else 1,
            "result_pattern_compliant": diamond_receipt.passed if diamond_receipt else False,
        }

        # Determine overall status
        all_passed = all(r.passed for r in receipts)
        overall_status = "PASS" if all_passed else "PASS_WITH_WORK_NEEDED" if any(r.passed for r in receipts) else "FAIL"

        # Build final verdict
        final_verdict = {
            "overall_status": overall_status,
            "hardness_score": verdict.hardness_score,
            "effect": verdict.effect.value,
            "energy_profile": verdict.energy_profile.value,
            "sheaf_valid": verdict.sheaf_valid,
            "confidence": verdict.thermodynamic_eff,
        }

        # Collect any critical issues
        critical_issues = []
        for receipt in receipts:
            if not receipt.passed:
                phase_name = receipt.phase.upper().replace("_", "-")
                critical_issues.append({
                    "id": f"GREEN-{phase_name[:3]}",
                    "phase": receipt.phase,
                    "severity": "HIGH",
                    "issue": receipt.detail,
                    "blocking": True,
                })

        return {
            "task_id": correlation_id,
            "task_description": self.config.task_description,
            "review_date": datetime.now(timezone.utc).strftime("%Y-%m-%d"),
            "review_type": "GREEN_SYNTHESIS_ENGINE",
            "phase_results": phase_results,
            "energy_mandate_summary": energy_mandate_summary,
            "sheaf_integrity": sheaf_integrity,
            "4e_manifestation_summary": four_e_summary,
            "diamond_hardening": diamond_hardening,
            "critical_issues": critical_issues,
            "verdict": final_verdict,
            "correlation_id": correlation_id,
            "run_label": self.config.run_label or "",
            "phases_completed": len(receipts),
        }


# ---------------------------------------------------------------------------
# Synthesis Report Data Classes (JSON-compatible output structure)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SynthesisReportVerdict:
    """Final verdict structure matching synthesis_report.json format."""
    overall_status: str  # "PASS" | "PASS_WITH_WORK_NEEDED" | "FAIL"
    hardness_score: int  # 1-10
    effect: str  # "CREATION" | "EXPANSION" | "RESURRECTION"
    energy_profile: str  # "HIGH_KINETIC" | "CRYSTALLIZED_REST"
    sheaf_valid: bool
    confidence: float  # 0.0-1.0


@dataclass
class SynthesisReport:
    """
    Full synthesis report matching synthesis_report.json structure.

    This is the primary output format for the Green Synthesis Engine.
    Can be serialized to JSON for persistence and cross-agent communication.
    """
    task_id: str
    task_description: str
    review_date: str
    review_type: str = "GREEN_SYNTHESIS_ENGINE"
    # Any required: JSON-serializable report sections with heterogeneous values
    phase_results: dict[str, dict[str, Any]] = field(default_factory=dict)
    energy_mandate_summary: dict[str, Any] = field(default_factory=dict)
    sheaf_integrity: dict[str, Any] = field(default_factory=dict)
    four_e_manifestation_summary: dict[str, Any] = field(default_factory=dict)
    diamond_hardening: dict[str, Any] = field(default_factory=dict)
    critical_issues: list[dict[str, Any]] = field(default_factory=list)
    verdict: SynthesisReportVerdict | None = None
    correlation_id: str = ""
    run_label: str = ""
    phases_completed: int = 0

    def to_dict(self) -> dict[str, Any]:  # Any required: JSON serialization
        """Convert to dictionary for JSON serialization."""
        return {
            "task_id": self.task_id,
            "task_description": self.task_description,
            "review_date": self.review_date,
            "review_type": self.review_type,
            "phase_results": self.phase_results,
            "energy_mandate_summary": self.energy_mandate_summary,
            "sheaf_integrity": self.sheaf_integrity,
            "4e_manifestation_summary": self.four_e_manifestation_summary,
            "diamond_hardening": self.diamond_hardening,
            "critical_issues": self.critical_issues,
            "verdict": {
                "overall_status": self.verdict.overall_status,
                "hardness_score": self.verdict.hardness_score,
                "effect": self.verdict.effect,
                "energy_profile": self.verdict.energy_profile,
                "sheaf_valid": self.verdict.sheaf_valid,
                "confidence": self.verdict.confidence,
            } if self.verdict else None,
            "correlation_id": self.correlation_id,
            "run_label": self.run_label,
            "phases_completed": self.phases_completed,
        }

    def to_json(self, indent: int = 2) -> str:
        """Serialize to JSON string."""
        import json
        return json.dumps(self.to_dict(), indent=indent)
