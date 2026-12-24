"""
--- yaml
title: scheme_detector
file_name: scheme_detector.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Prototype
invariance_level: Tier 3
logic_system: Recursion Schemes / Tropical Semiring / Heyting Algebra
substrate: Python
references:
  - Meijer, Fokkinga, Paterson, "Functional Programming with Bananas,
    Lenses, Envelopes and Barbed Wire" (1991)
  - Hinze, Wu, "Unifying Structured Recursions" (2013)
  - Bird, de Moor, "Algebra of Programming" (1997), Ch. 4
---

SCHEME DETECTOR ENGINE — THE COALGEBRA OF DETECTION
=====================================================

This engine is the dual of the existing fold infrastructure:

    What we have:   Categorical Structure -> Score   (cata via End/Latch)
    What this adds: Raw Code -> Categorical Structure (ana via AST)
    Together:       Raw Code -> Categorical Structure -> Score (hylo)

The detector classifies Python functions against the recursion scheme zoo:
catamorphism, anamorphism, hylomorphism, paramorphism, apomorphism,
histomorphism, natural transformation, profunctor/dimap, Kleisli composition.

CLASSIFICATION ALGEBRA
-----------------------

For each candidate scheme S, define two signal sets:

    required(S) = {signals that MUST be present}
    bonus(S)    = {signals that STRENGTHEN the match}
    forbidden(S)= {signals that KILL the match}

Scoring uses End and Coend from the tropical semiring:

    End_r score(r)   = min_{r in required} score(r)   [all must hold]
    Coend_b score(b) = max_{b in bonus} score(b)       [any strengthens]
    final = End & boost(Coend)

Then Omega.from_score_value maps [0, 1] -> {FALSE, UNKNOWN, INDETERMINATE, TRUE}.

AST-TO-SCHEME UNFOLD (THE ANAMORPHISM)
-----------------------------------------

The extraction is an anamorphism over the Python AST:

    extract_skeleton : ast.FunctionDef -> RecursionSkeleton

It unfolds each function into a structural description:
    - Self-call graph (count, tail position, depth-decreasing args)
    - Input decomposition pattern (subscript, attribute access)
    - Output construction pattern (list build, concatenation, yield)
    - Context access (original substructure, memoized history)
    - Higher-order signals (stdlib folds, monadic chains, adapters)

The skeleton is then folded (cata) by the classification algebra into
a SchemeMatch. The whole pipeline is a hylomorphism:

    detect = classify . extract = cata(algebra) . ana(coalgebra)
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import (
    Sequence,
)

from anomalon_kernel.domain.invariants.heyting import Omega
from anomalon_kernel.domain.invariants.latch import Latch, Score

# =============================================================================
# SCHEME TAXONOMY
# =============================================================================


class Scheme(str, Enum):
    """The zoo of recursion schemes.

    Each scheme corresponds to a universal construction in category theory:

        Catamorphism   : F-Algebra       F[A] -> A           (fold)
        Anamorphism    : F-Coalgebra     A -> F[A]           (unfold)
        Hylomorphism   : Ana ; Cata      A -> B via F        (refold)
        Paramorphism   : Para-algebra    F[A x Fix[F]] -> A  (fold + context)
        Histomorphism  : Histo-algebra   Cofree[F, A] -> A   (fold + history)
        Apomorphism    : Apo-coalgebra   A -> F[A + Fix[F]]  (unfold + shortcut)
        Nat. Transform : Natural         forall c. F(c)->G(c)
        Dimap          : Profunctor      P[A,B] -> P[C,D]
        Kleisli        : Kleisli arrow   A -> M[B] via >>=
    """

    CATAMORPHISM = "catamorphism"
    ANAMORPHISM = "anamorphism"
    HYLOMORPHISM = "hylomorphism"
    PARAMORPHISM = "paramorphism"
    HISTOMORPHISM = "histomorphism"
    APOMORPHISM = "apomorphism"
    NATURAL_TRANSFORMATION = "nat_trans"
    PROFUNCTOR_DIMAP = "dimap"
    KLEISLI_COMPOSITION = "kleisli"
    IMPLICIT_FOLD = "implicit_fold"
    IMPLICIT_UNFOLD = "implicit_unfold"
    IDENTITY = "identity"
    UNCLASSIFIED = "unclassified"


class SignalKind(str, Enum):
    """Evidence types for scheme detection.

    Each signal is a structural property extracted from the AST.
    Signals combine via the tropical semiring to score scheme matches.
    """

    # -- Recursion structure --
    HAS_SELF_CALL = "has_self_call"
    HAS_BASE_CASE = "has_base_case"
    SINGLE_RECURSIVE_BRANCH = "single_recursive_branch"
    MULTI_RECURSIVE_BRANCH = "multi_recursive_branch"
    TAIL_RECURSIVE = "tail_recursive"

    # -- Input/output shape --
    INPUT_DESTRUCTURE = "input_destructure"
    OUTPUT_CONSTRUCT = "output_construct"
    ACCUMULATOR_THREAD = "accumulator_thread"

    # -- Context access --
    CARRIES_ORIGINAL = "carries_original"
    CARRIES_HISTORY = "carries_history"
    SHORT_CIRCUIT_RETURN = "short_circuit_return"

    # -- Higher-order / implicit --
    STDLIB_FOLD = "stdlib_fold"
    STDLIB_UNFOLD = "stdlib_unfold"
    CONTAINER_TRANSFORM = "container_transform"
    INPUT_ADAPTER = "input_adapter"
    OUTPUT_ADAPTER = "output_adapter"
    MONADIC_CHAIN = "monadic_chain"


# =============================================================================
# SKELETON TYPES  (unfold product)
# =============================================================================


@dataclass(frozen=True, slots=True)
class Signal:
    """A single piece of evidence for/against a scheme."""

    kind: SignalKind
    line: int
    confidence: Score
    detail: str = ""


@dataclass(frozen=True, slots=True)
class RecursiveCallInfo:
    """One self-referential call within a function."""

    line: int
    args_from_input: frozenset[str]
    args_from_result: frozenset[str]
    args_from_original: frozenset[str]
    is_tail: bool
    depth_decreasing: bool


@dataclass(frozen=True, slots=True)
class RecursionSkeleton:
    """Structural essence of a function's recursion pattern.

    This is the product of the anamorphism: ast.FunctionDef -> Skeleton.
    """

    func_name: str
    file_path: str
    line_start: int
    line_end: int
    param_names: tuple[str, ...]
    self_calls: tuple[RecursiveCallInfo, ...]
    has_base_case: bool
    base_case_values: tuple[str, ...]
    uses_accumulator: bool
    uses_memoization: bool
    uses_yield: bool
    stdlib_folds: tuple[str, ...]
    stdlib_unfolds: tuple[str, ...]
    container_in: str | None
    container_out: str | None
    has_input_adapter: bool
    has_output_adapter: bool
    monadic_chains: int
    signals: tuple[Signal, ...]


@dataclass(frozen=True, slots=True)
class SchemeMatch:
    """A scored classification of a function against a scheme."""

    scheme: Scheme
    score: Score
    omega: Omega
    evidence: tuple[Signal, ...]
    lambda_tier: int | None = None
    lambda_id: str | None = None


@dataclass(frozen=True, slots=True)
class FunctionClassification:
    """Complete classification of one function."""

    skeleton: RecursionSkeleton
    matches: tuple[SchemeMatch, ...]
    primary: SchemeMatch
    metalambda_level: int


# =============================================================================
# CLASSIFICATION ALGEBRA
#
# For each scheme S we define a SchemeSignature with three signal sets:
#
#   required(S):  End  = min_{r} score(r)   — ALL must hold
#   bonus(S):     Coend = max_{b} score(b)  — ANY strengthens
#   forbidden(S): short-circuit to Score.zero if ANY present
#
# This is genuinely an End/Coend computation over the tropical semiring:
#
#   End   = integral_r P(r,r)  where P = "signal r is present with score"
#         = min (pessimistic AND / tropical multiplication)
#
#   Coend = integral^b P(b,b)  where P = "bonus b is present with score"
#         = max (optimistic OR / tropical addition)
#
# Final = clamp(End.v * (1 + 0.2 * Coend.v))
#
# The 0.2 boost factor is a design choice: bonus evidence can lift the
# score by up to 20%, but cannot rescue missing required signals.
# =============================================================================

_BOOST_FACTOR: float = 0.2


@dataclass(frozen=True, slots=True)
class SchemeSignature:
    """Template defining what signals identify a scheme.

    required:  ALL must fire (End = min)
    bonus:     ANY strengthens (Coend = max)
    forbidden: ANY present -> Score.zero
    """

    scheme: Scheme
    required: frozenset[SignalKind]
    bonus: frozenset[SignalKind]
    forbidden: frozenset[SignalKind]
    min_confidence: Score


SCHEME_SIGNATURES: tuple[SchemeSignature, ...] = (
    # -- Catamorphism: F[A] -> A  (fold) --
    # Consumes structure, produces value. No access to original subtree.
    SchemeSignature(
        scheme=Scheme.CATAMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.HAS_BASE_CASE,
            SignalKind.INPUT_DESTRUCTURE,
        }),
        bonus=frozenset({
            SignalKind.SINGLE_RECURSIVE_BRANCH,
            SignalKind.TAIL_RECURSIVE,
        }),
        forbidden=frozenset({
            SignalKind.CARRIES_ORIGINAL,
            SignalKind.CARRIES_HISTORY,
            SignalKind.OUTPUT_CONSTRUCT,
        }),
        min_confidence=Score(0.6),
    ),
    # -- Anamorphism: A -> F[A]  (unfold) --
    # Produces structure from a seed. No input destructuring.
    SchemeSignature(
        scheme=Scheme.ANAMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.OUTPUT_CONSTRUCT,
        }),
        bonus=frozenset({
            SignalKind.SHORT_CIRCUIT_RETURN,
            SignalKind.STDLIB_UNFOLD,
        }),
        forbidden=frozenset({
            SignalKind.INPUT_DESTRUCTURE,
        }),
        min_confidence=Score(0.6),
    ),
    # -- Hylomorphism: Ana ; Cata  (unfold then fold) --
    # Both consumes AND produces structure. Divide-and-conquer.
    SchemeSignature(
        scheme=Scheme.HYLOMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.INPUT_DESTRUCTURE,
            SignalKind.OUTPUT_CONSTRUCT,
        }),
        bonus=frozenset({
            SignalKind.MULTI_RECURSIVE_BRANCH,
        }),
        forbidden=frozenset(),
        min_confidence=Score(0.5),
    ),
    # -- Paramorphism: F[A x Fix[F]] -> A  (fold + context) --
    # Like cata but the combining function sees the original subtree too.
    SchemeSignature(
        scheme=Scheme.PARAMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.HAS_BASE_CASE,
            SignalKind.CARRIES_ORIGINAL,
        }),
        bonus=frozenset({
            SignalKind.INPUT_DESTRUCTURE,
        }),
        forbidden=frozenset(),
        min_confidence=Score(0.6),
    ),
    # -- Histomorphism: Cofree[F, A] -> A  (fold + history) --
    # Access to full history of previously computed results.
    SchemeSignature(
        scheme=Scheme.HISTOMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.CARRIES_HISTORY,
        }),
        bonus=frozenset({
            SignalKind.HAS_BASE_CASE,
        }),
        forbidden=frozenset(),
        min_confidence=Score(0.6),
    ),
    # -- Apomorphism: A -> F[A + Fix[F]]  (unfold + shortcut) --
    # Unfold that can inject a complete subtree (early termination).
    SchemeSignature(
        scheme=Scheme.APOMORPHISM,
        required=frozenset({
            SignalKind.HAS_SELF_CALL,
            SignalKind.OUTPUT_CONSTRUCT,
            SignalKind.SHORT_CIRCUIT_RETURN,
        }),
        bonus=frozenset(),
        forbidden=frozenset({
            SignalKind.INPUT_DESTRUCTURE,
        }),
        min_confidence=Score(0.6),
    ),
    # -- Natural Transformation: forall c. F(c) -> G(c) --
    # Container type conversion preserving element structure.
    SchemeSignature(
        scheme=Scheme.NATURAL_TRANSFORMATION,
        required=frozenset({
            SignalKind.CONTAINER_TRANSFORM,
        }),
        bonus=frozenset(),
        forbidden=frozenset({
            SignalKind.HAS_SELF_CALL,
        }),
        min_confidence=Score(0.7),
    ),
    # -- Profunctor dimap: (B->A) -> (C->D) -> P[A,C] -> P[B,D] --
    # Adapts both input and output of an inner computation.
    SchemeSignature(
        scheme=Scheme.PROFUNCTOR_DIMAP,
        required=frozenset({
            SignalKind.INPUT_ADAPTER,
            SignalKind.OUTPUT_ADAPTER,
        }),
        bonus=frozenset(),
        forbidden=frozenset({
            SignalKind.HAS_SELF_CALL,
        }),
        min_confidence=Score(0.7),
    ),
    # -- Kleisli composition: A -> M[B] via >>= --
    # Monadic chaining via bind/flat_map/and_then.
    SchemeSignature(
        scheme=Scheme.KLEISLI_COMPOSITION,
        required=frozenset({
            SignalKind.MONADIC_CHAIN,
        }),
        bonus=frozenset(),
        forbidden=frozenset(),
        min_confidence=Score(0.6),
    ),
    # -- Implicit fold: sum/reduce/all/any/join --
    # Stdlib catamorphism (the fold is hidden inside a built-in).
    SchemeSignature(
        scheme=Scheme.IMPLICIT_FOLD,
        required=frozenset({
            SignalKind.STDLIB_FOLD,
        }),
        bonus=frozenset(),
        forbidden=frozenset({
            SignalKind.HAS_SELF_CALL,
        }),
        min_confidence=Score(0.8),
    ),
    # -- Implicit unfold: range/count/yield --
    # Stdlib anamorphism (the unfold is hidden inside a generator/builtin).
    SchemeSignature(
        scheme=Scheme.IMPLICIT_UNFOLD,
        required=frozenset({
            SignalKind.STDLIB_UNFOLD,
        }),
        bonus=frozenset(),
        forbidden=frozenset({
            SignalKind.HAS_SELF_CALL,
        }),
        min_confidence=Score(0.8),
    ),
)


def score_scheme(
    sig: SchemeSignature,
    signals: Sequence[Signal],
) -> SchemeMatch:
    """Score a skeleton's signals against one scheme signature.

    Algorithm:
        1. If any forbidden signal is present -> Score.zero()
        2. End over required: min_{r in required} score(r)
        3. Coend over bonus: max_{b in bonus} score(b)
        4. final = clamp(End * (1 + BOOST * Coend))
        5. Map to Omega via threshold bands
    """
    signal_map: dict[SignalKind, Score] = {s.kind: s.confidence for s in signals}
    signal_kinds = frozenset(signal_map)
    evidence: list[Signal] = []

    # -- Forbidden check (short-circuit) --
    if sig.forbidden & signal_kinds:
        return SchemeMatch(
            scheme=sig.scheme,
            score=Score.zero(),
            omega=Omega.FALSE,
            evidence=(),
        )

    # -- End over required: integral_r score(r) = min_r score(r) --
    if not sig.required:
        end_score = Score.one()
    else:
        required_scores: list[Score] = []
        for req in sig.required:
            if req in signal_map:
                required_scores.append(signal_map[req])
                evidence.extend(s for s in signals if s.kind == req)
            else:
                required_scores.append(Score.zero())
        end_score = required_scores[0]
        for sc in required_scores[1:]:
            end_score = end_score & sc  # tropical min

    # -- Coend over bonus: integral^b score(b) = max_b score(b) --
    coend_score = Score.zero()
    for bon in sig.bonus:
        if bon in signal_map:
            coend_score = coend_score | signal_map[bon]  # tropical max
            evidence.extend(s for s in signals if s.kind == bon)

    # -- Combine: End boosted by Coend --
    # Boost capped at 20%: bonus evidence lifts but cannot rescue zeros.
    raw = end_score.v * (1.0 + _BOOST_FACTOR * coend_score.v)
    final = Score(min(raw, 1.0))

    # -- Heyting truth value --
    omega = Omega.from_score_value(final.v)

    return SchemeMatch(
        scheme=sig.scheme,
        score=final,
        omega=omega,
        evidence=tuple(evidence),
    )


def classify_skeleton(skeleton: RecursionSkeleton) -> FunctionClassification:
    """Classify a skeleton against all scheme signatures.

    This is the catamorphism: fold the signal set through each signature's
    algebra, then take the Coend (max) across all scheme matches to find
    the best fit.
    """
    matches: list[SchemeMatch] = []
    for sig in SCHEME_SIGNATURES:
        match = score_scheme(sig, skeleton.signals)
        if match.score.v > 0.0:
            matches.append(match)

    matches.sort(key=lambda m: m.score.v, reverse=True)

    if matches:
        primary = matches[0]
    else:
        primary = SchemeMatch(
            scheme=Scheme.UNCLASSIFIED,
            score=Score.zero(),
            omega=Omega.UNKNOWN,
            evidence=(),
        )

    # Metalambda level: how many layers of "function over functions"
    # Level 0 = operates on data.  Level 1 = takes/returns callables.
    # Detected from parameter annotations or Callable type hints.
    metalambda_level = _infer_metalambda_level(skeleton)

    return FunctionClassification(
        skeleton=skeleton,
        matches=tuple(matches),
        primary=primary,
        metalambda_level=metalambda_level,
    )


def _infer_metalambda_level(skeleton: RecursionSkeleton) -> int:
    """Infer how many abstraction layers deep a function operates.

    Level 0: Concrete (operates on data)
    Level 1: Takes or returns callables (operates on functions)
    Level 2: Takes callables that themselves take callables (meta)

    Heuristic: count Callable[] nesting in type annotations.
    Falls back to 0 if no annotations present.
    """
    # This is a heuristic — full inference would require type-level analysis.
    # For now, we detect "Callable" in parameter names as a proxy.
    callable_params = sum(
        1 for name in skeleton.param_names
        if name in ("f", "g", "func", "fn", "callback", "handler", "morphism",
                     "arrow", "measure", "contra", "co", "combine",
                     "pre", "post", "lmap", "rmap")
    )
    if callable_params >= 2:
        return 2
    if callable_params >= 1:
        return 1
    return 0


# =============================================================================
# AST -> SKELETON  (THE ANAMORPHISM)
#
# The extraction unfolds each function definition into a RecursionSkeleton.
# This is the coalgebra: we take raw code and produce categorical structure.
#
# The unfold proceeds in layers:
#   1. _RecursiveCallCollector  — locate self-calls and their arg structure
#   2. _SignalCollector         — detect higher-order signals (folds, monads)
#   3. _detect_base_case        — identify non-recursive return paths
#   4. _detect_carries_original — paramorphism: original subtree access
#   5. _detect_adapters         — profunctor: input/output wrapping
#   6. _detect_container_types  — natural transformation: F[A] -> G[A]
#   7. extract_skeleton         — compose all into RecursionSkeleton
# =============================================================================

_STDLIB_FOLDS: frozenset[str] = frozenset({
    "sum", "min", "max", "all", "any", "len", "sorted", "reversed",
})

_STDLIB_FOLD_METHODS: frozenset[str] = frozenset({
    "join", "reduce",
})

_STDLIB_UNFOLDS: frozenset[str] = frozenset({
    "range", "count", "repeat", "cycle", "iter", "enumerate",
})

_MEMOIZE_DECORATORS: frozenset[str] = frozenset({
    "cache", "lru_cache", "cached_property", "memoize",
})

_MONADIC_METHODS: frozenset[str] = frozenset({
    "bind", "flat_map", "flatmap", "and_then", "chain",
})


def _extract_names(node: ast.expr) -> set[str]:
    """Extract all Name references from an AST expression."""
    names: set[str] = set()
    for child in ast.walk(node):
        if isinstance(child, ast.Name):
            names.add(child.id)
    return names


class _RecursiveCallCollector(ast.NodeVisitor):
    """Collect self-referential calls and their argument structure."""

    def __init__(self, func_name: str, param_names: tuple[str, ...]) -> None:
        self.func_name = func_name
        self.param_names = param_names
        self.calls: list[RecursiveCallInfo] = []
        self._in_return = False

    def visit_Return(self, node: ast.Return) -> None:
        old = self._in_return
        self._in_return = True
        self.generic_visit(node)
        self._in_return = old

    def visit_Call(self, node: ast.Call) -> None:
        callee = node.func
        is_self_call = False
        if isinstance(callee, ast.Name) and callee.id == self.func_name:
            is_self_call = True
        elif (
            isinstance(callee, ast.Attribute)
            and callee.attr == self.func_name
            and isinstance(callee.value, ast.Name)
            and callee.value.id == "self"
        ):
            is_self_call = True

        if is_self_call:
            args_from_input: set[str] = set()
            depth_decreasing = False

            for arg in node.args:
                names = _extract_names(arg)
                param_overlap = names & set(self.param_names)
                if param_overlap:
                    args_from_input.update(param_overlap)
                # Depth-decreasing: xs[1:], n-1, node.children, etc.
                if isinstance(arg, ast.Subscript):
                    depth_decreasing = True
                elif isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Sub):
                    depth_decreasing = True
                elif isinstance(arg, ast.Attribute):
                    depth_decreasing = True

            self.calls.append(RecursiveCallInfo(
                line=node.lineno,
                args_from_input=frozenset(args_from_input),
                args_from_result=frozenset(),
                args_from_original=frozenset(),
                is_tail=self._in_return,
                depth_decreasing=depth_decreasing,
            ))

        self.generic_visit(node)


class _SignalCollector(ast.NodeVisitor):
    """Collect scheme signals from a function body."""

    def __init__(self, func_name: str, param_names: tuple[str, ...]) -> None:
        self.func_name = func_name
        self.param_names = param_names
        self.signals: list[Signal] = []
        self.has_yield = False
        self.stdlib_folds: list[str] = []
        self.stdlib_unfolds: list[str] = []
        self.monadic_chains: int = 0

    def _contains_self_call(self, node: ast.AST) -> bool:
        """Check if an AST subtree contains a call to self.func_name."""
        for child in ast.walk(node):
            if not isinstance(child, ast.Call):
                continue
            callee = child.func
            if isinstance(callee, ast.Name) and callee.id == self.func_name:
                return True
            if (
                isinstance(callee, ast.Attribute)
                and callee.attr == self.func_name
                and isinstance(callee.value, ast.Name)
                and callee.value.id == "self"
            ):
                return True
        return False

    def visit_Return(self, node: ast.Return) -> None:
        if node.value is None:
            self.generic_visit(node)
            return

        # Output construction: returns a new structure.
        # Key distinction: `[x] + f(xs)` where f is a self-call is a
        # *catamorphic combining step*, not an anamorphic output construction.
        # Only tag OUTPUT_CONSTRUCT when building structure WITHOUT recursion.
        if isinstance(node.value, (ast.List, ast.Tuple, ast.Dict, ast.Set)):
            if not self._contains_self_call(node.value):
                self.signals.append(Signal(
                    kind=SignalKind.OUTPUT_CONSTRUCT,
                    line=node.lineno,
                    confidence=Score(0.8),
                    detail=type(node.value).__name__,
                ))
            else:
                # Structure built around a recursive call = anamorphic output
                self.signals.append(Signal(
                    kind=SignalKind.OUTPUT_CONSTRUCT,
                    line=node.lineno,
                    confidence=Score(0.7),
                    detail="recursive_structure_build",
                ))
        elif isinstance(node.value, ast.BinOp) and isinstance(node.value.op, ast.Add):
            # x + f(xs) where f is self-call = catamorphic combine (e.g. sum)
            # [x] + f(xs) where f is self-call = anamorphic list build
            if self._contains_self_call(node.value):
                # Check if either operand is a list/tuple literal
                left_is_container = isinstance(
                    node.value.left, (ast.List, ast.Tuple),
                )
                right_is_container = isinstance(
                    node.value.right, (ast.List, ast.Tuple),
                )
                if left_is_container or right_is_container:
                    # [x] + f(xs) — building a list = output construction
                    self.signals.append(Signal(
                        kind=SignalKind.OUTPUT_CONSTRUCT,
                        line=node.lineno,
                        confidence=Score(0.7),
                        detail="list_concatenation",
                    ))
                # else: x + f(xs) — scalar combination, NOT output construction
            else:
                # No self-call: standalone concatenation
                self.signals.append(Signal(
                    kind=SignalKind.OUTPUT_CONSTRUCT,
                    line=node.lineno,
                    confidence=Score(0.6),
                    detail="concatenation",
                ))
        self.generic_visit(node)

    def visit_Yield(self, node: ast.Yield) -> None:
        self.has_yield = True
        self.signals.append(Signal(
            kind=SignalKind.STDLIB_UNFOLD,
            line=node.lineno,
            confidence=Score(0.9),
            detail="yield",
        ))
        self.generic_visit(node)

    def visit_YieldFrom(self, node: ast.YieldFrom) -> None:
        self.has_yield = True
        self.signals.append(Signal(
            kind=SignalKind.STDLIB_UNFOLD,
            line=node.lineno,
            confidence=Score(0.9),
            detail="yield from",
        ))
        self.generic_visit(node)

    def visit_Subscript(self, node: ast.Subscript) -> None:
        if isinstance(node.value, ast.Name) and node.value.id in self.param_names:
            self.signals.append(Signal(
                kind=SignalKind.INPUT_DESTRUCTURE,
                line=node.lineno,
                confidence=Score(0.8),
                detail=f"{node.value.id}[...]",
            ))
        self.generic_visit(node)

    def visit_Attribute(self, node: ast.Attribute) -> None:
        if isinstance(node.value, ast.Name) and node.value.id in self.param_names:
            # Skip common non-destructuring attributes
            if node.attr not in _MONADIC_METHODS:
                self.signals.append(Signal(
                    kind=SignalKind.INPUT_DESTRUCTURE,
                    line=node.lineno,
                    confidence=Score(0.6),
                    detail=f"{node.value.id}.{node.attr}",
                ))
        # Monadic chain detection: .bind(), .flat_map(), .and_then(), etc.
        # Fire regardless of what the receiver is — chained calls like
        # validate(x).bind(parse).bind(transform) should all count.
        if node.attr in _MONADIC_METHODS:
            self.monadic_chains += 1
            self.signals.append(Signal(
                kind=SignalKind.MONADIC_CHAIN,
                line=node.lineno,
                confidence=Score(0.9),
                detail=f".{node.attr}()",
            ))
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        callee = node.func
        # Stdlib folds
        if isinstance(callee, ast.Name) and callee.id in _STDLIB_FOLDS:
            self.stdlib_folds.append(callee.id)
            self.signals.append(Signal(
                kind=SignalKind.STDLIB_FOLD,
                line=node.lineno,
                confidence=Score(0.9),
                detail=callee.id,
            ))
        elif isinstance(callee, ast.Attribute) and callee.attr in _STDLIB_FOLD_METHODS:
            self.stdlib_folds.append(callee.attr)
            self.signals.append(Signal(
                kind=SignalKind.STDLIB_FOLD,
                line=node.lineno,
                confidence=Score(0.8),
                detail=f".{callee.attr}()",
            ))
        # Stdlib unfolds
        if isinstance(callee, ast.Name) and callee.id in _STDLIB_UNFOLDS:
            self.stdlib_unfolds.append(callee.id)
            self.signals.append(Signal(
                kind=SignalKind.STDLIB_UNFOLD,
                line=node.lineno,
                confidence=Score(0.9),
                detail=callee.id,
            ))
        self.generic_visit(node)

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        # Check for memoization decorators (histomorphism signal)
        for dec in node.decorator_list:
            dec_name = _decorator_name(dec)
            if dec_name and dec_name in _MEMOIZE_DECORATORS:
                self.signals.append(Signal(
                    kind=SignalKind.CARRIES_HISTORY,
                    line=node.lineno,
                    confidence=Score(0.9),
                    detail=f"@{dec_name}",
                ))
        # Recurse into THIS function's body but NOT nested function defs.
        # When called via visit(outer_func_node), this fires for the outer
        # function — we must recurse or inner visit_Call etc. never fire.
        if node.name == self.func_name:
            self.generic_visit(node)
        # else: nested def — do NOT recurse (it's a separate function)

    visit_AsyncFunctionDef = visit_FunctionDef


def _decorator_name(dec: ast.expr) -> str | None:
    """Extract the name from a decorator node."""
    if isinstance(dec, ast.Name):
        return dec.id
    if isinstance(dec, ast.Attribute):
        return dec.attr
    if isinstance(dec, ast.Call):
        return _decorator_name(dec.func)
    return None


def _detect_base_case(
    func_node: ast.FunctionDef,
    func_name: str,
) -> tuple[bool, tuple[str, ...]]:
    """Detect non-recursive return paths (base cases)."""
    base_values: list[str] = []

    for node in ast.walk(func_node):
        if not isinstance(node, ast.Return):
            continue
        if node.value is None:
            base_values.append("None")
            continue

        has_self_call = False
        for child in ast.walk(node.value):
            if not isinstance(child, ast.Call):
                continue
            callee = child.func
            if isinstance(callee, ast.Name) and callee.id == func_name:
                has_self_call = True
                break
            if (
                isinstance(callee, ast.Attribute)
                and callee.attr == func_name
                and isinstance(callee.value, ast.Name)
                and callee.value.id == "self"
            ):
                has_self_call = True
                break

        if not has_self_call:
            base_values.append(ast.dump(node.value))

    return bool(base_values), tuple(base_values)


def _detect_carries_original(
    func_node: ast.FunctionDef,
    func_name: str,
    param_names: tuple[str, ...],
) -> bool:
    """Detect paramorphism: recursive result used alongside original input.

    The signature shape: in a return statement, both f(smaller_input) AND
    the original parameter appear, with the parameter used OUTSIDE the
    recursive call's arguments.
    """
    for node in ast.walk(func_node):
        if not isinstance(node, ast.Return) or node.value is None:
            continue

        self_calls_in_return: list[ast.Call] = []
        for child in ast.walk(node.value):
            if not isinstance(child, ast.Call):
                continue
            callee = child.func
            if isinstance(callee, ast.Name) and callee.id == func_name:
                self_calls_in_return.append(child)

        if not self_calls_in_return:
            continue

        all_names = _extract_names(node.value)
        call_arg_names: set[str] = set()
        for call in self_calls_in_return:
            for arg in call.args:
                call_arg_names.update(_extract_names(arg))

        param_set = set(param_names)
        params_outside_call = (all_names & param_set) - call_arg_names
        if params_outside_call:
            return True

    return False


def _detect_adapters(
    func_node: ast.FunctionDef,
    param_names: tuple[str, ...],
) -> tuple[bool, bool]:
    """Detect profunctor/dimap: input preprocessing + output postprocessing."""
    body = func_node.body
    if len(body) < 2:
        return False, False

    has_input_adapter = False
    has_output_adapter = False

    # Input adapter: first statement transforms a parameter
    first = body[0]
    if isinstance(first, ast.Assign):
        for target in first.targets:
            if isinstance(target, ast.Name):
                rhs_names = _extract_names(first.value)
                if rhs_names & set(param_names):
                    has_input_adapter = True

    # Output adapter: last statement returns a call wrapping a result
    last = body[-1]
    if isinstance(last, ast.Return) and last.value is not None:
        if isinstance(last.value, ast.Call):
            has_output_adapter = True

    return has_input_adapter, has_output_adapter


def _detect_container_types(
    func_node: ast.FunctionDef,
) -> tuple[str | None, str | None]:
    """Detect natural transformation via type annotations: F[A] -> G[A]."""
    container_in = None
    container_out = None

    # Return annotation
    if func_node.returns:
        ret = func_node.returns
        if isinstance(ret, ast.Subscript) and isinstance(ret.value, ast.Name):
            container_out = ret.value.id
        elif isinstance(ret, ast.Name):
            container_out = ret.id

    # First non-self parameter annotation
    args = func_node.args
    for arg in args.args:
        if arg.arg == "self":
            continue
        if arg.annotation:
            ann = arg.annotation
            if isinstance(ann, ast.Subscript) and isinstance(ann.value, ast.Name):
                container_in = ann.value.id
            elif isinstance(ann, ast.Name):
                container_in = ann.id
        break

    return container_in, container_out


def _detect_short_circuit(
    func_node: ast.FunctionDef,
    has_self_call: bool,
) -> list[Signal]:
    """Detect apomorphism: early returns of complete structures."""
    signals: list[Signal] = []
    if not has_self_call:
        return signals

    for node in ast.walk(func_node):
        if not isinstance(node, ast.Return) or node.value is None:
            continue
        if not isinstance(node.value, (ast.List, ast.Tuple, ast.Dict)):
            continue
        # Check that this return does NOT contain a self-call
        has_call = any(
            isinstance(c, ast.Call) for c in ast.walk(node.value)
        )
        if not has_call:
            signals.append(Signal(
                kind=SignalKind.SHORT_CIRCUIT_RETURN,
                line=node.lineno,
                confidence=Score(0.7),
                detail="early complete return",
            ))

    return signals


def extract_skeleton(
    func_node: ast.FunctionDef,
    file_path: str,
) -> RecursionSkeleton:
    """The anamorphism: unfold a function AST into its RecursionSkeleton.

    Coalgebra:  ast.FunctionDef -> RecursionSkeleton

    This is the core unfold of the detection engine.  It decomposes a
    function into its structural essence: recursion shape, input/output
    patterns, context access, and higher-order signals.
    """
    func_name = func_node.name
    param_names = tuple(
        arg.arg for arg in func_node.args.args
        if arg.arg != "self"
    )

    # -- Layer 1: Recursive call structure --
    call_collector = _RecursiveCallCollector(func_name, param_names)
    call_collector.visit(func_node)

    # -- Layer 2: Higher-order signals --
    signal_collector = _SignalCollector(func_name, param_names)
    signal_collector.visit(func_node)
    signals: list[Signal] = list(signal_collector.signals)

    # -- Layer 3: Base cases --
    has_base, base_values = _detect_base_case(func_node, func_name)

    # -- Layer 4: Paramorphism (original subtree access) --
    carries_original = _detect_carries_original(
        func_node, func_name, param_names,
    )

    # -- Layer 5: Profunctor/dimap (input/output adaptation) --
    has_input_adapter, has_output_adapter = _detect_adapters(
        func_node, param_names,
    )

    # -- Layer 6: Natural transformation (container conversion) --
    container_in, container_out = _detect_container_types(func_node)

    # -- Layer 7: Synthesize high-level signals --
    has_self_call = len(call_collector.calls) > 0

    if has_self_call:
        signals.append(Signal(
            kind=SignalKind.HAS_SELF_CALL,
            line=func_node.lineno,
            confidence=Score(1.0),
            detail=f"{len(call_collector.calls)} self-call(s)",
        ))

    if has_base:
        signals.append(Signal(
            kind=SignalKind.HAS_BASE_CASE,
            line=func_node.lineno,
            confidence=Score(0.9),
            detail=f"{len(base_values)} base case(s)",
        ))

    if len(call_collector.calls) == 1:
        signals.append(Signal(
            kind=SignalKind.SINGLE_RECURSIVE_BRANCH,
            line=func_node.lineno,
            confidence=Score(0.9),
        ))
    elif len(call_collector.calls) > 1:
        signals.append(Signal(
            kind=SignalKind.MULTI_RECURSIVE_BRANCH,
            line=func_node.lineno,
            confidence=Score(0.9),
            detail=f"{len(call_collector.calls)} branches",
        ))

    if any(c.is_tail for c in call_collector.calls):
        signals.append(Signal(
            kind=SignalKind.TAIL_RECURSIVE,
            line=func_node.lineno,
            confidence=Score(0.7),
        ))

    if carries_original:
        signals.append(Signal(
            kind=SignalKind.CARRIES_ORIGINAL,
            line=func_node.lineno,
            confidence=Score(0.8),
            detail="paramorphism pattern",
        ))

    if has_input_adapter:
        signals.append(Signal(
            kind=SignalKind.INPUT_ADAPTER,
            line=func_node.lineno,
            confidence=Score(0.6),
        ))

    if has_output_adapter:
        signals.append(Signal(
            kind=SignalKind.OUTPUT_ADAPTER,
            line=func_node.lineno,
            confidence=Score(0.6),
        ))

    if container_in and container_out and container_in != container_out:
        signals.append(Signal(
            kind=SignalKind.CONTAINER_TRANSFORM,
            line=func_node.lineno,
            confidence=Score(0.7),
            detail=f"{container_in} -> {container_out}",
        ))

    # Accumulator threading
    uses_accumulator = False
    for call in call_collector.calls:
        if call.args_from_input and not call.depth_decreasing:
            uses_accumulator = True
            signals.append(Signal(
                kind=SignalKind.ACCUMULATOR_THREAD,
                line=call.line,
                confidence=Score(0.7),
            ))
            break

    # Short-circuit returns (apomorphism)
    signals.extend(_detect_short_circuit(func_node, has_self_call))

    uses_memo = any(s.kind == SignalKind.CARRIES_HISTORY for s in signals)

    return RecursionSkeleton(
        func_name=func_name,
        file_path=file_path,
        line_start=func_node.lineno,
        line_end=func_node.end_lineno or func_node.lineno,
        param_names=param_names,
        self_calls=tuple(call_collector.calls),
        has_base_case=has_base,
        base_case_values=base_values,
        uses_accumulator=uses_accumulator,
        uses_memoization=uses_memo,
        uses_yield=signal_collector.has_yield,
        stdlib_folds=tuple(signal_collector.stdlib_folds),
        stdlib_unfolds=tuple(signal_collector.stdlib_unfolds),
        container_in=container_in,
        container_out=container_out,
        has_input_adapter=has_input_adapter,
        has_output_adapter=has_output_adapter,
        monadic_chains=signal_collector.monadic_chains,
        signals=tuple(signals),
    )


# =============================================================================
# TOP-LEVEL API
# =============================================================================


def detect_schemes_in_source(
    source: str,
    file_path: str = "<string>",
) -> list[FunctionClassification]:
    """Classify all functions in a Python source string.

    This is the complete hylomorphism:

        source -> [skeleton] -> [classification]
        (parse)   (ana/unfold)   (cata/fold via End/Coend)
    """
    tree = ast.parse(source)
    results: list[FunctionClassification] = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            skeleton = extract_skeleton(node, file_path)
            classification = classify_skeleton(skeleton)
            results.append(classification)

    return results


def detect_schemes_in_file(file_path: Path) -> list[FunctionClassification]:
    """Classify all functions in a Python file."""
    source = file_path.read_text(encoding="utf-8")
    return detect_schemes_in_source(source, str(file_path))


def detect_schemes_in_directory(
    root: Path,
    *,
    extensions: frozenset[str] = frozenset({".py"}),
) -> dict[str, list[FunctionClassification]]:
    """Classify all functions across a directory tree."""
    _SKIP = frozenset({
        "__pycache__", ".git", ".venv", "node_modules",
        ".mypy_cache", ".ruff_cache", ".pytest_cache",
    })

    results: dict[str, list[FunctionClassification]] = {}
    for py_file in root.rglob("*"):
        if py_file.suffix not in extensions:
            continue
        if any(skip in py_file.parts for skip in _SKIP):
            continue
        try:
            classifications = detect_schemes_in_file(py_file)
            if classifications:
                results[str(py_file)] = classifications
        except SyntaxError:
            continue

    return results


# =============================================================================
# LATCH INTEGRATION
#
# Wrap the detector as a Latch for composability with the existing
# invariant infrastructure.  This makes scheme detection usable in
# latch suites via dimap, then, and compose.
# =============================================================================


def scheme_latch(min_score: float = 0.5) -> Latch[str, Score]:
    """A Latch that scores Python source by structural decomposability.

    High score = most functions map cleanly to known recursion schemes.
    Low score  = many functions are UNCLASSIFIED (refactor candidates).
    """
    def _measure(source: str) -> Score:
        classifications = detect_schemes_in_source(source)
        if not classifications:
            return Score(1.0)  # vacuously structured
        classified = sum(
            1 for c in classifications
            if c.primary.scheme != Scheme.UNCLASSIFIED
            and c.primary.score.v >= min_score
        )
        ratio = classified / len(classifications)
        return Score(ratio)

    return Latch(_measure)


# =============================================================================
# PRETTY PRINTER
# =============================================================================


def format_classification(fc: FunctionClassification) -> str:
    """Human-readable report for a single function classification."""
    sk = fc.skeleton
    pr = fc.primary
    lines = [
        f"  {sk.func_name} ({sk.file_path}:{sk.line_start}-{sk.line_end})",
        f"    Scheme:  {pr.scheme.value}",
        f"    Score:   {pr.score.v:.2f}  (Omega = {pr.omega.name})",
        f"    Params:  ({', '.join(sk.param_names)})",
    ]
    if sk.self_calls:
        tail = any(c.is_tail for c in sk.self_calls)
        depth = any(c.depth_decreasing for c in sk.self_calls)
        lines.append(
            f"    Self-calls: {len(sk.self_calls)}"
            f"  tail={tail}  depth_dec={depth}"
        )
    if sk.stdlib_folds:
        lines.append(f"    Stdlib folds: {', '.join(sk.stdlib_folds)}")
    if sk.stdlib_unfolds:
        lines.append(f"    Stdlib unfolds: {', '.join(sk.stdlib_unfolds)}")
    if sk.monadic_chains:
        lines.append(f"    Monadic chains: {sk.monadic_chains}")
    if fc.metalambda_level > 0:
        lines.append(f"    Metalambda level: {fc.metalambda_level}")
    if pr.evidence:
        lines.append("    Evidence:")
        for ev in pr.evidence:
            detail = f"  {ev.detail}" if ev.detail else ""
            lines.append(f"      {ev.kind.value}: {ev.confidence.v:.1f}{detail}")
    if len(fc.matches) > 1:
        lines.append("    Alternatives:")
        for alt in fc.matches[1:4]:
            lines.append(f"      {alt.scheme.value}: {alt.score.v:.2f}")

    return "\n".join(lines)


def format_report(
    classifications: dict[str, list[FunctionClassification]],
) -> str:
    """Full report across a directory scan."""
    total = 0
    by_scheme: dict[str, int] = {}
    file_parts: list[str] = []

    for file_path, funcs in sorted(classifications.items()):
        file_parts.append(f"\n{'=' * 60}")
        file_parts.append(f"  {file_path}")
        file_parts.append(f"{'=' * 60}")
        for fc in funcs:
            file_parts.append(format_classification(fc))
            total += 1
            scheme_name = fc.primary.scheme.value
            by_scheme[scheme_name] = by_scheme.get(scheme_name, 0) + 1

    # Header with distribution
    header = [f"Scheme Detection Report  ({total} functions classified)\n"]
    header.append("Distribution:")
    for scheme, count in sorted(by_scheme.items(), key=lambda x: -x[1]):
        pct = count / total * 100 if total else 0
        bar = "#" * int(pct / 2)
        header.append(f"  {scheme:30s} {count:4d}  ({pct:5.1f}%)  {bar}")

    return "\n".join(header + file_parts)


# =============================================================================
# EXPORTS
# =============================================================================

__all__ = [
    # -- Taxonomy --
    "Scheme",
    "SignalKind",
    # -- Skeleton types --
    "Signal",
    "RecursiveCallInfo",
    "RecursionSkeleton",
    "SchemeMatch",
    "FunctionClassification",
    # -- Algebra --
    "SchemeSignature",
    "SCHEME_SIGNATURES",
    "score_scheme",
    "classify_skeleton",
    # -- Unfold --
    "extract_skeleton",
    # -- API --
    "detect_schemes_in_source",
    "detect_schemes_in_file",
    "detect_schemes_in_directory",
    # -- Latch --
    "scheme_latch",
    # -- Display --
    "format_classification",
    "format_report",
]
