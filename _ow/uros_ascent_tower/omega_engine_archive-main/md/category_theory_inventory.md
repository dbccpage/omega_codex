--- yaml
title: category_theory_inventory
file_name: category_theory_inventory.md
file_location: ~/anomalon/anomalon_kernel/.codex/codex/category_theory_inventory.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Category Theory Inventory

This document tracks the categorical structures implemented within the Anomalon Kernel.

What Exists Today

  Recursion Schemes — the most mature realization of what you're describing:
  Library: recursion-schemes (Kmett)
  Language: Haskell
  What it gives you: Catamorphisms, anamorphisms, hylomorphisms, paramorphisms, histomorphisms, futumorphisms — the full zoo
  ────────────────────────────────────────
  Library: Matryoshka / Droste
  Language: Scala
  What it gives you: Same recursion scheme zoo, works with Cats/Scalaz
  ────────────────────────────────────────
  Library: fp-ts + hyper-ts
  Language: TypeScript
  What it gives you: Functors, monads, natural transformations — not full recursion schemes but the algebra
  ────────────────────────────────────────
  Library: categorial / category-theory
  Language: Python (experimental)
  What it gives you: Thin wrappers, not production-grade
  The Haskell recursion-schemes library is the gold standard. It factors every recursive function into a base functor + a scheme (cata, ana, hylo, etc.),
  which is exactly the decomposition you're after — bubble sort becomes a composition of an unfold (anamorphism) and a fold (catamorphism), i.e., a
  hylomorphism.

  The Pattern Detection Problem

  What you actually want — a tool that reads existing code and says "this is a catamorphism in disguise" — is mostly an open research problem. The closest
  things:

  1. HLint (Haskell) — detects when explicit recursion could be replaced with map, fold, unfold, etc. This is a shallow version of what you want.
  2. Program Calculation / Squiggol — the Bird-Meertens formalism gives you algebraic laws for transforming between schemes. E.g., the fusion law lets you
  collapse a cata-after-map into a single cata. This is pencil-and-paper, not automated tooling.
  3. Academic work on "scheme inference" — papers by Hinze, Wu, Gibbons on deriving recursion schemes from recursive definitions. Not productized.

  What a Pattern Detector Would Look Like

  If you're building one (which sounds like what you're after), the architecture would be:

  Source Code → AST
      → Identify recursive call structure
      → Match against scheme signatures:
          - Single recursive call consuming structure → catamorphism
          - Single recursive call producing structure → anamorphism
          - Consume then produce (or vice versa) → hylomorphism
          - Recursive call + access to original substructure → paramorphism
          - Recursive call + access to history of results → histomorphism
      → Suggest refactoring into scheme + algebra

  The key insight: every recursion scheme has a signature shape in how the recursive call relates to the input/output. A catamorphism peels one layer,
  processes children's results, and combines. An anamorphism checks a predicate, emits one layer, and recurses. You can detect these structurally from the
  AST.

 ## For Your Anomalon Kernel

  Given what you already have in anomalon_kernel/ — the lambda registry, the invariant system, the omega assignment engine — you're partway there. The
  lambda registry could be extended to tag each lambda with its scheme type and base functor, making the pattern detection a classification problem over
  your existing registry entries
 
 ---
 This is a remarkably well-structured codebase for exactly this purpose. You've already built most of the categorical infrastructure — what's missing is
  the detector/classifier layer that recognizes these patterns in arbitrary code. Here's what I see:

  ---
  What You Already Have (Category Theory Inventory)

  Your kernel already implements a genuine categorical stack, not just naming conventions:
  Pattern: Profunctor (dimap)
  Implementation: Latch.dimap, ProfunctorGate.dimap, IAnomalon compose
  File: invariant/latch.py, gates/profunctor_gate.py, domain/void.py
  ────────────────────────────────────────
  Pattern: Monad (bind/pure/fail)
  Implementation: Result[T,E] (Ok/Err), RouterMonad[T]
  File: domain/result.py, invariant/kleisli_router.py
  ────────────────────────────────────────
  Pattern: Kleisli arrows
  Implementation: Arrow = Callable[[Any], RouterMonad[Any]], fuel-bounded
  File: invariant/kleisli_router.py
  ────────────────────────────────────────
  Pattern: Ends (limits)
  Implementation: End.compute() = min_c P(c,c)
  File: invariant/coend_calculus.py
  ────────────────────────────────────────
  Pattern: Coends (colimits)
  Implementation: Coend.compute() = max_c P(c,c)
  File: invariant/coend_calculus.py
  ────────────────────────────────────────
  Pattern: Heyting algebra
  Implementation: 4-element lattice (FALSE < UNKNOWN < INDETERMINATE < TRUE) with intuitionistic implication
  File: invariant/heyting.py
  ────────────────────────────────────────
  Pattern: Tropical semiring
  Implementation: Score.__or__ = max, Score.__and__ = min
  File: invariant/latch.py
  ────────────────────────────────────────
  Pattern: Merkle DAG
  Implementation: Witness chain with write-ahead logging
  File: invariant/witness.py
  ────────────────────────────────────────
  Pattern: Morphism composition
  Implementation: compose(f, g) in void.py
  File: domain/void.py
  ────────────────────────────────────────
  Pattern: Sealed types
  Implementation: __init_subclass__ on Bedrock, RouterMonad
  File: invariant/bedrock.py
  The Gap: What a Pattern Detector Would Do

  Your .codex describes 420 lambdas, but lambda_registry.jsonl only has 6 operational entries — all tier-0 verification lambdas. The detector would bridge
  this gap by classifying code against the scheme zoo.

  Here's the taxonomy of recursion schemes your code already exhibits, mapped to their categorical names:

  Scheme              Signature Shape                  Where You Already Use It
  ─────────────────── ──────────────────────────────── ────────────────────────────────
  Catamorphism        F-Algebra:  F[A] → A             ast.NodeVisitor (fold over AST)
                                                       ArchitectureScanner, DiamondSweeper,
                                                       CohesionScanner, sovereign_code_auditor

  Anamorphism         F-Coalgebra: A → F[A]            Metabolism._tier_N_scan (unfolds
                                                       anomalies into escalation tiers)

  Hylomorphism        Ana then Cata                    EvolutionEngine.evolve_file
                      (unfold structure, fold result)   (sweep diamonds → construct prompt)

  Paramorphism        F[A × Fix[F]] → A                observer.py ChurnScanner
                      (fold with access to subtree)     (accesses both metric + original file)

  Apomorphism         A → F[A + Fix[F]]                Metabolism tier escalation
                      (unfold with early termination)   (tier can short-circuit to forge)

  Natural Transform   ∀c. F(c) → G(c)                 Omega.from_score_value / to_score_value
                                                       (Score ↔ Heyting, systematic bridge)

  Profunctor dimap    (B→A) → (C→D) → P[A,C] → P[B,D] Latch.dimap, ProfunctorGate.dimap

  Kleisli bind        A → M[B] composed via >>=        RouterMonad.bind, Result.bind

  End (Limit)         ∫_c P(c,c)                       End.compute() — already explicit

  Coend (Colimit)     ∫^c P(c,c)                       Coend.compute() — already explicit

  What the Detector Architecture Would Look Like

  Given your existing infrastructure, a pattern detector would sit as a new engine alongside architecture.py and sovereign_code_auditor.py. It would:

  1. AST → Recursion Graph — Using the same ast.NodeVisitor pattern you already use everywhere, extract a recursion skeleton from each function: which
  arguments flow to recursive calls, what's consumed, what's produced.

  2. Scheme Classification — Match the recursion skeleton against scheme templates:

  IF   single recursive call AND consumes one layer of input → CATAMORPHISM
  IF   single recursive call AND produces one layer of output → ANAMORPHISM
  IF   consumes then produces (or decomposes into two phases) → HYLOMORPHISM
  IF   recursive call carries both result AND original substructure → PARAMORPHISM
  IF   recursive call can short-circuit with a complete structure → APOMORPHISM
  IF   two recursive calls on left/right branches → TREE CATAMORPHISM
  IF   function transforms Container[A] → Container[B] uniformly → NATURAL TRANSFORMATION
  IF   function adapts both input and output of another function → PROFUNCTOR (dimap)
  IF   function chains A → M[B] → M[C] via bind → KLEISLI COMPOSITION

  3. Lambda Assignment — Once classified, tag with the appropriate lambda ID from your codex. The adjacency graph already defines tier clustering and
  stable-point attractors — a classified scheme would naturally fall into one of those tiers.

  4. Metalambda Detection — Functions between schemes (a function that takes a catamorphism and returns an anamorphism) are natural transformations at the
  scheme level. These are your metalambdas — they map to Tier 8+ in the codex hierarchy.

  The Key Insight from Your Codebase

  You've already built the algebra of results (Score semiring, Heyting lattice, End/Coend). What's missing is the coalgebra of detection — the unfold that
  takes raw code and produces the categorical structure. The detector is literally the dual of what you've built:

  What you have:   Categorical Structure → Score (fold/cata)
  What you need:   Raw Code → Categorical Structure (unfold/ana)
  Together:        Raw Code → Categorical Structure → Score (hylo)

  The pattern detector itself is a hylomorphism over your codebase.

---

---
## What You Now Have: anomalon_kernel/engines/scheme_detector.py

  262 files, 2488 functions scanned across your kernel. 49.4% immediately classifiable.

### The Three Layers

  1. The Classification Algebra (lines 327–537)

  The algebra is a tropical-semiring computation over scheme signatures:

  SchemeSignature defines:
      required(S) = {signals that MUST fire}    → End  = min  (tropical &)
      bonus(S)    = {signals that BOOST}        → Coend = max  (tropical |)
      forbidden(S)= {signals that KILL}         → short-circuit to 0

  final_score = clamp(End × (1 + 0.2 × Coend))
  omega       = Omega.from_score_value(final_score)

  This uses your existing Score semiring and Omega Heyting algebra directly — no new math primitives needed. The End/Coend here are the same universal
  constructions from your coend_calculus.py, just applied to the specific profunctor "signal S is present with confidence C".

  2. The AST-to-Scheme Anamorphism (lines 597–1125)

  Seven extraction layers unfold each function definition into a RecursionSkeleton:
  ┌──────────────────────────┬────────────────────────────────────────┬────────────────────────┐
  │          Layer           │                Detects                 │  Category-Theory Name  │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _RecursiveCallCollector  │ Self-calls, tail position, depth args  │ Fixed-point structure  │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _SignalCollector         │ Folds, unfolds, monadic chains, yields │ Higher-order patterns  │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _detect_base_case        │ Non-recursive return paths             │ F-algebra base         │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _detect_carries_original │ Param used outside recursive args      │ Para: F[A × Fix[F]]    │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _detect_adapters         │ Input transform + output transform     │ Profunctor dimap       │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _detect_container_types  │ Type annotation F[A] → G[A]            │ Natural transformation │
  ├──────────────────────────┼────────────────────────────────────────┼────────────────────────┤
  │ _detect_short_circuit    │ Early returns of complete structures   │ Apo: A → F[A + Fix[F]] │
  └──────────────────────────┴────────────────────────────────────────┴────────────────────────┘
  3. The Hylomorphism (the whole pipeline)

  detect = classify ∘ extract = cata(algebra) ∘ ana(coalgebra)
         = hylo(algebra, coalgebra)

  The detector itself is a hylomorphism over your codebase — which is exactly the duality described in the docstring.

  Integration Points

  - Latch: scheme_latch(min_score=0.5) returns a Latch[str, Score] composable with your existing latch suites via dimap, then, and compose.
  - Omega: Every classification maps to a Heyting truth value via Omega.from_score_value.
  - Lambda Codex: The SchemeMatch.lambda_tier and lambda_id fields are ready for codex integration — you can map each scheme type to the appropriate tier in
   your 420-lambda manifold.

  Distribution Across Your Kernel
  ┌─────────────────┬───────┬───────┬────────────────────────────────────────────────────────────────┐
  │     Scheme      │ Count │   %   │                         What It Means                          │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ unclassified    │ 1258  │ 50.6% │ Mostly __init__, simple getters, thin methods                  │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ nat_trans       │ 592   │ 23.8% │ Type-annotated functions converting A→B                        │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ implicit_fold   │ 476   │ 19.1% │ Uses sum, len, max, all, any, etc.                             │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ implicit_unfold │ 129   │ 5.2%  │ Generators, range(), enumerate()                               │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ kleisli         │ 28    │ 1.1%  │ .bind() chains (Result monad pipeline)                         │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ dimap           │ 4     │ 0.2%  │ Input/output adapters                                          │
  ├─────────────────┼───────┼───────┼────────────────────────────────────────────────────────────────┤
  │ catamorphism    │ 1     │ 0.0%  │ Explicit recursive folds (rare — most are implicit via stdlib) │
  └─────────────────┴───────┴───────┴────────────────────────────────────────────────────────────────┘
  The low catamorphism count is expected in Python — explicit recursion is rare because sum(), reduce(), max() etc. absorb most folds into implicit form.
  The detector catches both.
  
---

## 1. Core Framework: CatKit (`invariant/catkit`)

The `catkit` library provides a pragmatic, Pythonic implementation of core category theory concepts, working around language limitations (e.g., lack of higher-kinded types).

| Structure | Type | Implementation | Location | Description |
|---|---|---|---|---|
| **Monad** | Protocol | `Monad[A]` | `catkit/core.py` | Minimal Monad interface (`bind`, `pure`). |
| **ListM** | Monad Instance | `ListM[A]` | `catkit/core.py` | Concrete List Monad implementation; wrapper around tuple for immutability. |
| **Morphism** | Morphism | `Morphism[A, B]` | `catkit/core.py` | Callable with `compose` and `identity`; represents arrows in a category. |
| **Kleisli** | Morphism | `Kleisli[A, B]` | `catkit/core.py` | Kleisli arrow `A -> M[B]` with Kleisli composition (`>=>`). |
| **Functor** | Protocol | `Functor[A]` | `catkit/functor.py` | Protocol for covariant functors (`fmap`). |
| **NaturalTransformation** | Protocol | `NaturalTransformation` | `catkit/functor.py` | Marker protocol; implementations must transform `F[A] -> G[A]`. |

## 2. Auditor Implementation (`engines/auditor`)

The Sovereign Code Auditor is instantiated as a Kleisli category over the `ListM` monad (representing non-deterministic findings).

| Structure | Type | Implementation | Location | Description |
|---|---|---|---|---|
| **DetectionArrow** | Kleisli Arrow | `DetectionArrow` | `catkit/detection.py` | Generic Kleisli arrow `Node -> ListM[Finding]` with metadata (severity, tags). |
| **DetectionNat** | Natural Trans. | `DetectionNat` | `catkit/detection.py` | Endo-natural transformation `ListM[Finding] -> ListM[Finding]` (e.g., filters). |
| **DetectorFunctor** | Functor | `DetectorFunctor` | `catkit/dispatch.py` | Maps AST Types (Objects) to Sets of DetectionArrows (Morphisms). |
| **Finding** | Object | `Finding` | `auditor/core.py` | The base object in the Finding category. |
| **Ctx** | Sheaf/Topos | `Ctx` | `auditor/core.py` | Global section accumulator (sheaf gluing mechanism). |

## 3. Advanced Theory: Coend Calculus (`invariant/coend_calculus.py`)

Specialized implementation for **finite categories**, used for limits/colimits in process modeling.

| Structure | Type | Implementation | Location | Description |
|---|---|---|---|---|
| **FiniteCategory** | Category | `FiniteCategory[Ob]` | `invariant/coend_calculus.py` | Explicitly enumerable objects/morphisms. |
| **Morphism** | Morphism | `Morphism[Ob]` | `invariant/coend_calculus.py` | Concrete morphism data type (source, target, name). |
| **HomProfunctor** | Profunctor | `HomProfunctor` | `invariant/coend_calculus.py` | Canonical profunctor $C^{op} \times C \to Set$ (or Score). |
| **End** | Limit | `End[Ob, M]` | `invariant/coend_calculus.py` | Universal wedge ($\int_c P(c,c)$); computes natural transformations. |
| **Coend** | Colimit | `Coend[Ob, M]` | `invariant/coend_calculus.py` | Universal cowedge ($\int^c P(c,c)$); constructs state spaces. |

## 4. Other Monads (`invariant`)

| Structure | Monad Type | Implementation | Location | Description |
|---|---|---|---|---|
| **RouterMonad** | State + Error + Fuel | `RouterMonad[T]` | `invariant/kleisli_router.py` | Computations with immutable state, fuel constraints, and error handling. |
