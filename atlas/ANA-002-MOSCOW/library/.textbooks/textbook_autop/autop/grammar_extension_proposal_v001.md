# AutoP Grammar Extension Proposal v001

**Author:** ooutwire research
**Date:** 2026-03-14
**Status:** PROPOSAL — requires lexer.rs + parser.rs implementation
**Motivation:** Enable ATP specifications for L000-L420 lambda tower with Lean 4 verifiable proofs

---

## 0. Current State

### What the parser already supports (17 declaration types)

The EBNF document (`atp_grammar.ebnf`) lists 11 declaration types but is **out of date**.
The actual parser (`compiler/parser.rs`) supports 17:

| # | Declaration | Struct | Body Type | Covers |
|---|------------|--------|-----------|--------|
| 1 | `manifold` | ManifoldDecl | sections + proofs | Topological spaces with dim bound |
| 2 | `morphism` | MorphismDecl | equations + proofs | Arrows between objects |
| 3 | `sheaf` | SheafDecl | sections + proofs | Modules with gluing axiom |
| 4 | `adjunction` | AdjunctionDecl | left/right/unit/counit | Paired functors F ⊣ G |
| 5 | `tensor` | TensorDecl | disjoint + execute | Parallel composition |
| 6 | `orbit` | OrbitDecl | equations + proofs | Blessed cycles (event loops) |
| 7 | `functor` | FunctorDecl | object/morphism maps | Mappings between categories |
| 8 | `natural` | NaturalTransformationDecl | components | η: F ⟹ G |
| 9 | `category` | CategoryDecl | objects + morphisms + proofs | Named categories |
| 10 | `network` | NetworkDecl | nodes | Deployment topology |
| 11 | `deploy` | DeployDecl | morphism on node | Bind morphism to node |
| 12 | `operad` | OperadDecl | sections + proofs | Multi-category n-ary composition |
| 13 | `bundle` | BundleDecl | fiber → base + sections + proofs | Fiber bundles |
| 14 | `topos` | ToposDecl | objects + morphisms + proofs | Cartesian closed + Ω |
| 15 | `presheaf` | PresheafDecl | sections + proofs | Contravariant functor to Set |
| 16 | `cohomology` | CohomologyDecl | source → target + equations + proofs | Invariant boundaries |
| 17 | `operator` | OperatorDecl | source → target + equations + proofs | Transformations on spaces |

### Reserved keywords not yet used as declarations

| Keyword | Token | Current Use |
|---------|-------|-------------|
| `invariant` | Invariant | Reserved, not parsed |
| `detect` | Detect | Reserved, not parsed |

### What this covers

These 17 types can express specifications for lambdas in:
- **Series analysis** (L001-L007): manifold, morphism, proof
- **Series extensions** (L008-L010): manifold, morphism, adjunction
- **Calculus/PDE** (L011-L015): manifold, morphism, sheaf
- **Category theory** (L020, L060): category, functor, natural, adjunction
- **Topology** (L021-L024): manifold, sheaf, cohomology
- **Homological algebra** (L028): cohomology, morphism
- **Quantum mechanics** (L058): operator, bundle, tensor, adjunction
- **Topos theory** (L071): topos, presheaf, sheaf

**Approximate coverage: L000-L080 (the mathematical core) ≈ 70% expressible.**

---

## 1. Problem: What Cannot Be Expressed

### 1.1 Algebraic Structures (L041-L048)

L041 (Group Theory), L042 (Ring Theory), L043 (Module Theory), L045 (Lie Algebras),
L046 (Type Theory), L048 (Lambda Calculus) all define algebraic structures with
axioms (closure, associativity, identity, inverse, distributivity, etc.).

The current grammar has no way to declare an algebraic structure with its axiom set.
Using `category` as a workaround is semantically wrong — a group is not a category
(though it gives rise to one).

### 1.2 Proof Verification (ALL lambdas)

The `proof` block is currently:

```
proof name : <free-form token soup until stop token>
```

This is opaque to the ATP compiler. The design doc (autop_design_v002.md, line 46)
says "Lean 4 verifies externally." But there is no defined interface between ATP
proof statements and Lean 4 source. Every proof is a string that nobody checks.

For R/G/B teaming to work, the proof block needs a defined translation to Lean 4
that can be machine-verified.

### 1.3 Chain Complexes (L028, L060_1)

Homological algebra requires sequences of morphisms where ∂∘∂ = 0. The `cohomology`
declaration captures the output (H^n) but not the input structure (the chain complex
itself). Cannot express: "C₀ →∂₀ C₁ →∂₁ C₂ with ∂₁∘∂₀ = 0."

### 1.4 Quantitative Assertions

Many lambdas make quantitative claims: convergence rates (L001), error bounds (L004),
spectral gaps (L053), coupling constants (L058). The grammar has no numeric assertion
mechanism beyond equations. Cannot express: "‖δσ‖₁ ≤ ε" or "dim H¹(X) = 0."

### 1.5 Domain-Specific Lambdas (L085-L420)

The lambda tower from L085 onward includes compilers, runtime systems, Russian
linguistics, education pipelines, physics bounties, and meta-synthesis. Most of
these are engineering artifacts, not mathematical objects. ATP formalization for
these is neither possible nor useful. This proposal does NOT attempt to cover them.

---

## 2. Proposed Extensions

### Extension A: `algebra` Declaration (NEW)

**Purpose:** Declare algebraic structures (groups, rings, fields, modules, algebras)
with explicit axiom sets.

**Syntax:**

```
algebra Name : Carrier where
  operation op_name : Carrier * Carrier -> Carrier
  axiom axiom_name : <proof_statement>
  proof theorem_name : <proof_statement>
```

**Parser struct:**

```rust
pub struct AlgebraDecl {
    pub name: String,
    pub carrier: TypeExpr,
    pub operations: Vec<OperationDecl>,
    pub axioms: Vec<ProofDecl>,     // required structural properties
    pub proofs: Vec<ProofDecl>,     // derived theorems
    pub span: Span,
}

pub struct OperationDecl {
    pub name: String,
    pub signature: TypeExpr,        // e.g., G * G -> G
    pub span: Span,
}
```

**New keywords:** `algebra`, `operation`, `axiom`

**Example (L041 Group Theory):**

```atp
algebra SymmetricGroup : Permutation where
  operation compose : Permutation * Permutation -> Permutation
  operation inverse : Permutation -> Permutation
  operation identity : Permutation
  axiom closure : forall a b, compose(a, b) in Permutation
  axiom associativity : forall a b c, compose(compose(a, b), c) = compose(a, compose(b, c))
  axiom identity_law : forall a, compose(a, identity) = a
  axiom inverse_law : forall a, compose(a, inverse(a)) = identity
  proof lagrange : forall H subgroup, order(G) / order(H) = index(G, H)
```

**Lambdas unlocked:** L041 (Group), L042 (Ring), L043 (Module), L044 (Tensor as
bilinear structure), L045 (Lie Algebras with bracket operation), L029 (Commutative
Algebra), L030 (Non-Commutative Algebra), L036 (Lattice), L037 (Galois), L038 (Field),
L039 (Ring Theory).

**Approximate count: ~15 lambdas.**

---

### Extension B: `complex` Declaration (NEW)

**Purpose:** Declare chain/cochain complexes with boundary operators and the
∂∘∂ = 0 constraint built in.

**Syntax:**

```
complex Name where
  degree 0 : Type0
  degree 1 : Type1
  degree 2 : Type2
  boundary d0 : Type0 -> Type1
  boundary d1 : Type1 -> Type2
  proof exactness : d1 >>> d0 = 0
  proof betti : dim(ker(d1)) - dim(im(d0)) = B1
```

**Parser struct:**

```rust
pub struct ComplexDecl {
    pub name: String,
    pub degrees: Vec<(usize, TypeExpr)>,   // (degree, type)
    pub boundaries: Vec<BoundaryDecl>,      // boundary maps
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

pub struct BoundaryDecl {
    pub name: String,
    pub source: TypeExpr,
    pub target: TypeExpr,
    pub span: Span,
}
```

**New keywords:** `complex`, `degree`, `boundary`

**Example (L028 Homological Algebra):**

```atp
complex CoboundaryComplex where
  degree 0 : Sections
  degree 1 : Cochains
  degree 2 : TwoCochains
  boundary delta_0 : Sections -> Cochains
  boundary delta_1 : Cochains -> TwoCochains
  proof nilpotent : delta_1 >>> delta_0 = 0
  proof h1_computation : forall sigma, H1(sigma) = ker(delta_1) / im(delta_0)
  proof snake_lemma : forall ses, exists connecting, exact_at_H_n
```

**Lambdas unlocked:** L028 (Homological Algebra), L060_1 (Chain Maps), L023
(Algebraic Topology — simplicial/singular complexes), L056 (Characteristic Classes
via Chern-Weil), L057 (K-Theory — Grothendieck group from complex).

**Approximate count: ~8 lambdas.**

---

### Extension C: `proposition` Declaration (NEW)

**Purpose:** Declare logical propositions, sequent calculus judgments, and type
theory terms. Required for L033 (Logic), L046 (Type Theory), L048 (Lambda Calculus),
L063 (Proof Theory).

**Syntax:**

```
proposition Name where
  assume hyp_name : <type_expr>
  conclude goal_name : <type_expr>
  proof derivation_name : <proof_statement>
```

**Parser struct:**

```rust
pub struct PropositionDecl {
    pub name: String,
    pub assumptions: Vec<SectionDecl>,  // hypotheses
    pub conclusions: Vec<SectionDecl>,  // goals
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}
```

**New keywords:** `proposition`, `assume`, `conclude`

**Example (L046 Type Theory — Curry-Howard):**

```atp
proposition CurryHoward where
  assume f : A -> B
  assume g : B -> C
  conclude composition : A -> C
  proof modus_ponens : forall a, g(f(a)) : C
  proof curry_howard : (A => B) * (B => C) |- (A => C)
```

**Example (L063 Proof Theory — Cut Elimination):**

```atp
proposition Hauptsatz where
  assume derivation : Sequent
  assume has_cut : contains_cut(derivation)
  conclude cut_free : Sequent
  proof cut_elimination : forall D with_cut, exists D_prime cut_free, conclusion(D) = conclusion(D_prime)
  proof termination : forall D, cut_elimination(D) terminates
```

**Lambdas unlocked:** L033 (Logic), L046 (Type Theory), L047 (Dependent Types),
L048 (Lambda Calculus), L062 (Model Theory), L063 (Proof Theory).

**Approximate count: ~8 lambdas.**

---

### Extension D: `invariant` Declaration (PROMOTE from reserved)

**Purpose:** Declare quantitative invariants with numeric bounds. The keyword
already exists in the lexer but is not parsed. Promote it to a declaration type.

**Syntax:**

```
invariant Name : <type_expr> where
  detect condition : <proof_statement>
  bound bound_name : <expr> <= <expr>
  proof certificate : <proof_statement>
```

**Parser struct:**

```rust
pub struct InvariantDecl {
    pub name: String,
    pub type_sig: TypeExpr,
    pub detectors: Vec<ProofDecl>,    // `detect` conditions
    pub bounds: Vec<Equation>,         // numeric inequalities
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}
```

**New keywords:** none (`invariant` and `detect` already reserved). New body keyword: `bound`.

**Example (L028 — ℓ¹ Coboundary Norm):**

```atp
invariant CoboundaryNorm : Cochains -> Real where
  detect nonzero : exists e, delta(sigma)(e) != 0
  bound l1_bound : 0 <= norm_l1(delta(sigma))
  bound faithfulness : norm_l1(delta(sigma)) = 0 iff sigma is_global_section
  proof uniqueness : forall nu satisfying_axioms, nu = alpha * norm_l1
  proof initiality : norm_l1 is_initial in LocalDiag
```

**Example (L004 — Alternating Series Error Bound):**

```atp
invariant LeibnizErrorBound : PartialSum -> Real where
  detect alternating : forall n, sign(a(n)) != sign(a(n + 1))
  detect decreasing : forall n, abs(a(n + 1)) <= abs(a(n))
  bound error : abs(S - S_n) <= abs(a(n + 1))
  proof leibniz_theorem : forall alternating_decreasing_series, error_bound_holds
```

**Lambdas unlocked:** Any lambda with quantitative content — convergence tests (L001-L007),
spectral bounds (L053), error budgets (TQC compiler), norm computations (L003_1),
information-theoretic bounds (L050).

**Approximate count: ~20 lambdas gain meaningful specification power.**

---

### Extension E: Lean 4 Proof Interface (CRITICAL)

**Purpose:** Define the translation from ATP `proof` blocks to verifiable Lean 4 source.
Without this, R/G/B teaming is impossible.

**Current state:** Proof blocks are opaque strings:

```rust
pub struct ProofDecl {
    pub name: String,
    pub statement: String,  // <-- free-form token soup
    pub span: Span,
}
```

**Proposal:** Two-tier proof system.

#### Tier 1: Proof Obligations (current behavior, no change)

```
proof name : <free-form statement>
```

The parser continues to accept these. The ATP compiler emits a **proof obligation**
file (`.lean` stub) with `sorry`:

```lean
-- Auto-generated from l041_group_theory.atp
-- Proof obligation: lagrange
theorem lagrange (G : Type) [Group G] (H : Subgroup G) :
    G.order / H.order = G.index H := by
  sorry -- OBLIGATION: fill this proof
```

This is the minimum viable pipeline. Every ATP file generates Lean stubs.
R/G/B teams fill the `sorry` holes.

#### Tier 2: Inline Lean Blocks (NEW — optional, for hardened lambdas)

Add a `lean` block type that embeds raw Lean 4 source:

```
proof name : lean {
  theorem lagrange (G : Type) [Group G] (H : Subgroup G) :
      G.order / H.order = G.index H := by
    apply Subgroup.card_mul_index
}
```

**Parser change:** When the proof statement starts with `lean`, consume everything
between `{` and the matching `}` as a raw string. Store in a new field:

```rust
pub struct ProofDecl {
    pub name: String,
    pub statement: String,
    pub lean_source: Option<String>,  // NEW: raw Lean 4 source if provided
    pub span: Span,
}
```

**New keyword:** `lean` (add to lexer with priority 3).

**Pipeline:**

```
.atp file
  ↓ parser
TAST (with ProofDecl nodes)
  ↓ proof extractor
.lean file per .atp file
  ↓ lean4 compiler (lake build)
  ↓
PASS: all proofs verified
FAIL: sorry found / type error / timeout
  ↓
Red team report
```

#### Tier 2b: Proof Obligation Registry

Each ATP file generates a manifest:

```yaml
# l041_group_theory.obligations.yaml
lambda: 41
file: l041_group_theory.atp
obligations:
  - name: closure
    status: sorry    # RED: needs proof
    lean_file: l041_group_theory.lean
    lean_line: 12
  - name: lagrange
    status: verified # GREEN: proof checked
    lean_file: l041_group_theory.lean
    lean_line: 24
```

This gives the R/G/B team a scoreboard: how many proofs are verified vs sorry'd.

---

## 3. What Does NOT Need New Grammar

Some lambda domains can be expressed with existing declarations, just used
more creatively:

| Domain | Lambda | Use Existing |
|--------|--------|-------------|
| Stochastic processes | L018, L033 | `orbit` (Markov chain = blessed cycle) + `sheaf` (filtration) |
| Graph theory | L031 | `category` (vertices as objects, edges as morphisms) |
| Functional analysis | L031 | `manifold` (Banach space with Dim) + `operator` + `proof` |
| Quantum field theory | L059 | `operator` + `tensor` + `cohomology` (renormalization) |
| Spectral theory | L053 | `operator` + `manifold` + `proof` |
| Differential geometry | L022, L024 | `manifold` + `bundle` + `cohomology` |
| Convex analysis | L052 | `manifold` + `morphism` + `proof` |
| Information geometry | L050 | `manifold` + `morphism` + `proof` |

---

## 4. What Cannot Be Formalized (Don't Try)

| Lambda Range | Domain | Why Not |
|-------------|--------|---------|
| L085-L097 | Compiler/Runtime/SBE | Engineering, not math. The ATP for a compiler is its test suite. |
| L108-L142 | Russian/Education/Textbook | Pedagogical content. Formalization adds no value. |
| L161, L291, L296, L302 | Meta-synthesis/Philosophy | "Wittgenstein's Silence" is not a theorem. |
| L200-L420 | Domain applications | Most are wrappers, bridges, or data pipelines. Assess individually. |

**Realistic ATP scope: L000-L080 + selected physics bounties (L053_1, L055_1, L059_1).**
**Estimated: ~100 lambdas with meaningful mathematical content.**

---

## 5. Implementation Order

| Phase | What | Lexer Changes | Parser Changes | LOC Est. |
|-------|------|---------------|----------------|----------|
| 0 | Update EBNF to match actual parser (17 types) | None | None | ~100 (doc) |
| 1 | `invariant` + `detect` promotion | None (already keywords) | New `parse_invariant()` | ~80 |
| 2 | `algebra` + `operation` + `axiom` | 3 new tokens | New `parse_algebra()` | ~120 |
| 3 | `complex` + `degree` + `boundary` | 3 new tokens | New `parse_complex()` | ~100 |
| 4 | `proposition` + `assume` + `conclude` | 3 new tokens | New `parse_proposition()` | ~100 |
| 5 | `lean` proof blocks | 1 new token | Modify `parse_proof()` | ~60 |
| 6 | Proof obligation extractor | None | New pass over TAST | ~200 |
| 7 | Lean 4 stub generator | None | New codegen module | ~300 |

**Total: ~9 new keywords, 4 new declaration types, 1 promoted declaration type,
1 proof block extension, ~960 lines of Rust.**

---

## 6. After Implementation: Lambda Coverage

| Tier | Lambdas | Before | After | Gap |
|------|---------|--------|-------|-----|
| 0 (Categorical Ground) | L000 | ✓ | ✓ | — |
| 1 (Series / Sevenfold) | L001-L007 | ✓ | ✓ + invariant bounds | — |
| 2 (Series Extensions) | L008-L010 | ✓ | ✓ | — |
| 3 (Advanced Math) | L011-L040 | ~60% | ~90% | L034 (Set Theory — needs `axiom`) |
| 4 (Algebraic Foundations) | L041-L050 | ~20% | ~90% | — |
| 5 (Geometric Physics I) | L051-L060 | ~50% | ~85% | L057 (K-Theory edge cases) |
| 6 (Geometric Physics II) | L061-L070 | ~30% | ~70% | L064-L070 need assessment |
| 7 (Higher Structures) | L071-L080 | ~40% | ~80% | Dependent on topos/presheaf usage |
| 8+ (Physics Bounties) | Selected | ~10% | ~60% | Requires physics-specific patterns |

**Overall: from ~40% expressible to ~85% expressible for the mathematical core (L000-L080).**

---

## 7. The 15 Mismatched ATPs (Prerequisite Fix)

Before writing new ATPs, fix the existing mismatches:

| ATP File | Currently Says | Codex Says | Action |
|----------|---------------|------------|--------|
| `l036_combinatorics.atp` | Combinatorics | Lattice Theory | **Rewrite** |
| `l037_graph_theory.atp` | Graph Theory | Galois Theory | **Rewrite** |
| `l038_number_theory.atp` | Number Theory | Field Theory | **Rewrite** |
| `l039_representation_theory.atp` | Representation Theory | Ring Theory | **Rewrite** |
| `l040_homological_algebra.atp` | Homological Algebra | Module Theory | **Rewrite** |
| `l041_neural_networks.atp` | Neural Networks | Group Theory | **Rewrite** |
| `l042_attention_mechanisms.atp` | Attention Mechanisms | Ring Theory | **Rewrite** |
| `l043_ml_optimization.atp` | ML Optimization | Module Theory | **Rewrite** |
| `l044_reinforcement_learning.atp` | Reinforcement Learning | Tensor Products | **Rewrite** |
| `l045_bayesian_inference.atp` | Bayesian Inference | Lie Algebras | **Rewrite** |
| `l046_statistical_learning_theory.atp` | Statistical Learning | Type Theory | **Rewrite** |
| `l047_optimization_ml.atp` | Optimization ML | Dependent Types | **Rewrite** |
| `l048_neural_network_theory.atp` | Neural Network Theory | Lambda Calculus | **Rewrite** |
| `l049_dynamical_systems.atp` | Dynamical Systems | ODE Flow | **Rename only** |
| `l050_control_theory.atp` | Control Theory | Information Geometry | **Rewrite** |

The ML/AI ATPs (neural networks, attention, RL, etc.) were written from a
curriculum outline that doesn't match the actual lambda codex. They need full
replacement with math ATPs matching the Rust implementations.

---

## 8. Open Questions

1. **Should `algebra` subsume `category`?** A category is an algebra with partial
   composition. If `algebra` is general enough (operations of any arity), it could
   replace `category`. Counterargument: categories have distinct structure
   (objects + morphisms + composition law) that deserves dedicated syntax.
   **Recommendation:** Keep both. Categories are common enough to warrant first-class status.

2. **Should `complex` be a special case of `category`?** A chain complex is a
   category enriched over abelian groups with d∘d = 0. But expressing the nilpotency
   constraint as a category proof is awkward. **Recommendation:** Dedicated `complex`
   declaration with built-in ∂² = 0 checking.

3. **Lean 4 Mathlib dependency?** If proof stubs reference Mathlib
   (e.g., `Group`, `Subgroup`, `Finset`), the Lean project needs Mathlib as a
   dependency. This is a ~2GB download and slow to build.
   **Recommendation:** Yes, require Mathlib. The proofs we need ARE the Mathlib
   theorems. Avoiding Mathlib means re-proving everything from scratch.

4. **ATP-to-Lean naming convention?** Each `.atp` file generates one `.lean` file.
   Naming: `l041_group_theory.atp` → `L041GroupTheory.lean`.
   Namespace: `Anomalon.Lambda.L041`.

---

## Appendix: Full New EBNF (Additions Only)

```ebnf
(* A.1 New Keywords *)
keyword += "algebra" | "operation" | "axiom"
         | "complex" | "degree" | "boundary"
         | "proposition" | "assume" | "conclude"
         | "lean" | "bound" ;

(* A.2 Algebra Declaration *)
algebra_decl = "algebra" , ident , ":" , type_expr , "where" ,
               { operation_decl | axiom_decl | proof_decl } ;
operation_decl = "operation" , name , ":" , type_expr ;
axiom_decl = "axiom" , name , ":" , proof_statement ;

(* A.3 Complex Declaration *)
complex_decl = "complex" , ident , "where" ,
               { degree_decl | boundary_decl | proof_decl } ;
degree_decl = "degree" , int_lit , ":" , type_expr ;
boundary_decl = "boundary" , name , ":" , type_expr , "->" , type_expr ;

(* A.4 Proposition Declaration *)
proposition_decl = "proposition" , ident , "where" ,
                   { assume_decl | conclude_decl | proof_decl } ;
assume_decl = "assume" , name , ":" , type_expr ;
conclude_decl = "conclude" , name , ":" , type_expr ;

(* A.5 Invariant Declaration — promoted from reserved *)
invariant_decl = "invariant" , ident , ":" , type_expr , "where" ,
                 { detect_decl | bound_decl | proof_decl } ;
detect_decl = "detect" , name , ":" , proof_statement ;
bound_decl = "bound" , name , ":" , expr , ( "<=" | ">=" | "=" ) , expr ;

(* A.6 Lean Proof Block Extension *)
proof_decl = "proof" , name , ":" , proof_statement
           | "proof" , name , ":" , "lean" , "{" , lean_source , "}" ;
lean_source = { any_char - "}" } ;  (* raw pass-through to .lean file *)

(* A.7 Updated declaration production *)
declaration += algebra_decl | complex_decl | proposition_decl | invariant_decl ;
```
