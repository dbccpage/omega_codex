# AutoP Design Document v002

**Author:** ooutwire research
**Date:** 2026-03-14 (Grammar Extension Proposal) / 2026-04 (Design Consolidation)
**Status:** ACTIVE

---

# Part I — Grammar Extension Proposal v001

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

### Lambda tower coverage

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

### 1.2 Proof Verification (ALL lambdas)

The `proof` block is currently opaque free-form token soup. No defined interface
between ATP proof statements and Lean 4 source exists.

### 1.3 Chain Complexes (L028, L060_1)

Homological algebra requires sequences of morphisms where ∂∘∂ = 0. The `cohomology`
declaration captures the output (H^n) but not the input structure (the chain complex
itself).

### 1.4 Quantitative Assertions

Many lambdas make quantitative claims: convergence rates (L001), error bounds (L004),
spectral gaps (L053), coupling constants (L058). The grammar has no numeric assertion
mechanism beyond equations.

### 1.5 Domain-Specific Lambdas (L085-L420)

Engineering artifacts, not mathematical objects. This proposal does NOT attempt to
cover them.

---

## 2. Proposed Extensions

### Extension A: `algebra` Declaration (NEW)

**Purpose:** Declare algebraic structures (groups, rings, fields, modules, algebras)
with explicit axiom sets.

```
algebra Name : Carrier where
  operation op_name : Carrier * Carrier -> Carrier
  axiom axiom_name : <proof_statement>
  proof theorem_name : <proof_statement>
```

```rust
pub struct AlgebraDecl {
    pub name: String,
    pub carrier: TypeExpr,
    pub operations: Vec<OperationDecl>,
    pub axioms: Vec<ProofDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}

pub struct OperationDecl {
    pub name: String,
    pub signature: TypeExpr,
    pub span: Span,
}
```

**New keywords:** `algebra`, `operation`, `axiom`

**Lambdas unlocked:** L041 (Group), L042 (Ring), L043 (Module), L044 (Tensor),
L045 (Lie Algebras), L029 (Commutative Algebra), L030 (Non-Commutative Algebra),
L036 (Lattice), L037 (Galois), L038 (Field), L039 (Ring Theory).
**~15 lambdas.**

---

### Extension B: `complex` Declaration (NEW)

**Purpose:** Declare chain/cochain complexes with boundary operators and the
∂∘∂ = 0 constraint built in.

```
complex Name where
  degree 0 : Type0
  degree 1 : Type1
  boundary d0 : Type0 -> Type1
  proof exactness : d1 >>> d0 = 0
```

```rust
pub struct ComplexDecl {
    pub name: String,
    pub degrees: Vec<(usize, TypeExpr)>,
    pub boundaries: Vec<BoundaryDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}
```

**New keywords:** `complex`, `degree`, `boundary`

**Lambdas unlocked:** L028 (Homological Algebra), L060_1 (Chain Maps), L023
(Algebraic Topology), L056 (Characteristic Classes), L057 (K-Theory).
**~8 lambdas.**

---

### Extension C: `proposition` Declaration (NEW)

**Purpose:** Declare logical propositions, sequent calculus judgments, and type
theory terms.

```
proposition Name where
  assume hyp_name : <type_expr>
  conclude goal_name : <type_expr>
  proof derivation_name : <proof_statement>
```

```rust
pub struct PropositionDecl {
    pub name: String,
    pub assumptions: Vec<SectionDecl>,
    pub conclusions: Vec<SectionDecl>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}
```

**New keywords:** `proposition`, `assume`, `conclude`

**Lambdas unlocked:** L033 (Logic), L046 (Type Theory), L047 (Dependent Types),
L048 (Lambda Calculus), L062 (Model Theory), L063 (Proof Theory).
**~8 lambdas.**

---

### Extension D: `invariant` Declaration (PROMOTE from reserved)

**Purpose:** Declare quantitative invariants with numeric bounds.

```
invariant Name : <type_expr> where
  detect condition : <proof_statement>
  bound bound_name : <expr> <= <expr>
  proof certificate : <proof_statement>
```

```rust
pub struct InvariantDecl {
    pub name: String,
    pub type_sig: TypeExpr,
    pub detectors: Vec<ProofDecl>,
    pub bounds: Vec<Equation>,
    pub proofs: Vec<ProofDecl>,
    pub span: Span,
}
```

**No new keywords** (`invariant` and `detect` already reserved). New body keyword: `bound`.

**~20 lambdas gain meaningful specification power.**

---

### Extension E: Lean 4 Proof Interface (CRITICAL)

**Two-tier proof system:**

**Tier 1: Proof Obligations** (current behavior, no change) — parser accepts free-form
proof blocks and emits `.lean` stubs with `sorry`.

**Tier 2: Inline Lean Blocks** (NEW) — embeds raw Lean 4 source:

```
proof name : lean {
  theorem lagrange (G : Type) [Group G] (H : Subgroup G) :
      G.order / H.order = G.index H := by
    apply Subgroup.card_mul_index
}
```

**New keyword:** `lean`

**Pipeline:** `.atp` → parser → TAST → proof extractor → `.lean` → `lake build` → pass/fail → red team report.

**Proof Obligation Registry:** Each ATP file generates a YAML manifest tracking
`sorry` vs `verified` status per proof obligation.

---

## 3. What Does NOT Need New Grammar

| Domain | Lambda | Use Existing |
|--------|--------|-------------|
| Stochastic processes | L018, L033 | `orbit` + `sheaf` |
| Graph theory | L031 | `category` |
| Functional analysis | L031 | `manifold` + `operator` + `proof` |
| Quantum field theory | L059 | `operator` + `tensor` + `cohomology` |
| Spectral theory | L053 | `operator` + `manifold` + `proof` |
| Differential geometry | L022, L024 | `manifold` + `bundle` + `cohomology` |
| Convex analysis | L052 | `manifold` + `morphism` + `proof` |
| Information geometry | L050 | `manifold` + `morphism` + `proof` |

## 4. What Cannot Be Formalized

| Lambda Range | Domain | Why Not |
|-------------|--------|---------|
| L085-L097 | Compiler/Runtime/SBE | Engineering, not math |
| L108-L142 | Russian/Education/Textbook | Pedagogical content |
| L161, L291, L296, L302 | Meta-synthesis/Philosophy | Not a theorem |
| L200-L420 | Domain applications | Assess individually |

**Realistic ATP scope: L000-L080 + selected physics bounties.**
**Estimated: ~100 lambdas with meaningful mathematical content.**

---

## 5. Implementation Order

| Phase | What | Lexer Changes | Parser Changes | LOC Est. |
|-------|------|---------------|----------------|----------|
| 0 | Update EBNF to match actual parser (17 types) | None | None | ~100 (doc) |
| 1 | `invariant` + `detect` promotion | None | New `parse_invariant()` | ~80 |
| 2 | `algebra` + `operation` + `axiom` | 3 new tokens | New `parse_algebra()` | ~120 |
| 3 | `complex` + `degree` + `boundary` | 3 new tokens | New `parse_complex()` | ~100 |
| 4 | `proposition` + `assume` + `conclude` | 3 new tokens | New `parse_proposition()` | ~100 |
| 5 | `lean` proof blocks | 1 new token | Modify `parse_proof()` | ~60 |
| 6 | Proof obligation extractor | None | New pass over TAST | ~200 |
| 7 | Lean 4 stub generator | None | New codegen module | ~300 |

**Total: ~9 new keywords, 4 new declaration types, 1 promoted declaration type,
1 proof block extension, ~960 lines of Rust.**

## 6. After Implementation: Lambda Coverage

| Tier | Lambdas | Before | After | Gap |
|------|---------|--------|-------|-----|
| 0 (Categorical Ground) | L000 | ✓ | ✓ | — |
| 1 (Series / Sevenfold) | L001-L007 | ✓ | ✓ + invariant bounds | — |
| 2 (Series Extensions) | L008-L010 | ✓ | ✓ | — |
| 3 (Advanced Math) | L011-L040 | ~60% | ~90% | L034 (Set Theory) |
| 4 (Algebraic Foundations) | L041-L050 | ~20% | ~90% | — |
| 5 (Geometric Physics I) | L051-L060 | ~50% | ~85% | L057 (K-Theory) |
| 6 (Geometric Physics II) | L061-L070 | ~30% | ~70% | L064-L070 |
| 7 (Higher Structures) | L071-L080 | ~40% | ~80% | topos/presheaf |
| 8+ (Physics Bounties) | Selected | ~10% | ~60% | physics patterns |

**Overall: from ~40% expressible to ~85% expressible for L000-L080.**

## 7. The 15 Mismatched ATPs (Prerequisite Fix)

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

## 8. Open Questions

1. **Should `algebra` subsume `category`?** Recommendation: Keep both.
2. **Should `complex` be a special case of `category`?** Recommendation: Dedicated `complex` with built-in ∂² = 0 checking.
3. **Lean 4 Mathlib dependency?** Recommendation: Yes, require Mathlib.
4. **ATP-to-Lean naming convention?** `l041_group_theory.atp` → `L041GroupTheory.lean`, namespace `Anomalon.Lambda.L041`.

---

## Appendix A: New EBNF (Additions Only)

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
lean_source = { any_char - "}" } ;

(* A.7 Updated declaration production *)
declaration += algebra_decl | complex_decl | proposition_decl | invariant_decl ;
```

---

# Part II — AutoP Language Design

> [!CAUTION]
> **Core Boundary (v002.1)**
>
> AutoP is a structural specification and compilation language.
>
> Topology, cohomology, proofs, invariants, bounds, and lifetime analysis are
> **static diagnostics** unless explicitly lowered into the lawful evaluator.
>
> The lawful reasoning engine accepts steps only by:
>
> 1. **Φ₁ decreases**
> 2. **or Φ₁ unchanged and Ξ decreases**
>
> No OmegaVerdict, Betti number, proof status, topology check, bound, or
> runtime action may independently accept/reject a reasoning step.
>
> OmegaVerdict and PipelineAction exist as **legacy diagnostic classifications**.
> They describe structural observations. They do NOT decide descent.

AutoP compiles `.atp` source into a Topological AST (TAST) and runs static
analysis over the simplicial complex derived from it. The analysis produces
**diagnostic observations**: Betti numbers, obstruction kinds, proof obligation
status, scope dependency cycles, and dimensional consistency reports.

These diagnostics feed into the Φ₁/Ξ descent system as **observables**.
They do not independently accept or reject anything.

---

## 1. What Topology Observes

### Static diagnostics produced by the compiler

- **H¹ observations:** Cycle detection in the simplicial complex (unblessed vs orbit-covered)
- **H² observations:** Missing proof obligations on declarations
- **Adjunction consistency:** Whether roundtrip types match structurally
- **Tensor disjointness:** Whether parallel components share no vertices
- **Dimensional consistency:** Whether source dim matches target dim in morphisms
- **Scope dependency analysis:** Whether deallocation ordering is acyclic

All of these are **observations**, not acceptance gates. They produce structured
diagnostic reports that are consumed by the Φ₁/Ξ descent system.

### What topology does NOT observe

- Runtime failures (I/O, network, OOM, hardware)
- Logical correctness of proof statements (opaque; Lean 4 verifies externally)
- Performance characteristics
- Concurrency bugs in the host runtime (Rust's type system handles those)

The adjunction `F ⊣ G` observes that the plumbing is structurally present.
`Result<T, AdjunctionError>` handles the physical world at runtime.

---

## 2. The Compilation Pipeline

AutoP compiles in 4 phases. The internal representation is a **Topological AST
(TAST)** — a recursive tree that is subsequently mapped to a simplicial complex
for boundary checking.

```
.atp source text
    |
    v
Phase 1: Lexer (logos)
    |  Produces: Vec<SpannedToken>
    v
Phase 2: Parser (recursive descent)
    |  Produces: AtpModule (the TAST — a recursive tree)
    v
Phase 3: Boundary Checker (DIAGNOSTIC)
    |  Maps TAST nodes to simplicial complex
    |  Computes H^1 (betti_1), H^2 (missing proofs)
    |  Checks orbits, adjunctions, tensors, dimensions
    |  Produces: BoundaryCheckResult (obstruction report)
    v
Phase 4: Lifetime Analysis (DIAGNOSTIC)
    |  Per-scope contractibility, deallocation ordering
    |  Produces: LifetimeAnalysis (dependency cycle report)
    v
Diagnostic observations feed into Φ₁/Ξ descent as observables.
```

**The AST confession (v2):** `TypeExpr { base, params, dim }` IS a recursive
tree. We parse into a tree (Phase 2) BEFORE mapping to topology (Phase 3).

---

## 3. Core Syntax and Type System

### 3.1 Design Principles

- **Immutable geometry by default.** Functions are multi-dimensional simplices that undergo geometric contraction.
- **No `while` or `for` loops.** Repetition is handled through `filtration_depth` bounds or `orbit` declarations.
- **No variables.** Data structures are topological spaces. "Mutation" requires defining a `tensor_transition`.
- **No von Neumann memory model.** Memory is represented as the Lebesgue measure of the system.

### 3.2 Keywords

The language has 20 keywords and 8 operators:

**Declaration keywords (9):**
`manifold`, `morphism`, `functor`, `adjunction`, `sheaf`, `section`, `proof`,
`tensor`, `orbit`

**Quantifier and constraint keywords (11):**
`where`, `forall`, `exists`, `left`, `right`, `unit`, `counit`, `disjoint`,
`execute`, `intersect`, `empty`

**Operators (8):**
`->` (arrow), `*` (product), `||` (parallel), `:` (type annotation),
`=` (equation), `(`, `)`, `,`

### 3.3 TypeExpr (The Topological AST Node)

```rust
pub struct TypeExpr {
    pub base: String,           // "Natural", "Stack", "->", "*"
    pub params: Vec<TypeExpr>,  // type parameters (recursive children)
    pub dim: Option<usize>,     // dimensional bound (from Dim(N))
}
```

### 3.4 Data Types (Topological Interpretation)

| Primitive | Topological Role |
|-----------|-----------------|
| `0_simplex` | Boolean / point |
| `1_simplex` | Integer / linear scalar |
| `measure` | Float / fractional dimension |

| Composite | Topological Role |
|-----------|-----------------|
| `Manifold` | Object / struct |
| `Sheaf` | Array / vector space |
| `Tensor` | Complex types / parallel composition |

---

## 4. Declaration Types

| Declaration      | Topological Role                 | Struct           |
|------------------|----------------------------------|------------------|
| `manifold`       | 0-simplex with dimensional bound | `ManifoldDecl`   |
| `morphism`       | 1-simplex (arrow) between types  | `MorphismDecl`   |
| `sheaf`          | Module with gluing axiom         | `SheafDecl`      |
| `adjunction`     | Paired functors F ⊣ G           | `AdjunctionDecl` |
| `tensor`         | Parallel composition             | `TensorDecl`     |
| `orbit`          | Blessed cycle (operational loop) | `OrbitDecl`      |

### 4.1 The Orbit Declaration (v2)

An orbit is a morphism that explicitly closes a cycle. Without it, cycles
are **observed** as H^1 semantic tears by the boundary checker.

```atp
orbit event_loop : State -> State where
  step(s) = next(s)
  proof termination_or_liveness : bounded(step) or live(step)
```

**The observation rule:** Every cycle in the simplicial complex not covered by
an orbit declaration is reported as an `H1SemanticTear` obstruction. The
boundary checker reports this; the Φ₁/Ξ descent system decides what to do with it.

---

## 5. Phase 1: Lexer

Tokenizes raw `.atp` source into a vector of `SpannedToken` values.

```rust
pub fn tokenize(source: &str) -> Vec<SpannedToken>
```

- Built on the `logos` crate for zero-copy lexing
- Comments (`--`) and whitespace are discarded at lex time
- `DimBound(N)` extracts the integer from `Dim(N)` during lexing

---

## 6. Phase 2: Parser (Topological AST Construction)

Recursive descent parser producing the **Topological AST** (`AtpModule`).

```rust
pub fn parse(tokens: &[SpannedToken]) -> Result<AtpModule, ParseError>
```

---

## 7. Phase 3: Boundary Checker (DIAGNOSTIC)

The boundary checker is a **passive diagnostic**. It produces an obstruction
report. It does NOT accept or reject.

1. Build a simplicial 1-complex from TAST declarations
2. Compute betti_1 via `betti_1_from_graph()` — O(V+E) using GF(2) rank
3. **Partition detected cycles** (v2):
   - Covered by orbit → `OperationalOrbit` (informational)
   - NOT covered → `H1SemanticTear` (obstruction observation)
4. Report H^2 observations (missing proofs)
5. Report adjunction consistency observations
6. Report tensor validity observations
7. Report dimension consistency observations
8. Emit `BoundaryCheckResult` (obstruction list + Betti numbers)

### Obstruction Kinds

```rust
pub enum ObstructionKind {
    H1SemanticTear,
    H1TypeDimensionMismatch,
    H1AdjunctionFailure,
    H1ConcurrencyIntersect,
    H2MissingProof,
    H2CategoricalContradiction,
    OperationalOrbit,
}
```

---

## 8. OmegaVerdict and PipelineAction (LEGACY DIAGNOSTICS)

> [!WARNING]
> OmegaVerdict and PipelineAction are **legacy diagnostic classifications**.
> They summarize boundary checker output for human readability.
> They MUST NOT be used as acceptance gates, descent criteria, or
> evaluator inputs. Lawful reasoning uses ONLY Φ₁/Ξ.

### 8.1 OmegaVerdict (diagnostic classification)

6-valued Heyting lattice for classifying obstruction severity:

```rust
pub enum OmegaVerdict {
    Diamond,          // No obstructions observed.
    SovereignParadox, // Balanced non-abelian structure observed.
    SovereignMirror,  // Homological mirror symmetry observed.
    Goo,              // Incomplete structural information.
    Coal,             // Obstructions observed.
    Void,             // Presuppositions structurally absent.
}
```

**Lattice order:** Void <= Coal <= Goo <= SovereignParadox <= SovereignMirror <= Diamond

### 8.2 PipelineAction (diagnostic suggestion, NOT evaluator)

The mapping below is a **human-readable suggestion** for tooling. It does NOT
constitute acceptance or rejection by the reasoning engine.

| Verdict          | Suggestion | Meaning                                          |
|------------------|------------|--------------------------------------------------|
| Diamond          | Execute    | No obstructions. Codegen structurally feasible.   |
| SovereignMirror  | Execute    | Self-referential but closed. Advisory emitted.    |
| SovereignParadox | Degrade    | Paradox observed. Partial codegen with stubs.     |
| Goo              | Retry      | Incomplete. Additional specification needed.      |
| Coal             | Report     | Obstructions observed. Coordinates reported.      |
| Void             | Report     | No meaningful structure observed.                 |

---

## 9. I/O via Categorical Adjunctions

Side effects are bounded by categorical adjunctions: paired functors F ⊣ G.

```atp
adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h
```

**Compile-time:** Non-empty proofs, roundtrip type consistency, both arms required.
**Runtime:** `Result<T, AdjunctionError>` — the plumbing is correct, the physical
world may still fail.

---

## 10. FFI via Kan Extensions

Cross-language interop modeled as Kan extensions. Each programming language is a
category. FFI is a functor between categories. The codensity monad `Ran_K(K)`
generates transformation rules.

---

## 11. Topological Memory Management (DIAGNOSTIC)

The lifetime analyzer **observes** scope dependency structure. It reports:
- Whether a scope's simplicial complex is contractible (betti_1 == 0)
- Dependency cycles (Tarjan SCC analysis)
- Resource escapes (H^1 holes in the scope dependency graph)

These are **diagnostic observations**, not deallocation decisions.
Actual memory management is handled by the host runtime (Rust).

---

## 12. Geometric Concurrency

```atp
tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b
```

Concurrency is orthogonal dimensions in a Tensor Space (A ⊗ B).
Synchronization is the resolution of intersecting boundaries.

**Topological concurrency primitives:**

| Classical | Topological Analogue |
|-----------|---------------------|
| Lock / Mutex | Intersection Obstruction — localized Exclusion Zone |
| Semaphore | Betti Number (b_k) of a resource space |
| Latch | Filtration Boundary — K edges requiring contraction |
| Spinlock | Uncontractible Loop (S¹) glued to Exclusion Zone |

---

## 13. Paradigm Mappings

### OOP Topologies

| Classical | Topological |
|-----------|------------|
| Class / Type | Topological Manifold |
| Object / Instance | Point / Local Section |
| Interface | Boundary Condition (∂) |
| Meta-Class | Moduli Space |
| Void / Null | 0-Simplex / Null Cobordism |

**Access Modifiers:**

| Modifier | Topological Visibility |
|----------|----------------------|
| Public | Points on the Boundary (∂M) |
| Private | Interior (M°) |
| Sealed (Final) | Compact Space without Boundary (∂M = ∅) |

### Functional Programming

- **Pure Functions:** Fibrations / 1-Simplices connecting manifolds
- **Immutability:** Cobordism from State A to State B

### Domain-Driven Design

- **Bounded Context:** Cohomology Group with invariants
- **Anti-Corruption Layer:** Functor between bounded contexts

### Clean Architecture

- **Concentric Fibrations:** Inner core = Base Space, outer rings = Fiber Bundles
- **Dependency Rule:** Pushforward Functors f_* only (outward pullback rejected)

### Design Patterns

- **Singleton:** b_0 = 1
- **Factory:** Mapping Functor generating sub-manifolds

---

## 14. Example Programs

### 14.1 natural.atp (Full Showcase)

```atp
manifold Natural : Dim(1) where
  section zero : Natural
  section succ : Natural -> Natural
  proof bounded : forall n, dim(n) = 1

morphism add : Natural * Natural -> Natural where
  add(zero, n) = n
  add(succ(m), n) = succ(add(m, n))
  proof total : forall m n, exists k, add(m, n) = k

sheaf Stack(T) where
  section empty : Stack(T)
  section push  : T * Stack(T) -> Stack(T)
  section pop   : Stack(T) -> T * Stack(T)
  proof inverse : forall t s, pop(push(t, s)) = (t, s)

adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h

tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b

orbit event_loop : State -> State where
  step(s) = next(s)
  proof liveness : forall s, exists s2, step(s) = s2
```

**Diagnostic observation:** Diamond (no obstructions).

### 14.2 hello_world.atp (MVP)

```atp
manifold Point : Dim(0) where
  section origin : Point
  proof exists : forall p, dim(p) = 0

morphism identity : Point -> Point where
  identity(p) = p
  proof total : forall p, exists q, identity(p) = q
```

**Diagnostic observation:** Diamond (no obstructions).

---

## 15. Gap Analysis

### Not Built

| Gap                                  | Impact                                              |
|--------------------------------------|-----------------------------------------------------|
| No code generation backend           | Diamond = verified topology, NOT executable binary   |
| No Lean 4 compile-time integration   | Proof statements are opaque strings                  |
| No standard library / prelude        | No built-in types beyond what you declare            |
| No REPL                              | Batch compilation only                               |
| No error recovery                    | First parse error halts the pipeline                 |
| No LSP / language server             | No IDE integration beyond PyO3 bridge                |
| No incremental compilation           | Full reparse + recheck on every invocation           |
| Phase 4 not wired to Phase 3         | Lifetime check runs independently of boundary check  |
| No runtime code generation from TAST | Diagnostic "Execute" suggestion has no codegen target yet |

### What IS Built

- Complete lexer + parser + boundary checker + lifetime checker (~3,500 LOC Rust)
- Orbit keyword and OrbitDecl for blessed cycle declarations
- PipelineAction enum as diagnostic suggestion (NOT evaluator gate)
- OperationalOrbit obstruction kind for informational cycle reporting
- PyO3 bridge for Python-driven compilation
- 6-valued Heyting verdict logic with lattice operations
- GF(2) Betti number computation with orbit partitioning
- Lean 4 theorem definitions (universal properties)
