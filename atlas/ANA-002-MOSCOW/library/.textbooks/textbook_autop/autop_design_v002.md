--- yaml
title: autop_design_v002
file_name: autop_design_v002.md
file_location: ~/anomalon_kernel/docs/autop/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 4db404d70ee3b9490695469c04969dbbdc2f726259bb39cb1e1a884a1e9afdf5
version: 2
---

# AutoP: A Topological Programming Language

Programs are closed geometric surfaces. Compilation computes cohomology groups
over a simplicial complex constructed from source code. A program compiles when
its first Betti number is zero (modulo declared orbits) and every declaration
carries a proof.

**Critical distinction (v2):** Category theory, H^1 checking, and the RLP audit
loop are **strictly static analyzers**. Once the Rust binary is compiled, the
math's job is done. Runtime concerns (concurrency, I/O failure, network, OOM)
are handled by infrastructure. AutoP guarantees **no compile-time structural
ambiguity**, NOT "no runtime errors."

---

## 1. The Compile-Time / Runtime Boundary

This section did not exist in v001. Its absence was the root cause of all five
fatal flaws.

### What topology guarantees (compile-time)

- The simplicial complex constructed from declarations has no unblessed cycles
- Every declaration carries a proof obligation
- Adjunction roundtrip types match structurally
- Tensor components are disjoint
- Dimensional bounds are consistent across morphisms
- Scope dependency graphs are acyclic (safe deallocation ordering)

### What topology does NOT guarantee (runtime)

- File not found, network timeout, permission denied
- Out-of-memory, disk full, hardware failure
- Logical correctness of proof statements (opaque to the compiler; Lean 4 verifies)
- Performance characteristics (latency, throughput)
- Concurrency bugs in the host runtime (Rust's type system handles those)

The adjunction `F dashv G` guarantees the plumbing is structurally correct:
if you open a file, a close path exists. But `Result<T, AdjunctionError>` is
the natural runtime complement: the plumbing is correct, the physical world
may still fail. This is NOT a contradiction.

---

## 2. The Compilation Pipeline (Honest Account)

AutoP compiles in 4 phases. The internal representation is a **Topological AST
(TAST)** -- a recursive tree that is subsequently mapped to a simplicial complex
for boundary checking.

### The Pipeline, Honestly

```
.atp source text
    |
    v
Phase 1: Lexer (logos)
    |  Produces: Vec<SpannedToken>
    v
Phase 2: Parser (recursive descent)
    |  Produces: AtpModule (the TAST -- a recursive tree)
    v
Phase 3: Boundary Checker
    |  Maps TAST nodes to simplicial complex
    |  Computes H^1 (betti_1), H^2 (missing proofs)
    |  Checks orbits, adjunctions, tensors, dimensions
    |  Produces: BoundaryCheckResult + OmegaVerdict + PipelineAction
    v
Phase 4: Lifetime Checker
    |  Per-scope contractibility, deallocation ordering
    |  Produces: LifetimeCheckResult + DropDirectives
    v
OmegaVerdict -> PipelineAction (Execute / Degrade / Retry / Reject / Abort)
```

**The AST confession (v2):** `TypeExpr { base, params, dim }` IS a recursive
tree. We parse into a tree (Phase 2) BEFORE mapping to topology (Phase 3).
The internal representation is called the **Topological AST (TAST)** to
acknowledge that it IS a tree -- one whose nodes happen to correspond to
topological constructs. The TAST is not controversial. It is honest.

Source: `omega_core/src/compiler/parser.rs:130-135` (TypeExpr recursive structure)

---

## 3. Type System

Types in AutoP are topological manifolds with dimensional bounds, not memory
layouts. There are no `int`, `float`, or `char`. There are manifolds of
dimension N.

### 3.1 Keywords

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

Source: `omega_core/src/compiler/lexer.rs:32-97` -- Token enum, 20 keyword variants + 8 operator variants

### 3.2 TypeExpr (The Topological AST Node)

Types are recursive structures -- this is an AST node, acknowledged as such:

```rust
pub struct TypeExpr {
    pub base: String,           // "Natural", "Stack", "->", "*"
    pub params: Vec<TypeExpr>,  // type parameters (recursive children)
    pub dim: Option<usize>,     // dimensional bound (from Dim(N))
}
```

The base field is overloaded: leaf types use their name ("Natural"), while
composite types use the operator as base ("->" for function types, "*" for
products). This enables recursive type expressions like
`(A * B) -> C` where base="->" and params=[{base="*", params=[A,B]}, C].

Source: `omega_core/src/compiler/parser.rs:130-135`

---

## 4. Declaration Types

Six declaration types, each mapping to a topological construct:

| Declaration      | Topological Role                 | Struct           |
|------------------|----------------------------------|------------------|
| `manifold`       | 0-simplex with dimensional bound | `ManifoldDecl`   |
| `morphism`       | 1-simplex (arrow) between types  | `MorphismDecl`   |
| `sheaf`          | Module with gluing axiom         | `SheafDecl`      |
| `adjunction`     | Paired functors F dashv G        | `AdjunctionDecl` |
| `tensor`         | Parallel composition             | `TensorDecl`     |
| `orbit`          | Blessed cycle (operational loop) | `OrbitDecl`      |

Every TAST node carries a `Span` for source-location tracking.

### 4.1 The Orbit Declaration (v2 — NEW)

An orbit is a morphism that explicitly closes a cycle. Without it, all cycles
are rejected as H^1 semantic tears. This was the fatal flaw: the blanket
`if b1 > 0 { reject }` outlawed event loops, retry mechanisms, recursive
pipelines, and long-running daemons.

**Syntax:**

```atp
orbit event_loop : State -> State where
  step(s) = next(s)
  proof termination_or_liveness : bounded(step) or live(step)
```

**Semantics:** An orbit declaration tells the boundary checker that the cycle
formed by this arrow is intentional. The compiler:

1. Collects all orbit declarations as "blessed cycles"
2. Builds the simplicial complex from all declarations (manifolds, morphisms,
   sheaves, adjunctions, tensors, **and orbits**)
3. Computes betti_1 -- if > 0, cycles exist
4. For each detected cycle, checks if its edges are covered by orbit
   declarations
5. Blessed cycles (orbits): emit `OperationalOrbit` (informational, not a tear)
6. Unblessed cycles: `H1SemanticTear` as before

**The rule:** Every cycle in the simplicial complex must be explicitly blessed
by an orbit declaration, OR it is a semantic tear. There is no middle ground.

Source: `omega_core/src/compiler/lexer.rs` (Token::Orbit),
`omega_core/src/compiler/parser.rs` (OrbitDecl, Declaration::Orbit),
`omega_core/src/compiler/boundary_check.rs` (OperationalOrbit, orbit partitioning)

---

## 5. Phase 1: Lexer

Tokenizes raw `.atp` source into a vector of `SpannedToken` values. Each token
carries its byte-offset span so the boundary checker (Phase 3) can map tears
back to exact source positions.

- Built on the `logos` crate for zero-copy lexing
- Comments (`--`) and whitespace are discarded at lex time
- `DimBound(N)` extracts the integer from `Dim(N)` during lexing
- 20 keyword tokens + 8 operator tokens + `Ident(String)` + `IntLit(usize)`

```rust
pub fn tokenize(source: &str) -> Vec<SpannedToken>
```

Source: `omega_core/src/compiler/lexer.rs`

---

## 6. Phase 2: Parser (Topological AST Construction)

Recursive descent parser that produces the **Topological AST** (`AtpModule`).
Six declaration types, each mapping to a topological construct.

```rust
pub fn parse(tokens: &[SpannedToken]) -> Result<AtpModule, ParseError>
```

The parser constructs a tree. This tree is a tree. We call it the Topological
AST because its nodes correspond to topological constructs, but it is parsed
using standard recursive descent, not "Cech cohomology." The cohomology
happens in Phase 3, AFTER the tree is built.

Source: `omega_core/src/compiler/parser.rs`

---

## 7. Phase 3: Boundary Checker

The core of AutoP. Wires the Topological AST into the homological algebra
machinery to detect topological tears:

1. Build a simplicial 1-complex from the TAST declarations
   - Manifolds, sheaves -> 0-simplices (vertices)
   - Morphisms, adjunction arms, **orbits** -> 1-simplices (edges)
2. Compute betti_1 via `betti_1_from_graph()` -- O(V+E) using GF(2) rank
3. **Partition detected cycles** (v2):
   - Collect orbit declarations as blessed edges
   - For each cycle contributing to betti_1 > 0:
     - If covered by orbit declarations -> `OperationalOrbit` (informational)
     - If NOT covered -> `H1SemanticTear` (obstruction)
4. Check for H^2 tears (missing proofs on manifolds, morphisms, sheaves)
5. Check adjunction consistency (empty unit/counit, roundtrip type mismatches)
6. Check tensor validity (duplicate execute components, invalid references)
7. Check dimension consistency (source dim != target dim in morphisms)
8. Tally tears -> OmegaVerdict -> PipelineAction

### Obstruction Kinds

```rust
pub enum ObstructionKind {
    H1SemanticTear,            // Unblessed cycle in the simplicial complex
    H1TypeDimensionMismatch,   // dim(source) != dim(target) in a morphism
    H1AdjunctionFailure,       // Empty unit or counit proof
    H1ConcurrencyIntersect,    // Overlapping tensor components
    H2MissingProof,            // Declaration without proof
    H2CategoricalContradiction,// Inconsistent adjunction roundtrip types
    OperationalOrbit,          // Blessed cycle (informational, NOT a tear)
}
```

Source: `omega_core/src/compiler/boundary_check.rs`

---

## 8. OmegaVerdict and PipelineAction (v2 — OPERATIONALIZED)

### 8.1 OmegaVerdict

AutoP uses a 6-valued Heyting logic instead of boolean pass/fail:

```rust
pub enum OmegaVerdict {
    Diamond,          // Valid. Invariants hold. Can harden.
    SovereignParadox, // Balanced non-abelian paradox. Kinetic resource.
    SovereignMirror,  // Homological mirror symmetry resolved.
    Goo,              // Ambiguous. Needs more information.
    Coal,             // Invalid. Symmetry broken. Do not execute.
    Void,             // Presuppositions invalid. Reset required.
}
```

**Lattice order:** Void <= Coal <= Goo <= SovereignParadox <= SovereignMirror <= Diamond

### 8.2 PipelineAction (v2 — NEW)

In v001, OmegaVerdict was a dead-end classification. The pipeline had no
operational mapping from verdict to action. This is fixed:

```rust
pub enum PipelineAction {
    Execute,   // Manifold closed. Emit code. Proceed to compilation.
    Degrade,   // Paradox detected. Emit partial code with stubs.
    Retry,     // Unformed. Pass H^1 coordinates to the Sieve (LLM) for RLP.
    Reject,    // Torn manifold. Return obstruction coordinates.
    Abort,     // No meaningful structure. Halt pipeline.
}
```

**Verdict -> Action mapping:**

| Verdict          | Action   | Meaning                                              |
|------------------|----------|------------------------------------------------------|
| Diamond          | Execute  | Manifold closed. Emit code. Proceed.                 |
| SovereignMirror  | Execute  | Closed but self-referential. Proceed with advisory.  |
| SovereignParadox | Degrade  | Paradox detected. Emit partial code with stubs.      |
| Goo              | Retry    | Unformed. Pass to LLM Sieve for RLP iteration.       |
| Coal             | Reject   | Torn manifold. Return obstruction coordinates.       |
| Void             | Abort    | No meaningful structure. Halt pipeline.              |

```rust
impl OmegaVerdict {
    pub fn pipeline_action(&self) -> PipelineAction {
        match self {
            Self::Diamond => PipelineAction::Execute,
            Self::SovereignMirror => PipelineAction::Execute,
            Self::SovereignParadox => PipelineAction::Degrade,
            Self::Goo => PipelineAction::Retry,
            Self::Coal => PipelineAction::Reject,
            Self::Void => PipelineAction::Abort,
        }
    }
}
```

Source: `omega_core/src/catkit/anomalon.rs` (OmegaVerdict, PipelineAction)

---

## 9. I/O via Categorical Adjunctions (with Runtime Error Handling)

Side effects in AutoP are bounded by categorical adjunctions: paired functors
F dashv G where F opens a resource and G closes it.

```atp
adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h
```

### Compile-time guarantees (from the adjunction)

1. **Non-empty proofs:** Unit and counit proofs cannot be empty strings.
2. **Roundtrip type consistency:** left.target leaves == right.source leaves.
3. **Both arms required:** Parser structurally requires both left + right + unit + counit.

### Runtime reality (v2 — NEW)

The adjunction unit/counit proofs guarantee **structural correctness**: the
plumbing between open and close is well-typed and complete. But runtime
failures still happen:

- File not found → `Err(AdjunctionError::ResourceNotFound)`
- Permission denied → `Err(AdjunctionError::PermissionDenied)`
- Network timeout → `Err(AdjunctionError::Timeout)`

The adjunction runtime wrapper returns `Result<T, AdjunctionError>`. This is
NOT a contradiction of the compile-time guarantee. The topology guarantees the
plumbing is correct. The `Result` handles physical world failures that no type
system can prevent.

**The principle:** Compile-time adjunction proof = "the pipe exists and connects
correctly." Runtime Result = "the water may not flow due to physical reality."

Source: `omega_core/src/compiler/parser.rs` (AdjunctionDecl),
`omega_core/src/compiler/boundary_check.rs` (check_adjunctions)

---

## 10. FFI via Kan Extensions

Cross-language interop in AutoP is modeled as Kan extensions. Each programming
language is a category. FFI is a functor between categories. The codensity
monad `Ran_K(K)` generates transformation rules.

Source: `omega_core/src/catkit/codensity.rs`,
`anomalon_kernel/lean4/Anomalon/CategoryTheory/Kan.lean`

---

## 11. Topological Memory Management

AutoP replaces both garbage collection and borrow checking with topological
contractibility. A memory region (scope) is safe to deallocate when its
simplicial complex is contractible (betti_1 == 0).

Source: `omega_core/src/compiler/lifetime_check.rs`

---

## 12. Geometric Concurrency

AutoP replaces locks, mutexes, and async/await with tensor products.

```atp
tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b
```

The boundary checker enforces:
1. No duplicate execute components
2. Execute names must be in params

Source: `omega_core/src/compiler/parser.rs` (TensorDecl),
`omega_core/src/compiler/boundary_check.rs` (check_tensors)

---

## 13. Example Programs

### 13.1 natural.atp (Full Showcase — Updated with Orbit)

```atp
-- Type: manifold with dimensional bound
manifold Natural : Dim(1) where
  section zero : Natural
  section succ : Natural -> Natural
  proof bounded : forall n, dim(n) = 1

-- Function: morphism with source/target
morphism add : Natural * Natural -> Natural where
  add(zero, n) = n
  add(succ(m), n) = succ(add(m, n))
  proof total : forall m n, exists k, add(m, n) = k

-- Module: sheaf with gluing axiom
sheaf Stack(T) where
  section empty : Stack(T)
  section push  : T * Stack(T) -> Stack(T)
  section pop   : Stack(T) -> T * Stack(T)
  proof inverse : forall t s, pop(push(t, s)) = (t, s)

-- I/O: adjunction (F dashv G)
adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h

-- Concurrency: tensor product
tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b

-- NEW (v2): blessed cycle for event loop
orbit event_loop : State -> State where
  step(s) = next(s)
  proof liveness : forall s, exists s2, step(s) = s2
```

**Verdict:** Diamond. Orbit blesses the State -> State cycle.

### 13.2 hello_world.atp (MVP)

```atp
manifold Point : Dim(0) where
  section origin : Point
  proof exists : forall p, dim(p) = 0

morphism identity : Point -> Point where
  identity(p) = p
  proof total : forall p, exists q, identity(p) = q
```

**Verdict:** Diamond. One manifold, one endomorphism (no cycle since
source == target after dedup), both carry proofs.

---

## 14. Gap Analysis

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
| No runtime code generation from TAST | PipelineAction::Execute has no codegen target yet    |

### What IS Built

- Complete lexer + parser + boundary checker + lifetime checker (~3,500 LOC Rust)
- **Orbit keyword and OrbitDecl** for blessed cycle declarations
- **PipelineAction** enum mapping OmegaVerdict to operational pipeline steps
- **OperationalOrbit** obstruction kind for informational cycle reporting
- PyO3 bridge for Python-driven compilation
- 6-valued Heyting verdict logic with lattice operations
- GF(2) Betti number computation with orbit partitioning
- Kahn's topological sort for deallocation ordering
- Lean 4 theorem definitions (universal properties)

---

## 15. Changelog from v001

| Fix | What Changed | Why |
|-----|-------------|-----|
| **Fix 1: Demoted Topos** | Added Section 1 (compile-time/runtime boundary). Removed all claims of "no runtime errors." | Topology guarantees structural correctness, not infallibility. |
| **Fix 2: Orbit Mandate** | Added `orbit` keyword, `OrbitDecl`, `OperationalOrbit`. Cycle partitioning in boundary_check.rs. | Blanket beta_1 > 0 rejection outlawed event loops and daemons. |
| **Fix 3: AST Confession** | Renamed internal representation to "Topological AST (TAST)". Acknowledged TypeExpr is a recursive tree. | Denying AST usage while building one is dishonest. |
| **Fix 4: OmegaVerdict Operationalized** | Added `PipelineAction` enum and `pipeline_action()` method. | Verdict was a dead-end classification with no operational mapping. |
| **Fix 5: Adjunction FFI** | Added runtime error handling section. Result<T, AdjunctionError> acknowledged. | Adjunction proofs guarantee plumbing, not physics. |
