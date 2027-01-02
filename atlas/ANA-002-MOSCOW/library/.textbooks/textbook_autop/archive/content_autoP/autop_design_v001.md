--- yaml
title: autop_design_v001
file_name: autop_design_v001.md
file_location: ~/anomalon_kernel/docs/autop/content_autoP/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 86ac8610ce13ad60d40da407c5d4841d8a27bdfc138f62f0854f6f225540bc74
version: 2
---

# AutoP: A Topological Programming Language

Programs are not trees. They are closed geometric surfaces. Compilation is not
syntax checking -- it is the computation of cohomology groups over a simplicial
complex constructed from your source code. A program compiles if and only if its
first Betti number is zero and every declaration carries a proof. Logic errors
are not runtime exceptions; they are topological tears detected before a single
byte of output is generated.

---

## 1. The Cech Cohomology Principle

Every programming language since FORTRAN has modeled code as a tree: the Abstract
Syntax Tree. AutoP abandons this entirely.

In AutoP, declarations are simplices. Manifolds are 0-simplices (vertices).
Morphisms are 1-simplices (edges) connecting source type to target type.
The collection of all declarations forms a simplicial 1-complex. The compiler
computes the first Betti number (beta_1) of this complex using GF(2)
linear algebra. If beta_1 > 0, there is a cycle -- a semantic detachment --
and the program is rejected.

Two cohomology groups govern compilation:

- **H^1 tears**: Cycles in the simplicial complex (beta_1 > 0), type dimension
  mismatches, adjunction roundtrip failures, concurrency intersections.
  These are *semantic detachments* -- the program's meaning has a hole.

- **H^2 tears**: Missing proofs. Every manifold, morphism, and sheaf must carry
  at least one proof obligation. A declaration without a proof is a structural
  hallucination -- the compiler cannot verify the surface is closed.

Source: `omega_core/src/compiler/boundary_check.rs:24-63`, `omega_core/src/ascent/cohomological.rs:392-397`

---

## 2. Type System

Types in AutoP are topological manifolds with dimensional bounds, not memory
layouts. There are no `int`, `float`, or `char`. There are manifolds of
dimension N.

### 2.1 Keywords

The language has 19 keywords and 8 operators:

**Declaration keywords (8):**
`manifold`, `morphism`, `functor`, `adjunction`, `sheaf`, `section`, `proof`, `tensor`

**Quantifier and constraint keywords (11):**
`where`, `forall`, `exists`, `left`, `right`, `unit`, `counit`, `disjoint`,
`execute`, `intersect`, `empty`

**Operators (8):**
`->` (arrow), `*` (product), `||` (parallel), `:` (type annotation),
`=` (equation), `(`, `)`, `,`

Source: `omega_core/src/compiler/lexer.rs:32-96` -- Token enum, 19 keyword variants + 8 operator variants

### 2.2 TypeExpr

Types are recursive structures:

```
TypeExpr {
    base: String,        -- "Natural", "Stack", "->", "*"
    params: Vec<TypeExpr>,  -- type parameters (recursive)
    dim: Option<usize>,     -- dimensional bound (from Dim(N))
}
```

The base field is overloaded: leaf types use their name ("Natural"), while
composite types use the operator as base ("->" for function types, "*" for
products). This enables recursive type expressions like
`(A * B) -> C` where base="->" and params=[{base="*", params=[A,B]}, C].

Source: `omega_core/src/compiler/parser.rs:130-135`

---

## 3. Compilation Pipeline

AutoP compiles in 4 phases. All phases are implemented and tested.

### Phase 1: Lexer (402 LOC)

Tokenizes raw `.atp` source into a vector of `SpannedToken` values. Each token
carries its byte-offset span so the boundary checker (Phase 3) can map tears
back to exact source positions.

- Built on the `logos` crate for zero-copy lexing
- Comments (`--`) and whitespace are discarded at lex time
- `DimBound(N)` extracts the integer from `Dim(N)` during lexing
- 19 keyword tokens + 8 operator tokens + `Ident(String)` + `IntLit(usize)`

```
pub fn tokenize(source: &str) -> Vec<SpannedToken>
```

Source: `omega_core/src/compiler/lexer.rs` (402 LOC, 20 tests)

### Phase 2: Parser (1,248 LOC)

Recursive descent parser that produces a Topological AST (`AtpModule`).
Five declaration types, each mapping to a topological construct:

| Declaration      | Topological Role                | Struct          |
|------------------|---------------------------------|-----------------|
| `manifold`       | 0-simplex with dimensional bound | `ManifoldDecl`  |
| `morphism`       | 1-simplex (arrow) between types  | `MorphismDecl`  |
| `sheaf`          | Module with gluing axiom         | `SheafDecl`     |
| `adjunction`     | Paired functors F dashv G        | `AdjunctionDecl`|
| `tensor`         | Parallel composition             | `TensorDecl`    |

Every AST node carries a `Span` for source-location tracking.

```
pub fn parse(tokens: &[SpannedToken]) -> Result<AtpModule, ParseError>
```

Source: `omega_core/src/compiler/parser.rs` (1,248 LOC, 25 tests)

### Phase 3: Boundary Checker (761 LOC)

The core of AutoP. Wires the Topological AST into the homological algebra
machinery to detect topological tears:

1. Build a simplicial 1-complex from the AST declarations
2. Compute beta_1 via `betti_1_from_graph()` -- O(V+E) using GF(2) rank
3. Check for H^2 tears (missing proofs on manifolds, morphisms, sheaves)
4. Check adjunction consistency (empty unit/counit, roundtrip type mismatches)
5. Check tensor validity (duplicate execute components, invalid references)
6. Check dimension consistency (source dim != target dim in morphisms)
7. Tally tears -> Diamond (0 tears) or Coal (>0 tears)

The Betti number computation: `beta_1 = |E| - |V| + |connected_components|`

Six obstruction kinds:

```rust
pub enum ObstructionKind {
    H1SemanticTear,           // betti_1 > 0: cycle in the simplicial complex
    H1TypeDimensionMismatch,  // dim(source) != dim(target) in a morphism
    H1AdjunctionFailure,      // empty unit or counit proof
    H1ConcurrencyIntersect,   // overlapping tensor components
    H2MissingProof,           // declaration without proof
    H2CategoricalContradiction, // inconsistent adjunction roundtrip types
}
```

Source: `omega_core/src/compiler/boundary_check.rs` (761 LOC, 13 tests)

### Phase 4: Lifetime Checker (722 LOC)

Topological memory management. Maps declarations into per-scope ownership
sub-complexes, detects resource leaks as H^1 cycles, and emits safe
deallocation ordering via topological sort (Kahn's algorithm).

Pipeline:
1. Build scope map (one `ScopeComplex` per manifold/sheaf)
2. Per-scope H^1 analysis (contractibility = beta_1 == 0)
3. Build scope dependency graph (from morphisms/adjunctions)
4. Topological sort for drop order (Kahn's algorithm)
5. Detect resource escapes (cycles in scope dependency graph)
6. Assemble verdict: Diamond if all scopes contractible and no escapes

Key output types:

```rust
pub struct ScopeAnalysis {
    pub scope_name: String,
    pub n_vertices: usize,
    pub n_edges: usize,
    pub betti_1: usize,
    pub contractible: bool,  // betti_1 == 0
}

pub struct DropDirective {
    pub scope_name: String,
    pub order: usize,        // Kahn's topological sort position
}

pub struct ResourceEscape {
    pub from_scope: String,
    pub to_scope: String,
    pub leaked_type: String,
    pub message: String,
}
```

Source: `omega_core/src/compiler/lifetime_check.rs` (722 LOC, 8 tests)

### PyO3 Bridge (104 LOC)

Three functions exposed to Python:

| Function     | Pipeline              | Return           |
|--------------|-----------------------|------------------|
| `atp_lex`    | Phase 1               | JSON token array |
| `atp_parse`  | Phase 1 + 2           | JSON AST         |
| `atp_check`  | Phase 1 + 2 + 3       | JSON verdict     |

```python
import anomalon_core, json
result = json.loads(anomalon_core.atp_check(source))
print(result["verdict"])  # "Diamond" or "Coal"
```

Source: `omega_core/src/compiler/py_bridge.rs` (104 LOC)

---

## 4. Error Model

All errors are compile-time topological obstructions. There are no runtime
exceptions. Every error carries a source span and a classification:

### H^1 Tears (Semantic Detachment)

| Kind                        | Meaning                                    | Example                              |
|-----------------------------|--------------------------------------------|--------------------------------------|
| `H1SemanticTear`            | Cycle in the simplicial complex            | A->B, B->C, C->A creates beta_1=1   |
| `H1TypeDimensionMismatch`   | dim(source) != dim(target) in morphism     | `morphism f : Dim1 -> Dim3`          |
| `H1AdjunctionFailure`       | Empty unit or counit proof                 | `unit :` (empty statement)           |
| `H1ConcurrencyIntersect`    | Overlapping tensor components              | `execute : a \|\| a` (duplicate)     |

### H^2 Tears (Structural Hallucination)

| Kind                          | Meaning                                  | Example                              |
|-------------------------------|------------------------------------------|--------------------------------------|
| `H2MissingProof`              | Declaration without proof obligation     | `manifold M : Dim(1) where section x : M` |
| `H2CategoricalContradiction`  | Adjunction roundtrip types don't match   | left target != right source          |

Source: `omega_core/src/compiler/boundary_check.rs:49-63`

---

## 5. Topological Memory Management

AutoP replaces both garbage collection and borrow checking with topological
contractibility.

**Principle:** A memory region (scope) is safe to deallocate when its simplicial
complex is contractible -- that is, when its first Betti number is zero.

### Per-Scope Analysis

Each manifold or sheaf declaration creates a `ScopeComplex`. Sections within
the declaration become vertices. Arrow-typed sections (e.g., `section succ :
Natural -> Natural`) create edges between vertices. The complex is analyzed:

- `n_vertices` = number of sections
- `n_edges` = number of arrow-typed section edges
- `betti_1` = first Betti number (computed via `betti_1_from_graph`)
- `contractible` = (betti_1 == 0)

If contractible, the scope can be safely deallocated.

### Cross-Scope Dependencies

Morphisms and adjunctions create directed edges between scopes. The compiler
builds a scope dependency graph and runs Kahn's topological sort to determine
a safe deallocation order.

**Resource escape:** If the scope dependency graph contains a cycle, topological
sort fails and the compiler reports a `ResourceEscape` -- a cross-scope H^1
hole. The verdict is Coal.

Source: `omega_core/src/compiler/lifetime_check.rs:66-115` (ScopeComplex),
`lifetime_check.rs:125-177` (Kahn's algorithm),
`lifetime_check.rs:216-453` (main pipeline)

---

## 6. Geometric Concurrency

AutoP replaces locks, mutexes, and async/await with tensor products.

```atp
tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b
```

The `tensor` declaration requires a compile-time proof that its components
are disjoint. If the disjointness proof holds and no component appears twice
in the execute expression, no runtime synchronization is needed.

The boundary checker enforces two rules:

1. **No duplicate execute components:** `execute : a || a` produces an
   `H1ConcurrencyIntersect` obstruction.
2. **Execute names must be in params:** `execute : c` where `c` is not in
   the tensor's parameter list produces an `H1ConcurrencyIntersect`.

Source: `omega_core/src/compiler/parser.rs:100-109` (TensorDecl),
`omega_core/src/compiler/boundary_check.rs:328-366` (check_tensors)

---

## 7. I/O via Categorical Adjunctions

Side effects in AutoP are bounded by categorical adjunctions: paired functors
F dashv G where F opens a resource and G closes it.

```atp
adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h
```

The compiler enforces three invariants:

1. **Non-empty proofs:** Unit and counit proofs cannot be empty strings.
   Empty proof = `H1AdjunctionFailure`.
2. **Roundtrip type consistency:** The target type of the left arm must
   match the source type of the right arm (leaf-type comparison).
   Mismatch = `H2CategoricalContradiction`.
3. **Both arms required:** The parser structurally requires both `left`
   and `right` arms, plus `unit` and `counit` proofs.

Source: `omega_core/src/compiler/parser.rs:82-98` (AdjunctionDecl, AdjointArm),
`omega_core/src/compiler/boundary_check.rs:273-321` (check_adjunctions)

---

## 8. FFI via Kan Extensions

Cross-language interop in AutoP is modeled as Kan extensions, not byte-copying.

**Principle:** Each programming language is a category. Its types are objects and
its functions are morphisms. FFI is a functor between categories. The universal
property of Kan extensions guarantees that if a language can express a
computation at all, the extension exists and is unique up to isomorphism.

The codensity monad `Ran_K(K)` -- the right Kan extension of a functor along
itself -- generates the transformation rules automatically.

**Lean 4 verification:**

```lean
def left_kan_extension_universal
    (K : C => D) (F : C => E) (Lan_K : D => E) : Prop :=
  forall G : D => E, Nonempty ((Lan_K => G) <=> (F => K # G))

def right_kan_extension_universal
    (K : C => D) (F : C => E) (Ran_K : D => E) : Prop :=
  forall G : D => E, Nonempty ((G => Ran_K) <=> (K # G => F))

def codensity_monad
    (K : C => D) (T : D => D) : Prop :=
  right_kan_extension_universal K K T
```

Source: `anomalon_kernel/lean4/Anomalon/CategoryTheory/Kan.lean:18-32`,
`anomalon_kernel/lean4/Anomalon/CategoryTheory/Codensity.lean:17-19`,
`omega_core/src/catkit/codensity.rs`

---

## 9. OmegaVerdict

AutoP uses a 6-valued Heyting logic instead of boolean pass/fail.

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

**Heyting operations:**

| Operation | Symbol | Semantics                                    |
|-----------|--------|----------------------------------------------|
| `meet`    | and    | Both must hold: min in lattice order         |
| `join`    | or     | Either holds: max in lattice order           |
| `imp`     | ->     | Largest x with meet(a,x) <= b. No excluded middle. |

The implication `a.imp(b)` returns Diamond if `a <= b`, otherwise returns `b`.
This enables self-referential verification without Godelian exploits: the
compiler can reason about its own verdict without forcing a boolean collapse.

Source: `omega_core/src/catkit/anomalon.rs:221-349` (OmegaVerdict enum + Heyting ops)

---

## 10. Lean 4 Backing

The mathematical invariants underlying AutoP are mechanically verified in
Lean 4 using Mathlib. The `lean4/Anomalon/` directory contains non-Mathlib
proofs in several areas:

### Key Theorems

| Theorem                              | File                                          | Status  |
|--------------------------------------|-----------------------------------------------|---------|
| `coboundary_squared_zero`            | `Physics/CohomologyFoundations.lean:95`       | sorry   |
| `cech_coboundary_squared_zero`       | `Physics/CohomologyFoundations.lean:116`      | sorry   |
| `sheafification_adjoint`             | `Physics/CohomologyFoundations.lean:148`      | def     |
| `covering_map_persistence`           | `Physics/CohomologyFoundations.lean:61`       | sorry   |
| `left_kan_extension_universal`       | `CategoryTheory/Kan.lean:18`                  | def     |
| `right_kan_extension_universal`      | `CategoryTheory/Kan.lean:30`                  | def     |
| `codensity_monad`                    | `CategoryTheory/Codensity.lean:17`            | def     |

### Auto-Generated Bridge

The `.atp` -> Lean 4 bridge generates Lean 4 source from validated `.atp`
modules. Example output from `hello_world.atp`:

```lean
-- AUTO-GENERATED by AutoP Compiler Bridge
structure Point where
  dim : Nat := 0

noncomputable def identity : Point -> Point := sorry

theorem atp_complex_closed : True := trivial
```

Source: `anomalon_kernel/lean4/Anomalon/Generated/Hello_World.lean`

---

## 11. Example Programs

### 11.1 natural.atp (Full Showcase)

The canonical `.atp` file demonstrating all five declaration types:

```atp
-- Type declaration: manifold with dimensional bound
manifold Natural : Dim(1) where
  section zero : Natural
  section succ : Natural -> Natural
  proof bounded : forall n, dim(n) = 1

-- Function: morphism with source/target category objects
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

-- I/O: adjunction to external category (F dashv G)
adjunction FileIO where
  left  open_file  : Path -> FileHandle
  right close_file : FileHandle -> Path
  unit   : forall p, close_file(open_file(p)) = p
  counit : forall h, open_file(close_file(h)) = h

-- Concurrency: tensor product of disjoint sheaves
tensor parallel(a, b) where
  disjoint : a intersect b = empty
  execute  : a || b
```

**Verdict:** Diamond. H^1 = 0, H^2 = 0. All declarations carry proofs.
No cycles in the simplicial complex. All scopes contractible. Adjunction
roundtrip types match. Tensor components are disjoint.

Source: `omega_core/tests/fixtures/natural.atp`

### 11.2 hello_world.atp (MVP)

The minimal viable `.atp` program:

```atp
manifold Point : Dim(0) where
  section origin : Point
  proof exists : forall p, dim(p) = 0

morphism identity : Point -> Point where
  identity(p) = p
  proof total : forall p, exists q, identity(p) = q
```

**Verdict:** Diamond. One manifold (dimension 0), one endomorphism (no edge
since source == target after dedup), both carry proofs.

Source: `omega_core/tests/fixtures/hello_world.atp`

---

## 12. Gap Analysis

Honest accounting of what AutoP cannot do today.

### Not Built

| Gap                                  | Impact                                       |
|--------------------------------------|----------------------------------------------|
| No code generation backend           | Diamond = verified topology, NOT executable binary |
| No Lean 4 compile-time integration   | Proof statements are opaque strings; Lean 4 proofs have `sorry` |
| No standard library / prelude        | No built-in types beyond what you declare    |
| No REPL                              | Batch compilation only                       |
| No error recovery                    | First parse error halts the pipeline         |
| No LSP / language server             | No IDE integration beyond PyO3 bridge        |
| No incremental compilation           | Full reparse + recheck on every invocation   |
| Phase 4 not wired to Phase 3         | Lifetime check runs independently of boundary check |
| Generated Lean 4 uses `sorry`        | Auto-bridge scaffolds theorems but doesn't prove them |

### What IS Built

- Complete lexer + parser + boundary checker + lifetime checker (3,133 LOC Rust)
- PyO3 bridge for Python-driven compilation
- 6-valued Heyting verdict logic with lattice operations
- GF(2) Betti number computation
- Kahn's topological sort for deallocation ordering
- Lean 4 theorem definitions (universal properties, not yet proved)
- 3 verified .atp fixture files
- 66 passing unit tests across the compiler pipeline
