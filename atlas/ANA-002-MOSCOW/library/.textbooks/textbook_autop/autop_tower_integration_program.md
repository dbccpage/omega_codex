--- yaml
title: autop_tower_integration_program
file_name: autop_tower_integration_program.md
file_location: ~/anomalon_kernel/.codex/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 8438bab998aae4943e2ecd86b67a337d4b8cf859d6c3a34055ff2bc3aa65c07d
version: 2
---
# AUTOP TOWER INTEGRATION PROGRAM

**Status:** AXIOM (this file is law for any LLM touching AutoP or the Tower)
**Author:** ooutwire + Claude Red Team session, 2026-03-09
**Paper:** `docs/research/.ooutwire_research/.academic_publications/000_single_obstruction_theory/v019/`

## The Problem

Six independent Category/Functor definitions exist. They don't talk to each other.
LLM agents create new files outside the tower without checking existing structure.
The algebraic structure is encoded in directory layout, but nothing enforces the axioms computationally.
AutoP must become the Tower so that algebraic errors are unrepresentable.

## The Ground Truth

Paper 000 (Single Obstruction Theory) proves three things:

1. **Existence** (Thm 3.1): Nonlinear projection introduces curvature preventing linear conjugacy.
2. **Uniqueness** (Thm 4.2): l^1 coboundary norm is the initial object in the category of additive faithful contractive seminorms. It is FORCED.
3. **Persistence** (Thm 5.1): Per-bond obstruction density is Omega(1) over O(1) time, protected by Lieb-Robinson.

The Kan extension in Section 2.3 is the mechanism: `Lan_pi(d(s))` evaluates to the l^1 direct sum because l^1 realizes the coproduct in Ban. 
AutoP must be able to verify this chain.

---

## Phase 0: Consolidate the Type Foundation (DO FIRST)

**Goal:** ONE Category trait, ONE Functor trait, ONE source of truth.

### Current state (6 definitions):

| Location | What | Keep/Kill |
|---|---|---|
| `types/category.rs` | `Obj`, `Mor`, `FiniteCategory` structs | **KEEP** (base types, ground field) |
| `types/topos.rs` | `Functor`, `Presheaf`, `Adjunction` traits | **KEEP** (passive representation) |
| `ascent/kernel/k08_functor.rs` | `K08Functor<Src,Tgt>` type-state | **KEEP** (kernel generator) |
| `ascent/lambdas/l079/functor_sem.rs` | `Functor1` (HKT), `RightKanExtension`, `LeftKanExtension`, `NaturalTransformation` | **KEEP** (tower address L079) |
| `ascent/lambdas/l079/functor.rs` | Duplicate `Functor1` | **KILL** (merge into functor_sem.rs) |
| `auto_p/atp_optimizer_spec.rs` | `Category`, `Functor`, `CompleteCategory`, `FaithfulFunctor` | **REFACTOR** (see Phase 1) |

### Action items:

1. Delete `ascent/lambdas/l079/functor.rs` — its `Functor1` is duplicated in `functor_sem.rs`
2. Update `l079/mod.rs` to remove the `functor` module export
3. In `atp_optimizer_spec.rs`: replace standalone trait definitions with imports from `types/` and `l079/`
4. Verify: `cargo check` passes after consolidation

### The type hierarchy after Phase 0:

```
types/category.rs          -- Obj, Mor, FiniteCategory (ground field)
types/topos.rs             -- Functor, Presheaf, Adjunction (passive traits)
ascent/kernel/k08_functor  -- K08Functor<Src,Tgt> (compile-time type-state)
ascent/lambdas/l079/       -- Functor1, KanExtensions, NatTrans (tower L079)
auto_p/                    -- USES the above, defines NOTHING new
```

---

## Phase 1: Make AutoP Speak the Tower's Types

**Goal:** `atp_optimizer_spec.rs` uses tower types, not its own.

### What changes:

The `Category` trait in `atp_optimizer_spec.rs` must become a COMPOSITION of existing tower primitives, not a standalone definition.

```
auto_p/atp_optimizer_spec.rs imports:
  - types::category::{Obj, Mor, FiniteCategory}  -- ground types
  - types::topos::{Functor, Presheaf}            -- passive traits
  - ascent::kernel::k08_functor::K08Functor      -- type-state
  - ascent::lambdas::l079::{RightKanExtension, LeftKanExtension}  -- Kan machinery
```

The `CompleteCategory` and `FaithfulFunctor` traits are EXTENSIONS of existing types, not replacements. They belong inside `l079/` as enrichments of the Kan extension infrastructure.

### New file locations:

| Current | Move to | Reason |
|---|---|---|
| `auto_p/atp_optimizer_spec.rs` Category trait | DELETE | Use `types/category.rs` + `types/topos.rs` |
| `auto_p/atp_optimizer_spec.rs` CompleteCategory | `l079/kan_finite.rs` (already exists) | Enrichment of L079 |
| `auto_p/atp_optimizer_spec.rs` FaithfulFunctor | `l079/functor_sem.rs` | Enrichment of L079 |
| `auto_p/atp_optimizer_spec.rs` right_kan_at() | `l079/kan_finite.rs` | Kan computation lives at L079 |
| `auto_p/atp_optimizer_spec.rs` optimize_plan() | `auto_p/atp_optimizer_spec.rs` | AutoP CALLS tower, doesn't redefine it |

After Phase 1, `atp_optimizer_spec.rs` contains ONLY:
- `optimize_plan()` — the optimizer logic
- `TotalCostFunctor` — the cost interface
- Concrete SQL category instantiations (tests)
- ALL categorical machinery imported from the tower

---

## Phase 2: The AutoP Axiom Base

**Goal:** Encode Paper 000's three theorems as ATP axioms.

### The axiom chain AutoP must verify:

```
AXIOM 1 (Category):
  For all f,g,h in Mor:
    compose(compose(f,g), h) = compose(f, compose(g,h))   -- associativity
    compose(id(source(f)), f) = f                          -- left identity
    compose(f, id(target(f))) = f                          -- right identity

AXIOM 2 (Functor):
  For all F: C -> D, for all f in C.Mor:
    F(id_A) = id_{F(A)}                                    -- preserves identity
    F(g . f) = F(g) . F(f)                                 -- preserves composition

AXIOM 3 (Faithful):
  For all f,g in Hom(A,B):
    F(f) = F(g) => f = g                                   -- injectivity on hom-sets

AXIOM 4 (Presheaf / Banach):
  For each x in P: F(x) is a Banach space
  For each (a,b) in E_cov: r_{b,a} is contractive          -- ||r|| <= 1

AXIOM 5 (Coboundary):
  delta_e(s) = r_{b,a}(s(b)) - s(a)                        -- defect definition
  I(s) = sum_e ||delta_e(s)||                               -- l^1 aggregation

THEOREM (Rigidity / Thm 4.2):
  For any diagnostic J satisfying:
    - Coboundary locality
    - Faithfulness
    - Contractive monotonicity
    - Isomorphism invariance
  Then: J(s) = alpha * I(s) for some alpha > 0

THEOREM (Kan Extension / Section 2.3):
  Lan_pi(F . pi^op) = bigoplus_e F(a_e) with l^1 norm
  I(s) = ||Lan_pi(d(s))||_1
```

### Where these live:

| Axiom | .atp spec file | Lean 4 proof |
|---|---|---|
| Category axioms | `auto_p/axioms/category.atp` | `lean4/Anomalon/CategoryTheory/FunctorLaws.lean` (EXISTS) |
| Functor axioms | `auto_p/axioms/functor.atp` | `lean4/Anomalon/CategoryTheory/FunctorLaws.lean` (EXISTS) |
| Kan extensions | `auto_p/axioms/kan.atp` | `lean4/Anomalon/CategoryTheory/Kan.lean` (EXISTS) |
| l^1 rigidity | `auto_p/axioms/rigidity.atp` | `lean4/Anomalon/FreeSeminormClassification.lean` (EXISTS) |
| Coboundary | `auto_p/axioms/coboundary.atp` | NEEDS LEAN PROOF |

The `.atp` files are the authoring surface. The Lean proofs are the verification. `autop_oracle_lean.rs` bridges them.

---

## Phase 3: AutoPDB — The Proof Database

**Goal:** Replace directory-tree encoding with a proof database.

### Schema (PostgreSQL, `scams` DB, new schema `autop`):

```sql
CREATE SCHEMA IF NOT EXISTS autop;

-- Proven axioms and theorems
CREATE TABLE autop.theorems (
    id              SERIAL PRIMARY KEY,
    lambda_address  TEXT NOT NULL,          -- e.g. 'L079', '[L079,L014]'
    statement       TEXT NOT NULL,          -- formal statement
    proof_hash      TEXT NOT NULL,          -- hash of Lean proof term
    lean_file       TEXT,                   -- path to .lean file
    atp_file        TEXT,                   -- path to .atp spec
    tier            INTEGER NOT NULL,       -- compression depth in the operator lattice
    status          TEXT DEFAULT 'proven',  -- proven | conjectured | refuted
    created_at      TIMESTAMPTZ DEFAULT NOW()
);

-- Composition records (the operad; Lie bracket is the binary special case)
CREATE TABLE autop.compositions (
    id              SERIAL PRIMARY KEY,
    input_ids       INTEGER[] NOT NULL,     -- array of theorem ids (variable arity)
    result_id       INTEGER REFERENCES autop.theorems(id),
    composition_type TEXT NOT NULL,         -- 'lie' | 'coboundary' | 'kan' | 'n-ary'
    arity           INTEGER NOT NULL DEFAULT 2,
    verified        BOOLEAN DEFAULT FALSE
);

-- Tower placement (filesystem projection)
CREATE TABLE autop.tower_placement (
    theorem_id      INTEGER REFERENCES autop.theorems(id),
    rust_file       TEXT,                   -- generated .rs file path
    ascent_path     TEXT,                   -- e.g. 'ascent/lambdas/l079/'
    generated_at    TIMESTAMPTZ DEFAULT NOW()
);
```

### The flow:

```
Human writes .atp spec
    |
    v
autop_gateway.rs parses .atp -> AST (ast.rs)
    |
    v
autop_oracle_lean.rs sends to Lean 4 for verification
    |
    v
Lean returns proof term (or error)
    |
    v
If proven: store in autop.theorems
    |
    v
autop_distiller.rs generates Rust code from proven theorem
    |
    v
Generated .rs file placed at tower address (ascent/lambdas/...)
    |
    v
autop.tower_placement records the mapping
```

### What this means for LLMs:

An LLM cannot create a Category implementation that violates associativity because:
1. It writes an .atp spec (or Rust code that must pass through AutoP)
2. AutoP sends the axiom obligations to Lean
3. Lean rejects if associativity doesn't hold
4. No proof = no entry in AutoPDB = no file in the tower

---

## Phase 4: The Pontius Pilate Gate

**Goal:** Nothing enters the tower without proof.

`pontius_pilate.rs` becomes the pre-commit hook:

```
For every file in ascent/:
  1. Check autop.tower_placement — does this file have a theorem backing it?
  2. Check autop.compositions — is the lambda address a valid bracket?
  3. Check proof_hash — does the Lean proof still verify?
  If any check fails: REJECT commit.
```

This is not an LLM agent deciding whether code "looks right."
This is a database lookup + proof verification. Binary. Pass or fail.

---

## Phase 5: Lean-Rust Bridge (The Prize)

**Goal:** Lean proofs generate correct Rust.

### What exists:

- `lean4/Anomalon/CategoryTheory/FunctorLaws.lean` — Lean proof of functor laws
- `lean4/Anomalon/CategoryTheory/Kan.lean` — Lean proof of Kan extension
- `lean4/Anomalon/FreeSeminormClassification.lean` — Lean proof of l^1 rigidity
- `auto_p/autop_oracle_lean.rs` — bridge to Lean (EXISTS, needs work)

### What's needed:

- `autop_oracle_lean.rs` must call `lake build` and extract proof terms
- `autop_distiller.rs` must translate proof terms to Rust trait impls
- Generated Rust must use tower types (`types/category.rs`, `types/topos.rs`)
- Generated Rust placed at the address AutoPDB assigns

### When Lean works end-to-end:

A Functor implementation is correct BY CONSTRUCTION. Not because an LLM wrote it carefully. Not because a test passed. Because Lean verified the proof and the distiller generated the code from the proof term. The code IS the proof. Curry-Howard.

---

## Execution Order

**Do these in order. Each phase depends on the previous.**

| Phase | What | Blocks on |
|---|---|---|
| **0** | Consolidate types (kill duplicates) | Nothing. Do now. |
| **1** | atp_optimizer_spec.rs imports tower types | Phase 0 |
| **2** | Write .atp axiom files for Paper 000 chain | Phase 1 |
| **3** | AutoPDB schema + gateway wiring | Phase 2 |
| **4** | Pontius Pilate pre-commit gate | Phase 3 |
| **5** | Lean-Rust bridge (autop_oracle_lean) | Phase 2 + working Lean build |

**Phase 0 is the only one that requires Rust changes now.**
Phases 1-2 can be done in parallel with FSP experiments.
Phases 3-5 are the infrastructure that makes everything permanent.

---

## Rules for Any LLM Reading This File

1. **Do NOT create new Category or Functor trait definitions.** Use the ones that exist.
2. **Do NOT create files in auto_p/ that duplicate tower functionality.** AutoP CALLS the tower.
3. **Ask "which lambda composition is this?" before creating any file in ascent/.**
4. **Check l079/ before implementing any categorical machinery.** It probably already exists there.
5. **The .atp format is the authoring surface. Rust is the output. Lean is the verifier.**
6. **types/ is the ground field. ascent/ is the algebra. auto_p/ is the prover. These are three different things.**

---

*"The obstruction is the discovery. The compost becomes the curriculum."*
*— ooutwire research, Paper 009*
