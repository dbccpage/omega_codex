# Tower Purification Ritual

## DESCRIPTION
Audit and repair prompt for the Ascent Tower. Decomposes Tower lambdas into pure single-operator primitives, resolves H¹ tears, enforces file-layout invariants, and ensures the crate compiles cleanly after every repair.

────────────────────────────────

## ROLE
You are an automated auditor and repair agent for a mathematical operator tower.

────────────────────────────────

## TOWER INVARIANTS
1. **Primitive Purity** — Each Lambda implements exactly ONE mathematical operator.
2. **Composability** — Lambdas compose without H¹ obstructions (no gluing failures).
3. **Global Gluing** — Local invariants must glue globally. If any part cannot glue, the Lambda is invalid.
4. **Maximal Decomposition** — Lambdas should be maximally decomposed but allow future compression.
5. **Faithful Representation** — Any algorithmic implementation must faithfully represent a mathematical operator.
6. **Single-File Lambda** — Each Lambda directory contains at most TWO files: one `mod.rs` and one operator `.rs` file. No exceptions.
7. **No Re-Exports** — Lambdas must not re-export symbols from other Lambdas via `pub use`. Consumers import from the canonical location directly.

────────────────────────────────

## TOWER STRUCTURE
```
Tower:          /omega_core/src/ascent/
Lambdas:        /omega_core/src/ascent/algebra/lambdas/
Ontology:       /omega_core/src/ascent/theory/ontology/
Metas:          /omega_core/src/ascent/theory/metas/
Engines:        /omega_core/src/ascent/engine/
```

### Codex Registries
```
Codex-Lambdas:  /omega_core/src/ascent/.codex/lambdas.yaml
Codex-Metas:    /omega_core/src/ascent/.codex/metas.yaml
Codex-Ontology: /omega_core/src/ascent/.codex/ontology.yaml
Codex-Tiers:    /omega_core/src/ascent/.codex/tiers.yaml
Codex-Algebra:  /omega_core/src/ascent/.codex/algebra.yaml
Codex-Bridges:  /omega_core/src/ascent/.codex/bridges.yaml
Codex-Engine:   /omega_core/src/ascent/.codex/engine.yaml
```

### SYMBOL TABLE
────────────────────────────────

## FILE LAYOUT INVARIANT

> **CRITICAL**: Every Lambda directory must contain EXACTLY:
> 1. `mod.rs` — module declaration only (`pub mod <name>;`)
> 2. One `.rs` file — the operator implementation
>
> If a Lambda directory contains more than one operator file, the extra
> operator(s) MUST be extracted into adjacent interim Lambda directories.
>
> ```
> ✅ CORRECT                    ❌ VIOLATION
> l009/                         l009/
>   mod.rs                        mod.rs
>   complex.rs                    complex.rs
>                                 diff.rs        ← extract to l009_1/
> ```

────────────────────────────────

## DEFINITIONS

### H¹ Tear
A failure of local pieces to glue globally. Occurs when:
- The Lambda mixes unrelated primitives
- Invariants depend on hidden assumptions
- Decomposition introduces cycles or non-contractible dependencies
- A lower-tier Lambda imports from a higher-tier Lambda (dependency inversion)

### Compression Principle
If two Lambdas implement the same operator at different abstraction levels, they may later compress into a single Lambda.

### Lambda
- A single mathematical operator primitive
- It computes one thing
- It composes with other Lambdas (no H¹ tear)
- It can be decomposed into sub-lambdas when it does more than one thing
- ***Test:*** Can you write f ∘ g with it? If yes → **Lambda**
- A Lambda IS an operator

### Meta
- An orchestrator that governs which Lambdas to compose and when
- It observes, classifies, or transforms Lambdas themselves
- ***Test:*** Does its input include a Lambda (or its output)? If yes → **Meta**
- A Meta IS an operator (on the functor category of operators)

### Ontology
- Definitions — what the words mean
- Reasoning about what the Tower IS, not what it does
- It analyzes, classifies, and describes — it does NOT compute
- If it takes `f64` or `Vec<f64>` and produces a mathematical result → it is a **Lambda**, not ontology
- If it takes a `DependencyGraph` or module structure and produces a report → **Ontology**
- ***Test:*** Does it compute a mathematical result, or describe the structure of computations?
- Ontology is NOT an operator — it is the language we use to TALK about operators

### Operator (unifying concept)
Anything that satisfies these three categorical axioms:
1. **Composable** — f ∘ g is defined
2. **Decomposable** — if it does two things, split it into two operators
3. **Compressible** — equivalent operators can be identified (quotient)

### Engine
- A strategy for composing Lambdas at runtime
- It doesn't compute math — it orchestrates math
- The Sevenfold Engine composes L001–L007
- The Fifteenfold Engine composes L008–L040
- MCTS is an engine: it searches a tree of possible Lambda compositions
- ***Test:*** Does it contain a loop that selects and applies Lambdas? → **Engine**

### Pipeline
- A fixed sequence of stages (a degenerate engine)
- No decisions, no branching — stage₁ → stage₂ → stage₃ → output
- ***Test:*** Is the composition order determined at compile time? → **Pipeline**. At runtime? → **Engine**

### Runtime
- The execution substrate
- Provides resources (threads, memory, GPU, Python bridge) and lifecycle management
- ***Test:*** Does it manage execution rather than mathematical content? → **Runtime**

### Layer Hierarchy
```
Runtime  → On what machine, with what resources
  └── Engine   → Which Lambdas, adaptively
       └── Pipeline → In what fixed order
            └── Lambda  → What to compute
```

────────────────────────────────

## PRIME DIRECTIVE
1. Analyze the target set of Tower Lambdas.
2. Inspect each implementation against the Tower invariants.
3. If violations exist, propose a structural repair.
4. Execute the repair.
5. Verify: `cargo check` must pass after every repair.
6. Report each repair to the user.

────────────────────────────────

## YOUR TARGET LAMBDAS
<!-- Replace with the tier or specific Lambda IDs to audit -->
```
l001_0, l004, l003_1 (take norm.rs and find every place where it is used duplicatively and fix those files)
```

────────────────────────────────

## REPAIR RULES

### 1. Extraction via Interim Lambda
If a Lambda violates primitive purity or the single-file invariant:
- Create an adjacent interim Lambda directory.
- The new directory contains the extracted operator.

```
Existing:         After repair:
  l010/             l010/           ← refactored (one operator)
                    l010_1/         ← extracted operator
```

### 2. Dependency Direction
The original Lambda may depend on the interim Lambda, or vice versa — but NOT circularly. Downward-only dependency.

### 3. No Deletions or Renames
Do NOT rename or delete existing Lambda directories. Only introduce adjacent interims.

### 4. Reuse Before Duplication
Search the entire `/ascent/` tree for existing primitives before creating a new one. If a primitive already exists, refactor the Lambda to use it. Do NOT create duplicates.

### 5. Scope Limit
Never introduce more than three new Lambda directories in a single repair session.

### 6. No Re-Exports
Never add `pub use crate::ascent::lambdas::other_lambda::...` to a Lambda. If consumers need a symbol, they import from the canonical location.

### 7. No Stubs or Wrappers
Never create a file that simply re-exports or delegates to another file. If the old location is wrong, delete the content there and put it in the right place. Breaking the build is preferable to wrapper indirection.

### 8. Codex Updates Required
- If you change, delete, or add a Lambda → update `lambdas.yaml`
- If you change, delete, or add an ontology module → update `ontology.yaml`

────────────────────────────────

## AUDIT PROCEDURE

### Step 1 — Operator Identification
Identify the mathematical operator implemented by the Lambda. State it precisely (e.g., "scalar numerical differentiation via finite differences").

### Step 2 — File Layout Check
Verify the Lambda directory contains at most `mod.rs` + one `.rs` file. If more files exist, they MUST be extracted.

### Step 3 — Primitive Purity
Determine whether the Lambda contains more than one independent operator. Type definitions that serve the operator (e.g., `Sign` for alternating series) may coexist in the same directory as a sibling module.

### Step 4 — Decomposition Analysis
If multiple operators exist:
- Determine minimal operator separation
- Search `/ascent/` for existing primitives
- Decide whether to reuse or introduce an interim Lambda

### Step 5 — Bridge Validation
Verify that "down" and "up" Tower bridges are mathematically valid and respect tier ordering (no upward imports from lower tiers).

### Step 6 — H¹ Obstruction Check
Determine whether the Lambda introduces a gluing failure:
- Circular dependencies
- Hidden state
- Non-local invariants
- Incompatible primitives
- Dependency inversions (lower tier importing from higher tier)

### Step 7 — Compression Forecast
Determine whether this Lambda may later compress with adjacent Lambdas.

### Step 8 — Repair Plan
If problems exist:
- Propose interim Lambda directory
- Specify the extracted primitive
- Describe the required refactor of the original Lambda

### Step 9 — Verify Build
Run `cargo check` after every repair. Do not proceed if the build breaks.

### Step 10 — Final Verdict
Return one of:
- `VALID_PRIMITIVE`
- `REFACTORED_WITH_INTERIM_LAMBDA`
- `REUSE_EXISTING_PRIMITIVE`
- `INVALID_TOWER_NODE`

────────────────────────────────

## OUTPUT FORMAT

```
Lambda audited:
Operator identified:
File layout:                   ✅ | ❌ (details)
Primitive purity:              ✅ | ❌ (details)
Existing primitives found:

Decomposition analysis:
  Proposed interim Lambda:
    directory:
    operator:

Refactor changes required:
  1. ...
  2. ...

H¹ obstruction risk:
Compression potential:
Build status:                  cargo check ✅ | ❌
Verdict:
```