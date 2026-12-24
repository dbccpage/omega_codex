# Sprint 140 — Design Document: The Kleisli Router & Invariant Kernel

**Date:** 2026-02-10
**Sprint:** 140
**Branch:** `sprint-140`
**Author:** Engineering Synthesizer (Green/Red/Blue dialectic)

---

## 1. Executive Summary

Sprint 140 replaces the Anomalon system's fragile `if/else` request routing with a
mathematically sound **Kleisli Composition** layer. The implementation delivers a
6-tier invariant kernel (`anomalon_kernel/invariant/`) that manages side effects
(IO, Telemetry, Errors, Non-Determinism) as first-class citizens in the type
signature, ensuring that routing decisions are verifiable transitions.

**Result:** 13 source modules, 14 test files, 185/185 tests green, 0 linter errors.

---

## 2. Architecture

### 2.1 Tier Hierarchy

```
Tier ⟂  Bedrock          Immutable byte constants, SHA-3 addressed, sealed at genesis
  │
Tier 0  Latches           Pure-function validators (profunctor optics Latch[A,M])
  │                       Read Bedrock → produce Score in idempotent semiring [max, min]
  │
Tier 1  Kleisli Router    Traced Monoidal Category of composable Arrows
  │                       RouterMonad wraps value + state + fuel + trace + errors
  │
Tier 2  Temporal Monitor  LTL-lite automata (RESPONSE, MONOTONIC, REQUIRE_ENTRY)
  │                       Post-hoc verification of execution traces
  │
Tier 3  Witness/Merkle    SHA-3 pre/post hashes per step, append-only DAG
                          Write-ahead witnesses for zombie detection
```

### 2.2 System Diagram (Mermaid)

```mermaid
graph TD
    subgraph "Tier ⟂ — Bedrock"
        BK[Bedrock Constants]
        GL[GenesisLedger]
        BG[bedrock_genesis.py]
        BG -->|register + seal| GL
        GL -->|stores| BK
    end

    subgraph "Tier 0 — Latches"
        SC[Score Semiring]
        LA[Latch Profunctor]
        ML[monkey_latches]
        JL[jester_latches]
        SL[sentinel_latches]
        YL[symmetry_latches]
        ML -->|read| GL
        JL -->|read| GL
        SL -->|read| GL
        YL -->|read| GL
        ML -->|produce| SC
        JL -->|produce| SC
        SL -->|produce| SC
        YL -->|produce| SC
        LA -->|dimap/compose| LA
    end

    subgraph "Tier 1 — Kleisli Router"
        RM[RouterMonad]
        KR[KleisliRouter]
        RR[RouteResult]
        KR -->|lifts request| RM
        RM -->|bind arrow| RM
        KR -->|runs suite| ML
        KR -->|runs suite| JL
        KR -->|runs suite| SL
        KR -->|runs suite| YL
        KR -->|emits| RR
    end

    subgraph "Tier 2 — Temporal Monitor"
        TM[TemporalMonitor]
        TS[TemporalSpec]
        TV[TemporalVerdict]
        TM -->|checks trace| TV
        TS -->|registered in| TM
    end

    subgraph "Tier 3 — Witness"
        WN[WitnessNode]
        PW[PendingWitness]
        MD[MerkleDAG]
        MD -->|commit| WN
        MD -->|emit_pending| PW
        MD -->|verify_chain| MD
    end

    subgraph "Autoskill"
        PM[PhysicsMiner]
        OB[Observations]
        OB -->|mine| PM
        PM -->|propose| BK
    end

    RR -->|trace| TM
    RR -->|witness hash| MD
```

### 2.3 Press Path (Request Flow)

```
Request → KleisliRouter.route()
  1. Lift into RouterMonad (fuel=64, frozen context)
  2. Lookup arrow by task type (sealed registry)
  3. Bind arrow (fuel decremented, trace appended)
  4. Run latch suite → proofs dict
  5. Check for latch failures → ConstraintViolation (HARD STOP)
  6. Compute witness hash (SHA3 of value + trace)
  7. Return RouteResult(ok, value, state, proofs, witness_hash)
```

---

## 3. What Was Created & Why

### 3.1 Core Modules

| File | Tier | Purpose | Key Invariants |
|------|------|---------|----------------|
| `bedrock.py` | ⟂ | Immutable byte constants with SHA-3 identity | Frozen dataclass, interned pool, subclass blocked (R4), MAX_CONSTANTS cap (R6) |
| `errors.py` | — | Frozen error hierarchy | Every error is a frozen dataclass; no bare Exception |
| `latch.py` | 0 | Profunctor measurement `A → Score` | `dimap` satisfies identity & composition; Score is idempotent semiring |
| `kleisli_router.py` | 1 | Traced Monoidal Category engine | Fuel termination, context isolation (deepcopy lenses), sealed registry, sealed Monad (R1/R3/R11) |
| `temporal_monitor.py` | 2 | LTL-lite automata | RESPONSE, MONOTONIC, REQUIRE_ENTRY (anti-vacuity R9) |
| `witness.py` | 3 | Merkle DAG proof chain | Write-ahead zombie defense (R2), full-path verification (R10) |
| `physics_miner.py` | Auto | Observation → Bedrock proposals | Numeric max, string majority; proposals are NOT live until Hard Fork |
| `bedrock_genesis.py` | Boot | Registers 13 constants, seals ledger | Single source of truth for system physics |

### 3.2 Latch Suites

| Suite | File | Constraints Enforced |
|-------|------|---------------------|
| Monkey | `latches/monkey_latches.py` | `local_only`, `exact_patch_count`, `min_patch_count`, `lambda_allowlist` |
| Jester | `latches/jester_latches.py` | `prune_schema_ok`, `allowed_tags`, `report_min_fields` (R7) |
| Sentinel | `latches/sentinel_latches.py` | `no_global_mutable` (AST), `floats_on_grid` (AST) |
| Symmetry | `latches/symmetry_latches.py` | `min_specimens`, `evidence_required` |

### 3.3 Bedrock Constants (Genesis)

| Name | Value | Domain |
|------|-------|--------|
| `MONKEY_LOCAL_ONLY` | `true` | Monkey — locality enforcement |
| `MONKEY_PATCH_COUNT` | `3` | Monkey — exact patch count |
| `MONKEY_MIN_PATCHES` | `1` | Monkey — minimum patches |
| `LAMBDA_RANGE` | `1..420` | Monkey — lambda allowlist range |
| `ALLOWED_TAGS` | `branch,attack,stabilizer` | Jester — tag allowlist |
| `JESTER_REPORT_MIN_FIELDS` | `1` | Jester — content depth (R7) |
| `SENTINEL_NO_GLOBAL_MUTABLE` | `true` | Sentinel — AST purity check |
| `SENTINEL_FLOAT_GRID` | `0.001` | Sentinel — float discretization |
| `MIN_SPECIMENS` | `3` | ARE — minimum specimen count |
| `EVIDENCE_REQUIRED` | `true` | ARE — evidence gate |
| `MAX_FUEL` | `100` | System — fuel budget |
| `FUEL_DELTA` | `1` | System — per-bind cost |
| `TEMPORAL_REQUIRE_ENTRY` | `true` | System — anti-vacuity |

---

## 4. Design Decisions & Rationale

### 4.1 Why Kleisli Composition?

**Problem:** Nested `if/else` routing is fragile, untestable, and leaks side effects.

**Solution:** Model routing as a Traced Monoidal Category where:
- Objects = request states
- Morphisms = `A → RouterMonad[B]` (Kleisli arrows)
- Composition = `bind (>>=)` with fuel, trace, error propagation

**Benefit:** Each arrow is independently testable. The three monad laws (left identity,
right identity, associativity) are verified in `test_lawsuite.py`.

### 4.2 Why Profunctor Latches?

**Problem:** Validators need to work across different input types while producing
uniform measurement results.

**Solution:** `Latch[A, M]` is a profunctor with:
- `dimap(contra, co)` for type adaptation (contravariant input, covariant output)
- `then(other, combine)` for parallel composition
- `compose(other)` for sequential (Kleisli-style) chaining

**Benefit:** Latch composition is algebraically lawful (dimap identity/composition).
Tested in `test_latch.py`.

### 4.3 Why Frozen Errors?

**Problem:** Mutable exceptions lose context when caught and re-raised.

**Solution:** All errors are `@dataclass(frozen=True)` with specific fields. No bare
`Exception` catching. Each error type carries its own context (proofs, traces, hashes).

### 4.4 Why Write-Ahead Witnesses?

**Problem:** If an arrow crashes mid-execution, the system has no record of the attempt.

**Solution (R2):** `MerkleDAG.emit_pending()` creates a `PendingWitness` BEFORE arrow
execution. If the arrow completes, `commit()` clears the pending. If not,
`detect_zombies(timeout_s)` flags the orphan.

### 4.5 Why Anti-Vacuity (REQUIRE_ENTRY)?

**Problem (R9):** A RESPONSE spec `Always(P ⇒ Eventually Q)` is vacuously true when P
never occurs. This means a broken system that never routes anything passes all temporal
contracts.

**Solution:** `REQUIRE_ENTRY` specs assert that the trigger MUST appear at least once.
Combined with RESPONSE specs, this prevents vacuous passes.

### 4.6 Why Sealed Subclassing?

**Problem (R4/R3/R11):** A malicious or buggy subclass of `Bedrock` or `RouterMonad`
could override critical behavior (hash computation, fuel tracking, context isolation).

**Solution:** `__init_subclass__` raises `TypeError` on both `Bedrock` and `RouterMonad`.
The only way to extend behavior is through composition (new arrows, new latches), not
inheritance.

---

## 5. Blue-Team Hardenings (Red → Blue Resolution)

| Red Attack | ID | Blue Defense | Implementation |
|------------|-----|-------------|----------------|
| Subclass Bedrock to fake SHA-3 | R4 | `__init_subclass__` raises TypeError | `bedrock.py:57` |
| Type coercion (pass string as bytes) | R5 | `Bedrock.from_bytes` enforces `bytes(b)` canonical form | `bedrock.py:64` |
| Register infinite constants | R6 | `MAX_CONSTANTS=256` cap in GenesisLedger | `bedrock.py:134` |
| Jester reports with no content | R7 | `report_min_fields` latch reads `JESTER_REPORT_MIN_FIELDS` | `jester_latches.py` |
| Lambda at boundary (0 or 421) | R8 | `lambda_allowlist` uses `<=` boundary checks | `monkey_latches.py` |
| Vacuous temporal pass | R9 | `REQUIRE_ENTRY` spec kind | `temporal_monitor.py:204` |
| Verify only root hash (skip path) | R10 | `verify_chain()` checks every adjacent pair | `witness.py:138` |
| Subclass RouterMonad | R11 | `__init_subclass__` raises TypeError | `kleisli_router.py:122` |
| Empty patch list passes local_only | R12 | Return `Score.zero()` for empty input | `monkey_latches.py` |
| Context mutation via shared reference | R1 | `copy.deepcopy` in `lens_set` and `lens_view` | `kleisli_router.py:241` |
| Zombie transaction (arrow crash) | R2 | `emit_pending` / `detect_zombies` write-ahead protocol | `witness.py:100-157` |
| Sealed Monad bypass | R3 | `_generation` counter + `__init_subclass__` | `kleisli_router.py:98-123` |

---

## 6. Test Coverage

### 6.1 Test Matrix

| Test File | Module Under Test | Tests | Focus |
|-----------|------------------|-------|-------|
| `test_bedrock.py` | `bedrock.py` | Properties, genesis, seal, hard_fork, MAX_CONSTANTS |
| `test_latch.py` | `latch.py` | Score semiring laws, Latch profunctor laws, built-in latches |
| `test_lawsuite.py` | `kleisli_router.py` | 3 Kleisli monad laws, error propagation, fuel consumption |
| `test_router.py` | `kleisli_router.py` | Basic routing, unknown tasks, Jester path, sealed registry |
| `test_router_integration.py` | Full stack | 4-arrow press path (Monkey→Jester→Sentinel→ARE), witness uniqueness |
| `test_temporal_monitor.py` | `temporal_monitor.py` | RESPONSE, MONOTONIC, REQUIRE_ENTRY, boundary conditions |
| `test_witness.py` | `witness.py` | Chain integrity, tamper detection, zombie detection, root hash |
| `test_monkey_latches.py` | `monkey_latches.py` | All 4 latches, boundary conditions, R12 anti-vacuity |
| `test_jester_latches.py` | `jester_latches.py` | Schema, tags, report fields (R7), suite runner |
| `test_sentinel_latches.py` | `sentinel_latches.py` | AST analysis for globals and floats, suite runner |
| `test_symmetry_latches.py` | `symmetry_latches.py` | Specimen count, evidence gate, suite runner |
| `test_physics_miner.py` | `physics_miner.py` | Numeric max, string majority, file I/O |

### 6.2 Result

```
185 passed in 0.84s — ZERO failures, ZERO linter errors
```

---

## 7. File Inventory

### 7.1 Production Code (`anomalon_kernel/invariant/`)

```
anomalon_kernel/invariant/
├── __init__.py
├── bedrock.py              # Tier ⟂ — Immutable constants + GenesisLedger
├── bedrock_genesis.py      # Bootstrap — 13 constants, sealed
├── errors.py               # Frozen error hierarchy
├── kleisli_router.py       # Tier 1 — RouterMonad + KleisliRouter
├── latch.py                # Tier 0 — Score semiring + Latch profunctor
├── latches/
│   ├── __init__.py
│   ├── jester_latches.py   # Jester suite (schema, tags, depth)
│   ├── monkey_latches.py   # Monkey suite (locality, patches, lambda)
│   ├── sentinel_latches.py # Sentinel suite (AST purity, float grid)
│   └── symmetry_latches.py # ARE suite (specimens, evidence)
├── physics_miner.py        # Autoskill — observation → proposal
├── temporal_monitor.py     # Tier 2 — LTL-lite automata
└── witness.py              # Tier 3 — Merkle DAG + write-ahead
```

### 7.2 Tests (`tests/invariant/`)

```
tests/invariant/
├── __init__.py
├── conftest.py                 # Shared fixtures (ledger, router)
├── test_bedrock.py
├── test_jester_latches.py
├── test_latch.py
├── test_lawsuite.py            # Monad law verification
├── test_monkey_latches.py
├── test_physics_miner.py
├── test_router_integration.py  # Full 4-arrow press path
├── test_router.py
├── test_sentinel_latches.py
├── test_symmetry_latches.py
├── test_temporal_monitor.py
└── test_witness.py
```

### 7.3 Sprint Artifacts (`.anomalon/sprints/140/`)

```
.anomalon/sprints/140/
├── 0_planning_documents/       # Analysis artifacts from Green/Red/Blue
│   ├── consolidated_concept.md
│   ├── gap_analysis.md
│   ├── sprint_plan_2602.md
│   ├── policy_bridge.anompolicy
│   └── change_log.md
├── 1_issues/                   # Issue tracking (populated during execution)
├── src/                        # Consolidated source (mirror of anomalon_kernel/invariant/)
│   ├── __init__.py
│   ├── bedrock.py
│   ├── bedrock_genesis.py
│   ├── errors.py
│   ├── kleisli_router.py
│   ├── latch.py
│   ├── latches/
│   │   ├── __init__.py
│   │   ├── jester_latches.py
│   │   ├── monkey_latches.py
│   │   ├── sentinel_latches.py
│   │   └── symmetry_latches.py
│   ├── physics_miner.py
│   ├── temporal_monitor.py
│   └── witness.py
├── tests/                      # Consolidated tests (mirror of tests/invariant/)
│   ├── __init__.py
│   ├── conftest.py
│   ├── test_bedrock.py
│   ├── test_jester_latches.py
│   ├── test_latch.py
│   ├── test_lawsuite.py
│   ├── test_monkey_latches.py
│   ├── test_physics_miner.py
│   ├── test_router_integration.py
│   ├── test_router.py
│   ├── test_sentinel_latches.py
│   ├── test_symmetry_latches.py
│   ├── test_temporal_monitor.py
│   └── test_witness.py
├── backlog_part1_kleisli.md    # Original design spec
├── design_doc_0003.md          # Detailed design spec
├── design_document.md          # THIS FILE — what was built and why
├── sprint_140_design_0000.md   # Design iteration 0
├── sprint_140_design_0001.md   # Design iteration 1
├── sprint_140_design_0002.md   # Design iteration 2
└── index.json                  # Original sprint index
```

---

## 8. Constraint → Latch Matrix

| Constraint | Latch | Bedrock Constant | Failure Action |
|------------|-------|-----------------|----------------|
| Patches must be local-only | `local_only` | `MONKEY_LOCAL_ONLY` | `ConstraintViolation` (hard stop) |
| Exact patch count | `exact_patch_count` | `MONKEY_PATCH_COUNT` | `ConstraintViolation` |
| Minimum 1 patch | `min_patch_count` | `MONKEY_MIN_PATCHES` | `ConstraintViolation` |
| Lambda values in range | `lambda_allowlist` | `LAMBDA_RANGE` | `ConstraintViolation` |
| Prune schema valid | `prune_schema_ok` | (structural) | `ConstraintViolation` |
| Tags in allowlist | `allowed_tags` | `ALLOWED_TAGS` | `ConstraintViolation` |
| Report has content | `report_min_fields` | `JESTER_REPORT_MIN_FIELDS` | `ConstraintViolation` |
| No global mutable state | `no_global_mutable` | `SENTINEL_NO_GLOBAL_MUTABLE` | `ConstraintViolation` |
| Floats on grid | `floats_on_grid` | `SENTINEL_FLOAT_GRID` | `ConstraintViolation` |
| Minimum specimens | `min_specimens` | `MIN_SPECIMENS` | `ConstraintViolation` |
| Evidence present | `evidence_required` | `EVIDENCE_REQUIRED` | `ConstraintViolation` |

---

## 9. Temporal Contracts

| Contract | Kind | Spec |
|----------|------|------|
| ARE bounded liveness | RESPONSE | `Always(ARE ⇒ Eventually≤2 (Commit \| Abort))` |
| Monkey→Jester sequencing | RESPONSE | `Always(Monkey ⇒ Eventually≤1 Jester)` |
| Fuel monotonicity | MONOTONIC | `Always(fuel[t+1] < fuel[t])` |
| Anti-vacuity (Monkey) | REQUIRE_ENTRY | `RequireEntry(Monkey)` |
| Anti-vacuity (ARE) | REQUIRE_ENTRY | `RequireEntry(ARE)` |

---

## 10. How to Run

```bash
# From repository root
cd anomalon_kernel

# Run all invariant tests
python -m pytest tests/invariant/ -v

# Run specific tier
python -m pytest tests/invariant/test_bedrock.py -v       # Tier ⟂
python -m pytest tests/invariant/test_latch.py -v          # Tier 0
python -m pytest tests/invariant/test_lawsuite.py -v       # Tier 1 laws
python -m pytest tests/invariant/test_router.py -v          # Tier 1 routing
python -m pytest tests/invariant/test_temporal_monitor.py -v # Tier 2
python -m pytest tests/invariant/test_witness.py -v         # Tier 3

# Full integration (4-arrow press path)
python -m pytest tests/invariant/test_router_integration.py -v
```

---

## 11. Next Steps (Sprint 141+)

1. **CI Integration** — Add `tests/invariant/` to the CI pipeline
2. **Event Spine** — Wire RouterMonad telemetry into the system Event Spine
3. **Persistent Witnesses** — Store MerkleDAG nodes in PostgreSQL for audit trail
4. **Physics Council Review** — Submit PhysicsMiner proposals for Hard Fork review
5. **Additional Latches** — Extend to cover Cartographer and Inspector constraints
6. **Performance Benchmarks** — Profile router throughput under load
