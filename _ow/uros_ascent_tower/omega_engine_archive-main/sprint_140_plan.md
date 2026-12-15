# Sprint 140 Plan — The Kleisli Router

**Sprint Number:** 140
**Sprint Goal:** Replace fragile if/else routing with a mathematically sound Kleisli Composition layer; deliver the full Invariant Kernel (Bedrock → Latches → Router → Temporal → Witness)
**Sprint Type:** Feature
**Dates:** 2026-02-10
**Capacity:** 30 points (High)
**Status:** COMPLETE (verification sprint — all stories pre-implemented via RBG dialectic)

---

## Sprint Goal

Implement the 6-tier Anomalon Invariant Kernel:
1. Tier ⟂ (Bedrock) — Immutable byte constants with SHA-3 identity, sealed GenesisLedger
2. Tier 0 (Latches) — Profunctor measurement validators with idempotent Score semiring
3. Tier 1 (Kleisli Router) — RouterMonad + KleisliRouter as a Traced Monoidal Category
4. Tier 2 (Temporal Monitor) — LTL-lite automata for post-hoc trace verification
5. Tier 3 (Witness/Merkle) — Append-only DAG with write-ahead zombie defense
6. Autoskill (Physics Miner) — Observation → Bedrock proposal pipeline

---

## Epics

### Epic 1: Tier ⟂ — Bedrock Foundation
**Points:** 5

### Epic 2: Tier 0 — Latch Framework & Suites
**Points:** 8

### Epic 3: Tier 1 — Kleisli Router Engine
**Points:** 8

### Epic 4: Tier 2 — Temporal Monitor
**Points:** 3

### Epic 5: Tier 3 — Witness / Merkle DAG
**Points:** 3

### Epic 6: Autoskill — Physics Miner
**Points:** 3

**Total:** 30 points

---

## Stories

### [STORY-140-001] Bedrock 0-Simplex & GenesisLedger

**As a** kernel developer
**I want** immutable byte constants with SHA-3 identity and a sealed registry
**So that** the system's physics are tamper-proof and auditable

#### Acceptance Criteria
- [x] `Bedrock` is a frozen dataclass with `_bytes: bytes`
- [x] `Bedrock.from_bytes()` and `from_str()` factory methods intern instances
- [x] SHA-3 identity via `hex_id` property
- [x] `__init_subclass__` raises `TypeError` (R4 defense)
- [x] `GenesisLedger` supports register/seal/hard_fork lifecycle
- [x] `MAX_CONSTANTS=256` cap prevents overflow (R6 defense)

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_bedrock.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Exact SHA-3 hex values verified
  - [x] Sealed ledger rejects registration
  - [x] Hard fork resets correctly
  - [x] MAX_CONSTANTS cap enforced

#### Technical Notes
- Interning pool with threading Lock for thread safety
- `bytes(b)` canonical form prevents aliasing (R5)

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-140-002] Genesis Bootstrap (13 Constants)

**As a** kernel developer
**I want** a bootstrap function that registers all system Bedrock constants
**So that** there is a single source of truth for system physics

#### Acceptance Criteria
- [x] `bootstrap_genesis()` registers exactly 13 constants
- [x] Constants cover Monkey (4), Jester (2), Sentinel (2), ARE (2), System (3)
- [x] Ledger is sealed after registration
- [x] All constant values are well-formed `NAME=VALUE` byte strings

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_bedrock.py` (bootstrap tests in conftest)
- [x] Coverage target: 100%

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-140-003] Score Semiring & Latch Profunctor

**As a** kernel developer
**I want** a Score type with idempotent semiring operations and a Latch profunctor
**So that** measurements compose algebraically (dimap, then, compose)

#### Acceptance Criteria
- [x] `Score` is frozen dataclass clamped to `[0, 1]`
- [x] `__or__` (⊕) = max, `__and__` (⊗) = min
- [x] `Score.one()` is multiplicative identity, `Score.zero()` is additive identity
- [x] `Latch` supports `dimap(contra, co)`, `then(other, combine)`, `compose(other)`
- [x] Profunctor laws verified: `dimap(id, id) ≡ id`, composition law
- [x] Built-in latches: `size_le`, `equals`, `in_range`

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_latch.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] All semiring laws tested (identity, commutative, associative, idempotent, annihilation)
  - [x] Profunctor identity and composition laws
  - [x] Edge values (0.0, 1.0, negative, >1.0)

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-140-004] Frozen Error Hierarchy

**As a** kernel developer
**I want** a typed, frozen error hierarchy with no bare Exception
**So that** error handling is explicit and errors carry full context

#### Acceptance Criteria
- [x] `RouterError` base with `code`, `message`, `context` fields
- [x] `ConstraintViolation` with `proofs` dict
- [x] `LoopExhausted` with `fuel_consumed`
- [x] `TemporalViolation` with `contract` and `trace`
- [x] `WitnessChainBreak` with `step_index`, `expected_hash`, `actual_hash`
- [x] `ZombieTransaction` with `pending_step_id`, `timeout_s`
- [x] `RegistrySealedError`, `UnknownTaskError`
- [x] All errors are frozen dataclasses

#### Test Requirements
- [x] Test type: unit (tested through router and witness tests)
- [x] Coverage target: 100%

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-140-005] Monkey Latch Suite

**As a** kernel developer
**I want** deterministic Monkey latches reading Bedrock constants
**So that** patch locality, count, and lambda range are enforced at Tier 0

#### Acceptance Criteria
- [x] `local_only` checks all patches have `local=True`, fails on empty (R12)
- [x] `exact_patch_count` validates count against `MONKEY_PATCH_COUNT`
- [x] `min_patch_count` validates minimum against `MONKEY_MIN_PATCHES`
- [x] `lambda_allowlist` validates range from `LAMBDA_RANGE`, fails on empty (R12), boundary checks (R8)
- [x] `run_monkey_suite` runs all latches and returns proofs dict

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_monkey_latches.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Boundary values tested (lambda 0, 1, 420, 421)
  - [x] Empty input returns Score.zero (R12)
  - [x] Exact pass/fail counts verified

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-140-006] Jester Latch Suite

**As a** kernel developer
**I want** Jester latches for schema validation, tag allowlisting, and content depth
**So that** Jester reports are structurally valid

#### Acceptance Criteria
- [x] `prune_schema_ok` validates `type` and `data` fields present
- [x] `allowed_tags` validates tags against `ALLOWED_TAGS` Bedrock constant
- [x] `report_min_fields` enforces `JESTER_REPORT_MIN_FIELDS` (R7)
- [x] `run_jester_suite` runs all latches and returns proofs dict

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_jester_latches.py`
- [x] Coverage target: 100%

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-140-007] Sentinel Latch Suite (AST)

**As a** kernel developer
**I want** AST-based latches to detect mutable global state and non-discretized floats
**So that** code purity constraints are enforced without runtime execution

#### Acceptance Criteria
- [x] `no_global_mutable` uses AST to detect `global` keywords in code strings
- [x] `floats_on_grid` uses AST to verify all float literals are on the specified grid
- [x] `run_sentinel_suite` runs all latches and returns proofs dict

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_sentinel_latches.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Multiple AST patterns tested (global assignments, global keyword, function-scoped)
  - [x] Grid boundary floats tested

#### Estimate
- Points: 2
- Complexity: Medium

---

### [STORY-140-008] ARE/Symmetry Latch Suite

**As a** kernel developer
**I want** latches for minimum specimen count and evidence requirements
**So that** symmetry proposals are backed by sufficient data

#### Acceptance Criteria
- [x] `min_specimens` validates specimen count against `MIN_SPECIMENS`
- [x] `evidence_required` validates presence of non-empty evidence list
- [x] `run_symmetry_suite` runs all latches and returns proofs dict

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_symmetry_latches.py`
- [x] Coverage target: 100%

#### Estimate
- Points: 2
- Complexity: Low

---

### [STORY-140-009] RouterMonad (Kleisli Composition)

**As a** kernel developer
**I want** a RouterMonad that wraps value + state + fuel + trace + errors
**So that** routing is composable via `bind` with fuel termination and context isolation

#### Acceptance Criteria
- [x] `RouterMonad.pure(value, state)` lifts value into the Monad
- [x] `RouterMonad.fail(error, state)` creates a failed Monad
- [x] `bind(arrow)` checks fuel, executes arrow, decrements fuel, appends trace
- [x] `bind` short-circuits on error state
- [x] `bind` produces `LoopExhausted` when fuel reaches zero
- [x] `lens_view` returns deep copies (R1)
- [x] `lens_set` returns a new Monad with deep-copied context (R1)
- [x] `__init_subclass__` raises TypeError (R3/R11)
- [x] Three Kleisli monad laws verified: left identity, right identity, associativity

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_lawsuite.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] All 3 monad laws tested with concrete arrows
  - [x] Error propagation through bind chain
  - [x] Fuel depletion produces LoopExhausted

#### Estimate
- Points: 5
- Complexity: High

---

### [STORY-140-010] KleisliRouter Engine

**As a** kernel developer
**I want** a KleisliRouter that manages a sealed arrow registry and orchestrates routing
**So that** requests are routed through validated, composable arrows with proofs

#### Acceptance Criteria
- [x] Sealed registry (MappingProxyType) — no runtime mutation
- [x] `route()` lifts request → binds arrow → runs latch suite → computes witness hash
- [x] Latch failures produce `ConstraintViolation` (hard stop)
- [x] Unknown task types produce `UnknownTaskError`
- [x] Witness hash is SHA3 of value + trace

#### Test Requirements
- [x] Test type: unit + integration
- [x] Test file: `tests/invariant/test_router.py`, `tests/invariant/test_router_integration.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Happy path with proofs verified
  - [x] Unknown task error verified
  - [x] Latch failure produces ConstraintViolation
  - [x] 4-arrow integration path (Monkey→Jester→Sentinel→ARE)

#### Estimate
- Points: 3
- Complexity: High

---

### [STORY-140-011] Temporal Monitor (LTL-lite)

**As a** kernel developer
**I want** a TemporalMonitor that checks traces against LTL-lite specs
**So that** execution ordering and liveness properties are verified post-route

#### Acceptance Criteria
- [x] `RESPONSE` spec: `Always(P ⇒ Eventually≤k (Q1 | Q2))`
- [x] `MONOTONIC` spec: `Always(field[t+1] < field[t])` for fuel
- [x] `REQUIRE_ENTRY` spec: anti-vacuity (R9 defense)
- [x] `check()` returns `TemporalVerdict` with per-spec verdicts
- [x] `to_errors()` converts failed verdicts to `TemporalViolation` errors

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_temporal_monitor.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Trigger at various positions in trace
  - [x] Boundary conditions (bound exactly met, bound+1)
  - [x] Empty trace fails REQUIRE_ENTRY
  - [x] Monotonic failure at specific index

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-140-012] Merkle DAG & Write-Ahead Witnesses

**As a** kernel developer
**I want** an append-only Merkle DAG with write-ahead witnesses
**So that** routing history is tamper-evident and zombie transactions are detectable

#### Acceptance Criteria
- [x] `WitnessNode` is frozen dataclass with `node_hash` computed over all fields
- [x] `MerkleDAG.commit()` appends nodes and clears matching pending
- [x] `verify_chain()` checks `node[N].post_hash == node[N+1].pre_hash` (R10)
- [x] `emit_pending()` creates write-ahead markers (R2)
- [x] `detect_zombies(timeout_s)` flags expired pending witnesses
- [x] `root_hash` is cumulative SHA3 of the full chain

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_witness.py`
- [x] Coverage target: 100%
- [x] Assertion quality criteria:
  - [x] Chain integrity verified after multiple commits
  - [x] Tamper detection (modified node breaks chain)
  - [x] Zombie detection with timeout
  - [x] Root hash changes with each commit

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-140-013] Physics Miner (Autoskill)

**As a** kernel developer
**I want** a PhysicsMiner that converts observations into Bedrock proposals
**So that** operational data can inform system physics through the Hard Fork process

#### Acceptance Criteria
- [x] `mine()` aggregates numeric observations via max, string observations via majority
- [x] `write()` produces `NAME.bedrock` files + `index.json` manifest
- [x] Proposals are NOT live — they require Hard Fork approval

#### Test Requirements
- [x] Test type: unit
- [x] Test file: `tests/invariant/test_physics_miner.py`
- [x] Coverage target: 100%

#### Estimate
- Points: 3
- Complexity: Low

---

## Risk Register

| Risk | Likelihood | Impact | Mitigation |
|------|-----------|--------|------------|
| Monad law violations | Low | Critical | `test_lawsuite.py` verifies all 3 laws with concrete arrows |
| Context mutation via shared ref | Medium | Critical | Deep-copy lenses (R1); tested in `test_router.py` |
| Vacuous temporal passes | Medium | High | `REQUIRE_ENTRY` specs (R9); tested in `test_temporal_monitor.py` |
| Witness chain tampering | Low | Critical | Full-path verification (R10); tested in `test_witness.py` |
| Zombie transactions | Medium | Medium | Write-ahead protocol (R2); tested in `test_witness.py` |
| Bedrock subclassing | Low | Critical | `__init_subclass__` block (R4); tested in `test_bedrock.py` |

---

## Definition of Done

- [x] All 13 stories implemented
- [x] 185/185 tests passing
- [x] 0 linter errors
- [x] Design document created
- [x] Source consolidated in `.anomalon/sprints/140/`
- [x] Committed to `sprint-140` branch
- [x] Pushed to remote
