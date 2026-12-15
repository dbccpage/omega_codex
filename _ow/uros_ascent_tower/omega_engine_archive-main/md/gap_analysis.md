# Gap Analysis — Sprint 140 Invariant Kernel

**Date:** 2026-02-10  
**Scope:** All files in `.anomalon/sprints/140/`, cross-referenced with `anomalon_kernel/` and `tests/`.

---

## 1. Test Gaps

### 1.1 Placeholder Tests (No Implementation)

| Test File | Expected Coverage | Current State | Priority |
|---|---|---|---|
| `test_router.py` | KleisliRouter unit tests (registry seal, unknown task, fuel exhaustion) | **PLACEHOLDER** (1 line comment) | **P0** — Router is critical path |
| `test_lawsuite.py` | Monad laws: left identity, right identity, associativity | **PLACEHOLDER** (1 line comment) | **P0** — Mathematical correctness proof |
| `test_temporal_monitor.py` | All 6 temporal contracts + anti-vacuity | **PLACEHOLDER** (1 line comment) | **P1** — Temporal evasion risk |
| `test_witness.py` | Chain continuity, tamper detection, zombie detection | **PLACEHOLDER** (1 line comment) | **P1** — Proof integrity |

### 1.2 Missing Test Files (Not Even Placeholders)

| Test File Needed | Coverage Target | Priority |
|---|---|---|
| `test_sentinel_latches.py` | `no_global_mutable`, `floats_on_grid`, `run_sentinel_suite` | **P1** — Described in design_doc_0003.md but no file exists |
| `test_symmetry_latches.py` | `min_specimens`, `evidence_required`, `run_symmetry_suite` | **P1** — Same |
| `test_router_sentinel.py` | Router integration with Sentinel arrow | **P1** |
| `test_router_are.py` | Router integration with ARE/Symmetry arrow | **P1** |
| `test_bedrock.py` | Bedrock interning, SHA-3 identity, frozen enforcement, subclass prevention | **P0** — Core Tier Perpendicular |
| `test_latch.py` | Score semiring laws, Latch dimap/compose, built-ins | **P0** — Core Tier 0 |
| `test_genesis_ledger.py` | Seal behavior, hard fork, MAX_CONSTANTS overflow, duplicate registration | **P0** |
| `test_physics_miner.py` | Observation mining, proposal writing, index generation | **P2** |
| `test_policy_loader.py` | `.anompolicy` parsing, syntax errors, round-trip | **P2** |

### 1.3 Existing Tests with Gaps

| Test File | What's Tested | What's Missing |
|---|---|---|
| `test_monkey_latches.py` | Happy path + full suite | **Boundary cases**: `lambda_id=0` (below range), `lambda_id=421` (above range), empty patches list (vacuous pass R12), non-dict elements, missing keys |
| `test_jester_latches.py` | Happy path + full suite | **Schema edge cases**: missing `report` key, `tags` as non-list, extra unknown keys, empty `report` dict, content-depth check (R7) |
| `test_router_monkey_jester.py` | Happy + one failure | **Missing**: fuel exhaustion, context immutability, trace recording, telemetry emission, unknown task type, concurrent routing |

### 1.4 Tests in `tests/` (Working Tree) Relevant to Sprint 140

These existing tests in the main `tests/` directory may need Sprint 140 integration:

| Existing Test | Relevance | Action Needed |
|---|---|---|
| `tests/test_atomic_committer.py` | Commit path; may need witness integration | Review for Merkle root storage |
| `tests/test_diamond_press.py` | Press path; CRYSTALLIZE is a router arrow | Register as `TaskType.CRYSTALLIZE` |
| `tests/test_invariant_semiring.py` | Score semiring predecessor | Verify compatibility with `latch.Score` |
| `tests/test_event_spine.py` | Merkle root storage | Verify witness emission reaches spine |
| `tests/test_hardened_gates.py` | Gate enforcement pattern | Ensure latch gates align |
| `tests/test_commit_gates.py` | Commit gating | May overlap with ARE commit gate |

---

## 2. Monitoring Gaps

| Gap | Current State | Required State | Affected Component |
|---|---|---|---|
| **No Zombie detection** | No write-ahead witness pattern implemented | Pending witnesses with timeout alerts | `witness.py`, `kleisli_router.py` |
| **No Temporal Monitor telemetry** | Placeholder only | Monitor verdicts emitted as structured log events (`workflow_temporal_check`) | `temporal_monitor.py` |
| **No Latch telemetry** | Proofs dict exists but not emitted | Each latch verdict emitted as `constraint_evaluated` event with `constraint_name`, `score`, `task_type` | `*_latches.py`, router |
| **No Fuel consumption metrics** | Not tracked | Per-route fuel consumption, routes-to-exhaustion ratio | `kleisli_router.py` |
| **No Merkle DAG health** | No DAG exists | Chain integrity check on startup; orphan detection; size metrics | `witness.py` |
| **No Genesis Ledger audit** | Ledger sealed but no audit trail | Log `genesis_sealed` event with constant count and epoch; log `hard_fork` event | `bedrock_genesis.py` |
| **No Router registry audit** | Registry sealed but silent | Log `registry_sealed` event with registered task types | `kleisli_router.py` |

---

## 3. Missing Bedrock Constants

Constants referenced in design docs but NOT registered in `bedrock_genesis.py`:

| Constant | Proposed Value | Source | Needed By |
|---|---|---|---|
| `SENTINEL_NO_GLOBAL_MUTABLE` | `true` | design_doc_0003.md | sentinel_latches.py |
| `SENTINEL_FLOAT_GRID` | `0.001` | design_doc_0003.md | sentinel_latches.py |
| `MIN_SPECIMENS` | `3` | design_doc_0003.md | symmetry_latches.py |
| `EVIDENCE_REQUIRED` | `true` | design_doc_0003.md | symmetry_latches.py |
| `MONKEY_MIN_PATCHES` | `1` | Red team R12 finding | monkey_latches.py |
| `MAX_CONSTANTS` | `256` | Blue team R6 defense | bedrock.GenesisLedger |
| `BEDROCK_ENCODING` | `utf-8` | Blue team R5 defense | bedrock.Bedrock |
| `TEMPORAL_REQUIRE_ENTRY` | `true` | Blue team R9 defense | temporal_monitor.py |
| `ZOMBIE_TIMEOUT_S` | `30` | Blue team R2 defense | witness.py |
| `MAX_FUEL` | `100` | sprint_140_design_0001.md | kleisli_router.py |
| `FUEL_DELTA` | `1` | design spec | kleisli_router.py |
| `CONTEXT_FREEZE` | `deep` | Blue team R1 defense | kleisli_router.py |
| `JESTER_REPORT_MIN_FIELDS` | `1` | Blue team R7 defense | jester_latches.py |

---

## 4. Missing Source Files

| File | Described In | Contains | Priority |
|---|---|---|---|
| `sentinel_latches.py` | design_doc_0003.md (full spec) | `no_global_mutable`, `floats_on_grid`, `run_sentinel_suite` | **P1** |
| `symmetry_latches.py` | design_doc_0003.md (full spec) | `min_specimens`, `evidence_required`, `run_symmetry_suite` | **P1** |

---

## 5. Package Structure Gap

The Sprint 140 files reference `src.anomalon.*` imports but the working tree has **no `src/anomalon/` directory**. The production code lives in `anomalon_kernel/`.

**Decision needed:** Either:
- (A) Create `src/anomalon/` package to match design imports
- (B) Place Sprint 140 code inside `anomalon_kernel/` with adjusted imports
- (C) Keep Sprint 140 code in `.anomalon/sprints/140/` as a prototype, then migrate

**Recommendation:** Option (B) — place under `anomalon_kernel/invariant/` to align with the existing kernel structure, avoiding a parallel package hierarchy. Adjust test imports accordingly.

Proposed layout:
```
anomalon_kernel/
  invariant/
    __init__.py
    bedrock.py
    latch.py
    kleisli_router.py
    temporal_monitor.py
    witness.py
    physics_miner.py
    bedrock_genesis.py
    latches/
      __init__.py
      monkey_latches.py
      jester_latches.py
      sentinel_latches.py
      symmetry_latches.py
tests/
  invariant/
    __init__.py
    test_bedrock.py
    test_latch.py
    test_lawsuite.py
    test_router.py
    test_temporal_monitor.py
    test_witness.py
    test_monkey_latches.py
    test_jester_latches.py
    test_sentinel_latches.py
    test_symmetry_latches.py
    test_router_monkey_jester.py
    test_router_sentinel.py
    test_router_are.py
    test_physics_miner.py
```

---

## 6. CI/CD Hooks Needed

| Hook | Trigger | Action | Status |
|---|---|---|---|
| **Invariant test suite** | PR to main | `pytest tests/invariant/ -v --tb=short` | **NOT CONFIGURED** |
| **LawSuite (monad laws)** | PR to main | `pytest tests/invariant/test_lawsuite.py -v` | **NOT CONFIGURED** |
| **Latch regression** | PR touching `anomalon_kernel/invariant/latches/` | Run all latch tests | **NOT CONFIGURED** |
| **Bedrock integrity** | PR touching `bedrock_genesis.py` | Verify all constants are registered and sealed | **NOT CONFIGURED** |
| **Policy syntax check** | PR touching `*.anompolicy` | Parse and validate syntax | **NOT CONFIGURED** |
| **Temporal contract check** | PR touching `temporal_monitor.py` or `*.anompolicy` | Run temporal tests | **NOT CONFIGURED** |
| **Witness chain verification** | Nightly | Full chain `verify_chain()` on stored DAG | **NOT CONFIGURED** |
| **Type checking** | PR to main | `mypy anomalon_kernel/invariant/` | **NOT CONFIGURED** |
| **Coverage gate** | PR to main | `pytest --cov=anomalon_kernel/invariant/ --cov-fail-under=90` | **NOT CONFIGURED** |

### Proposed GitHub Actions Workflow

```yaml
# .github/workflows/invariant-tests.yml
name: Invariant Kernel Tests
on:
  pull_request:
    paths:
      - 'anomalon_kernel/invariant/**'
      - 'tests/invariant/**'
      - '*.anompolicy'
jobs:
  test:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-python@v5
        with:
          python-version: '3.12'
      - run: pip install pytest mypy
      - run: pytest tests/invariant/ -v --tb=short
      - run: mypy anomalon_kernel/invariant/ --strict
```

---

## 7. Design Doc Gaps

| Gap | Description | Action |
|---|---|---|
| **No formal spec for RouterMonad** | `bind` signature exists but no formal law proofs or property-based test spec | Write property-based test spec using Hypothesis |
| **No error taxonomy** | `RouterError`, `ConstraintViolation`, `LoopExhausted`, `TemporalViolation` referenced but not defined | Define error hierarchy in `errors.py` |
| **No MerkleDAG spec** | Witness shape described but DAG operations (append, verify, root) not specified | Add to consolidated_concept or separate spec |
| **No migration guide from Sprint 139** | How to move from existing diamond_press/atomic_committer to new Router | Add to change_log.md |
| **No performance requirements** | Latch execution time, Merkle commit latency, max chain length not specified | Define SLOs for Tier 0 operations |

---

## 8. Summary: Gap Severity Matrix

| Category | P0 (Blocks Sprint) | P1 (Blocks Demo) | P2 (Nice to Have) |
|---|---|---|---|
| **Tests** | 5 (bedrock, latch, genesis, router, lawsuite) | 6 (sentinel, symmetry, router integrations, temporal, witness) | 2 (physics_miner, policy_loader) |
| **Source** | 4 (bedrock.py, latch.py, kleisli_router.py, package structure) | 2 (sentinel_latches.py, symmetry_latches.py) | 2 (temporal_monitor.py, witness.py) |
| **Constants** | 2 (MAX_FUEL, FUEL_DELTA) | 4 (Sentinel + ARE) | 7 (hardening constants) |
| **CI** | 1 (invariant test suite) | 1 (coverage gate) | 4 (nightly checks, type checking) |
| **Monitoring** | 0 | 2 (latch telemetry, temporal telemetry) | 4 (zombie, fuel, DAG health, audit) |
