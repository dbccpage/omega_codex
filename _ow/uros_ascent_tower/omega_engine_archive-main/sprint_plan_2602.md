# Sprint Plan — 2026-02 (Sprint 140 Materialization)

**Date:** 2026-02-10  
**Sprint Goal:** Materialize the Kleisli Router & Temporal Spine from design into runnable, tested code. Complete the press path: Monkey -> Jester -> Sentinel -> ARE with physics enforcement and proof-carrying witnesses.

---

## Epics

### Epic 1: Bedrock & Latch Core (NOW — Week 1)

Materialize the placeholder files into runnable Tier Perpendicular and Tier 0 code.

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E1-S1** Implement `bedrock.py` | `Bedrock(frozen=True)` with interning, SHA-3 identity. `GenesisLedger` with register/get/seal/hard_fork. `MAX_CONSTANTS` enforcement. | (1) `Bedrock.from_bytes(b"X")` returns same object on repeat call. (2) `Bedrock.from_str("Y")` encodes UTF-8. (3) `hash(b1) == hash(b2)` iff bytes identical. (4) Sealed ledger raises `RuntimeError` on register. (5) `hard_fork` clears and re-opens. (6) Registering > 256 constants raises `OverflowError`. (7) `__init_subclass__` raises `TypeError`. | M |
| **E1-S2** Implement `latch.py` | `Score` semiring with `max/min`. `Latch[A,M]` with `dimap`, `then`, `measure`. Built-ins: `size_le`, `equals`. | (1) `Score(0.5) \| Score(0.7) == Score(0.7)`. (2) `Score(0.5) & Score(0.7) == Score(0.5)`. (3) `Score.one() & Score.zero() == Score.zero()`. (4) `latch.dimap(l,r)` transforms input and output. (5) `latch.then(other, min)` composes two latches. (6) `size_le("MAX_SIZE", ledger)` reads constant and returns Score. | S |
| **E1-S3** Extend `bedrock_genesis.py` | Add Sentinel and ARE constants: `SENTINEL_NO_GLOBAL_MUTABLE`, `SENTINEL_FLOAT_GRID`, `MIN_SPECIMENS`, `EVIDENCE_REQUIRED`, `MONKEY_MIN_PATCHES`, `MAX_CONSTANTS`, `BEDROCK_ENCODING`. | (1) `bootstrap_genesis()` registers all 11 constants. (2) Ledger is sealed after registration. (3) All constants retrievable by name. | S |
| **E1-S4** Tests: LawSuite for Score and Latch | Prove semiring laws and profunctor laws. | (1) Score idempotent: `a \| a == a`. (2) Score associative: `(a \| b) \| c == a \| (b \| c)`. (3) Score identity: `a \| Score.zero() == a`. (4) Latch dimap composition: `l.dimap(f,g).dimap(h,k) == l.dimap(h.f, k.g)`. (5) Latch dimap identity: `l.dimap(id, id) == l`. | S |

### Epic 2: Kleisli Router (NOW — Week 1-2)

Implement the routing engine with fuel, immutable context, and latch gates.

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E2-S1** Implement `RouterMonad` | `@dataclass(frozen=True)` with value, context (MappingProxyType), telemetry (Tuple), fuel (int), trace (Tuple[str]), error (Optional). `bind()`, `map()`, `pure()`, `fail()`. `lens_view()`, `lens_set()` with deepcopy. `_generation` counter. `__init_subclass__` raises TypeError. | (1) `pure(x).bind(f) == f(x)` (left identity). (2) `m.bind(pure) == m` (right identity). (3) `m.bind(f).bind(g) == m.bind(lambda x: f(x).bind(g))` (associativity). (4) `bind` on error monad short-circuits. (5) `bind` decrements fuel. (6) `bind` at fuel=0 returns `LoopExhausted`. (7) `lens_set` returns new Monad with deepcopy. (8) Mutating extracted context value does NOT affect original. | L |
| **E2-S2** Implement `KleisliRouter` | Sealed registry (TaskType -> Arrow). `bootstrap()` factory. `route(request, context)` method: (a) lift to monad, (b) lookup arrow, (c) emit write-ahead witness, (d) bind arrow, (e) run latch suite, (f) run temporal monitor, (g) commit witness. | (1) `router.route({'task':'MONKEY'}, {})` returns result with `.ok`. (2) Unknown task returns error. (3) Latch failure returns `ConstraintViolation` with proofs dict. (4) Registry is immutable after bootstrap. (5) Write-ahead witness emitted before arrow. | L |
| **E2-S3** Tests: Monad Laws (LawSuite) | Prove left identity, right identity, associativity for RouterMonad. | Inputs: arbitrary values and arrows. Output: law equations hold. Must pass for at least 10 different arrow combinations. | M |
| **E2-S4** Tests: Router smoke (Monkey + Jester integration) | Port existing `test_router_monkey_jester.py` to use real implementations. | (1) Happy path passes. (2) Bad scope fails with MONKEY_LOCAL_ONLY=fail. (3) Bad tags fail with ALLOWED_TAGS=fail. | S |

### Epic 3: Sentinel & ARE Latches (NEXT — Week 2)

Implement the remaining press-path latches.

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E3-S1** Implement `sentinel_latches.py` | `no_global_mutable(code: str) -> Score`: AST parse, check for module-level `Assign`/`AugAssign` that isn't UPPER_CASE literal. `floats_on_grid(code: str, grid: float) -> Score`: scan float literals. `run_sentinel_suite(value, ledger)`. | (1) `no_global_mutable("x = []")` returns `Score.zero()`. (2) `no_global_mutable("PI = 3.14")` returns `Score.one()`. (3) `floats_on_grid("x = 0.002", 0.001)` returns `Score.one()`. (4) `floats_on_grid("x = 3.14159", 0.001)` returns `Score.zero()`. (5) Suite reads bedrock constants. | M |
| **E3-S2** Implement `symmetry_latches.py` | `min_specimens(proposal, min_n) -> Score`. `evidence_required(proposal) -> Score`. `run_symmetry_suite(value, ledger)`. | (1) `min_specimens({'specimen_count':3}, 3)` returns `Score.one()`. (2) `min_specimens({'specimen_count':2}, 3)` returns `Score.zero()`. (3) `evidence_required({'evidence':['x']})` returns `Score.one()`. (4) `evidence_required({'evidence':[]})` returns `Score.zero()`. | S |
| **E3-S3** Router integration for Sentinel + ARE | Register Sentinel and ARE task types in Router. Wire latch suites into post-arrow validation. | (1) `route({'task':'SENTINEL'}, {})` triggers sentinel latches. (2) `route({'task':'ARE'}, {})` triggers symmetry latches. (3) Failure produces `ConstraintViolation` with proofs. | M |
| **E3-S4** Tests for Sentinel and ARE | Unit tests for each latch. Router smoke tests. | All AC from E3-S1 through E3-S3 verified. | S |

### Epic 4: Temporal Monitor (NEXT — Week 2-3)

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E4-S1** Implement `temporal_monitor.py` | `TemporalMonitor` class. Loads specs from `.anompolicy` or programmatic registration. `check(trace: Tuple[str]) -> TemporalVerdict`. Supports `Always(P => Eventually<=k Q)` and `Always(fuel[t+1] < fuel[t])`. Anti-vacuous-truth: rejects traces that never enter a monitored state. | (1) Trace `['ARE','COMMIT']` passes `Always(ARE => Eventually<=2 (Commit\|Abort))`. (2) Trace `['ARE','X','Y','Z']` fails (exceeded 2). (3) Trace `['MONKEY','JESTER']` passes vacuity check (not about ARE). (4) Trace with no ARE at all: if `TEMPORAL_REQUIRE_ENTRY=true`, fails vacuity for ARE-specific monitors. (5) Fuel monotonic: `[10,9,8]` passes; `[10,9,10]` fails. | L |
| **E4-S2** Policy DSL loader | Parse `.anompolicy` files into TemporalMonitor specs. Format: `Always(PRED => Eventually<=K (ALT1 \| ALT2))`. | (1) Parses the canonical rules in `policy_bridge.anompolicy`. (2) Invalid syntax raises `PolicySyntaxError`. | M |
| **E4-S3** Tests: Temporal contracts | Unit tests for each temporal spec. Edge cases: empty trace, single-element trace, boundary-k trace. | At least 5 test cases per spec (pass, fail, boundary, empty, vacuous). | M |

### Epic 5: Witness & Merkle DAG (LATER — Week 3)

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E5-S1** Implement `witness.py` | `WitnessNode(frozen=True)`: step_id, pre_hash, post_hash, proofs, fuel_consumed, timestamp. `MerkleDAG`: append(node), verify_chain(), root_hash(). Write-ahead: `emit_pending(monad)`, `commit(monad)`, `detect_zombies(timeout_s)`. | (1) Two consecutive nodes: `n1.post_hash == n2.pre_hash`. (2) Tampered node breaks `verify_chain()`. (3) Pending without commit within timeout -> zombie. (4) Proofs dict is included in node hash. | L |
| **E5-S2** Router Witness integration | Wire witness emission into `KleisliRouter.route()`. | (1) Every route call produces at least one WitnessNode. (2) Write-ahead fires before arrow. (3) Commit fires after success. (4) Proofs dict from latches embedded in node. | M |
| **E5-S3** Tests: Witness chain | Verify chain invariant. Tamper test. Zombie detection test. | (1) 5-step chain verifies. (2) Flip one byte in step 3 -> chain breaks at step 3. (3) Pending + no commit + timeout -> zombie list includes pending. | M |

### Epic 6: PhysicsMiner & SDLC Path (LATER — Week 3-4)

| Story | Description | AC / DoD | Size |
|---|---|---|---|
| **E6-S1** Implement `physics_miner.py` | `Observation(key, value)`, `MinedConstant(name, raw)`, `PhysicsMiner`. Mine observations into proposals. Write to `physics/proposals/`. | (1) Numeric observations -> max. (2) String observations -> majority. (3) Output files are valid bedrock byte strings. (4) Index.json is valid JSON. | M |
| **E6-S2** Governance workflow | Proposals require human/council approval before Hard Fork. `GenesisLedger.hard_fork(epoch)` + re-register from approved proposals. | (1) Proposals dir populated. (2) Approved proposals registered on fork. (3) Rejected proposals ignored. | M |

---

## Risk Register

| ID | Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|---|
| RK-1 | `bedrock.py` placeholder implies no import resolution; Monkey/Jester tests will fail until core is materialized | **High** | **High** | Prioritize E1-S1 as day-1 deliverable; tests currently rely on relative imports to non-existent modules |
| RK-2 | `MappingProxyType` shallow immutability allows context smuggling (Red R1) | **Medium** | **High** | E2-S1 must implement deepcopy lenses; add specific smuggling tests |
| RK-3 | Temporal monitor vacuous truth allows bypass (Red R9) | **Medium** | **Medium** | E4-S1 anti-vacuity clause; bedrock constant `TEMPORAL_REQUIRE_ENTRY` |
| RK-4 | No `src/anomalon/` package structure in working tree | **High** | **Medium** | Sprint starts with package creation (`__init__.py` files, directory structure) |
| RK-5 | Tests import `src.anomalon.*` which doesn't exist yet | **High** | **High** | Create package structure first; adjust imports if needed |
| RK-6 | PhysicsMiner f-string in inline code violates `[DB-URI]` rule | **Low** | **Low** | Use proper string formatting in implementation |
| RK-7 | Empty patch list vacuous pass (Red R12) | **Medium** | **Medium** | Add `MONKEY_MIN_PATCHES=1` constant and enforce in latch |
| RK-8 | No CI pipeline for latch/router tests | **Medium** | **Medium** | Add GitHub Actions workflow in Epic 6 |

---

## Dependency Graph

```mermaid
graph LR
    E1S1["E1-S1: bedrock.py"] --> E1S2["E1-S2: latch.py"]
    E1S1 --> E1S3["E1-S3: genesis ext"]
    E1S2 --> E1S4["E1-S4: LawSuite"]
    
    E1S1 --> E2S1["E2-S1: RouterMonad"]
    E1S2 --> E2S1
    E2S1 --> E2S2["E2-S2: KleisliRouter"]
    E2S1 --> E2S3["E2-S3: Monad Laws"]
    E2S2 --> E2S4["E2-S4: Router smoke"]
    
    E1S2 --> E3S1["E3-S1: Sentinel latches"]
    E1S2 --> E3S2["E3-S2: Symmetry latches"]
    E2S2 --> E3S3["E3-S3: Router integration"]
    E3S1 & E3S2 --> E3S3
    E3S3 --> E3S4["E3-S4: Tests"]
    
    E2S2 --> E4S1["E4-S1: TemporalMonitor"]
    E4S1 --> E4S2["E4-S2: Policy DSL"]
    E4S1 --> E4S3["E4-S3: Temporal tests"]
    
    E2S2 --> E5S1["E5-S1: Witness/Merkle"]
    E5S1 --> E5S2["E5-S2: Router witness"]
    E5S1 --> E5S3["E5-S3: Witness tests"]
    
    E5S1 --> E6S1["E6-S1: PhysicsMiner"]
    E6S1 --> E6S2["E6-S2: Governance"]
```

---

## Timeline (Now / Next / Later)

### NOW (Week 1: Feb 10-14)
- **E1-S1** Implement bedrock.py (CRITICAL PATH)
- **E1-S2** Implement latch.py
- **E1-S3** Extend bedrock_genesis.py
- **E1-S4** LawSuite for Score and Latch
- **E2-S1** Implement RouterMonad
- Create `src/anomalon/` package structure

### NEXT (Week 2: Feb 17-21)
- **E2-S2** Implement KleisliRouter
- **E2-S3** Monad Laws tests
- **E2-S4** Router smoke tests
- **E3-S1** Sentinel latches
- **E3-S2** Symmetry latches
- **E3-S3** Router integration (Sentinel + ARE)
- **E3-S4** Sentinel/ARE tests

### LATER (Week 3-4: Feb 24 - Mar 6)
- **E4-S1** TemporalMonitor
- **E4-S2** Policy DSL loader
- **E4-S3** Temporal tests
- **E5-S1** Witness/MerkleDAG
- **E5-S2** Router witness integration
- **E5-S3** Witness chain tests
- **E6-S1** PhysicsMiner implementation
- **E6-S2** Governance workflow

---

## Demo Plan

### Seeded Run: Monkey -> Jester -> Sentinel -> ARE (End-to-End)

**Goal:** Demonstrate the full press path with one seeded example, producing visible witness proofs at each stage.

**Setup:**
```python
# 1. Bootstrap genesis with all constants
ledger = bootstrap_genesis()  # 11 constants, sealed

# 2. Create router with all arrows
router = KleisliRouter.bootstrap(
    default_fuel=64,
    log_budget=16_384,
    routes={
        'MONKEY': monkey_arrow,      # produces 3 local patches
        'JESTER': jester_arrow,      # produces {report, tags}
        'SENTINEL': sentinel_arrow,  # produces {code: "clean code"}
        'ARE': are_arrow,            # produces {specimen_count:3, evidence:["x"]}
    },
    monitors=[are_temporal_spec, monkey_jester_spec],
    merkle=MerkleDAG(),
)
```

**Execution:**
```python
# 3. Route each stage
for task in ['MONKEY', 'JESTER', 'SENTINEL', 'ARE']:
    result = router.route({'task': task}, context={})
    assert result.ok, f"{task} failed: {result.state.errors}"
    print(f"{task}: proofs={result.witness.proofs}, hash={result.witness.post_hash[:16]}")
```

**Expected Output:**
```
MONKEY:   proofs={MONKEY_LOCAL_ONLY:pass, MONKEY_PATCH_COUNT:pass, LAMBDA_RANGE:pass, MONKEY_MIN_PATCHES:pass}  hash=a3f7...
JESTER:   proofs={JESTER_SCHEMA:pass, ALLOWED_TAGS:pass}  hash=8b2c...
SENTINEL: proofs={SENTINEL_NO_GLOBAL_MUTABLE:pass, SENTINEL_FLOAT_GRID:pass}  hash=d1e9...
ARE:      proofs={MIN_SPECIMENS:pass, EVIDENCE_REQUIRED:pass}  hash=f4a0...
```

**Verification:**
```python
# 4. Verify Merkle chain
assert router.merkle.verify_chain()  # All pre/post hashes chain

# 5. Verify temporal contracts
assert router.monitor.all_satisfied()  # No temporal violations

# 6. Print witness proofs for audit
for node in router.merkle.nodes:
    print(f"Step {node.step_id}: pre={node.pre_hash[:8]} post={node.post_hash[:8]} proofs={node.proofs}")
```

**Failure Demo:**
```python
# 7. Inject a bad Monkey arrow (global scope)
bad_router = KleisliRouter.bootstrap(
    default_fuel=64, log_budget=16_384,
    routes={'MONKEY': bad_monkey_arrow},  # scope='global'
)
result = bad_router.route({'task': 'MONKEY'}, context={})
assert not result.ok
assert 'MONKEY_LOCAL_ONLY=fail' in str(result.state.errors)
```

**Proofs to Capture:**
1. Screenshot of all-pass output with hashes
2. Merkle chain verification output
3. Temporal monitor satisfaction output
4. Failure case with specific constraint violation identified
5. Witness node dump showing proofs dict embedding
