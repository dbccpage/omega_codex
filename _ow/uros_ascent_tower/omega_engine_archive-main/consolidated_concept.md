# Anomalon Invariant Kernel — Consolidated Concept

**Date:** 2026-02-10  
**Sprint:** 140 (Kleisli Router & Temporal Spine)  
**Predecessor:** 139.1 (Bedrock / Latch / Physics Miner)  
**Method:** Green/Red/Blue Opponent Processing (depth=full, red_team_intensity=high)

---

## Executive Summary

The Anomalon Invariant Kernel replaces prompt-based agent constraints with **physics-first enforcement**. The system is a layered composition:

1. **Tier Perpendicular (Bedrock)** — Immutable byte constants, SHA-3 addressed, sealed at genesis. Changes require a Hard Fork.
2. **Tier 0 (Latches)** — Deterministic, pure-function validators that read Bedrock constants and produce `Score` values in an idempotent semiring `[max, min]`. No LLM in the decision path.
3. **Tier 1 (Kleisli Router)** — A Traced Monoidal Category routing requests through Kleisli Arrows (`A -> RouterMonad[B]`), with fuel-bounded execution, immutable context (profunctor lenses), and sealed registries.
4. **Tier 2 (Temporal Monitors)** — LTL-lite automata validating execution traces post-route: e.g., `Always(ARE => Eventually<=2 (Commit | Abort))`.
5. **Tier 3 (Witness/Merkle)** — SHA-3 pre/post hashes per step, committed to a Merkle DAG. Proofs dict embedded in each witness node. Write-ahead witnesses detect zombie transactions.

The press path is **Monkey -> Jester -> Sentinel -> ARE/Symmetry**, each gated by Tier 0 latches reading Tier Perpendicular constants. Failures are hard stops, not suggestions. Every step produces a proof-carrying witness.

**Current state:** Design is complete. Monkey + Jester latches and genesis bootstrap are implemented and tested. Bedrock, Latch, Router, Monitor, and Witness core modules exist as **placeholders only**. Sentinel and ARE/Symmetry latches are specified in design docs but have no source files.

---

## System Diagram

```mermaid
graph TB
    subgraph "Tier Perpendicular — Bedrock (Genesis-Sealed Bytes)"
        BC_MK["MONKEY_LOCAL_ONLY=true"]
        BC_MP["MONKEY_PATCH_COUNT=3"]
        BC_LR["LAMBDA_RANGE=1..420"]
        BC_AT["ALLOWED_TAGS=branch,attack,stabilizer"]
        BC_SN["SENTINEL_NO_GLOBAL_MUTABLE=true<br/>(proposed)"]
        BC_SF["SENTINEL_FLOAT_GRID=0.001<br/>(proposed)"]
        BC_MS["MIN_SPECIMENS=3<br/>(proposed)"]
        BC_ER["EVIDENCE_REQUIRED=true<br/>(proposed)"]
    end

    subgraph "Tier 0 — Latches (Deterministic Enforcers)"
        L_MK["Monkey Latches<br/>local_only | exact_patch_count | lambda_allowlist"]
        L_JE["Jester Latches<br/>prune_schema_ok | allowed_tags"]
        L_SN["Sentinel Latches<br/>no_global_mutable | floats_on_grid<br/>(NOT YET IMPLEMENTED)"]
        L_SY["Symmetry Latches<br/>min_specimens | evidence_required<br/>(NOT YET IMPLEMENTED)"]
    end

    subgraph "Tier 1 — Kleisli Router (Traced Monoidal Category)"
        RM["RouterMonad&lt;T&gt;<br/>value | context | telemetry | fuel | trace | error"]
        RR["Registry (sealed)<br/>TaskType -> Arrow"]
        BIND["bind (>>=)<br/>fuel decrement | trace append | error propagation"]
        LENS["Profunctor Lenses<br/>ctx_lens | header_lens | security_lens"]
    end

    subgraph "Tier 2 — Temporal Monitors (LTL-lite Automata)"
        TM_ARE["Always(ARE => Eventually&lt;=2 (Commit|Abort))"]
        TM_MJ["Monkey => Eventually&lt;=1 Jester<br/>(proposed)"]
        TM_AL["Always(Auth => Eventually Log)<br/>(proposed)"]
    end

    subgraph "Tier 3 — Witness / Merkle DAG"
        WA["Write-Ahead Witness<br/>(zombie defense)"]
        WN["Witness Node<br/>{pre_hash, post_hash, proofs_dict}"]
        MD["Merkle DAG<br/>inclusion paths | audit trail"]
    end

    subgraph "Press Path (Dataflow)"
        REQ([Request]) --> MK_ARROW["Monkey Arrow"]
        MK_ARROW --> JE_ARROW["Jester Arrow"]
        JE_ARROW --> SN_ARROW["Sentinel Arrow"]
        SN_ARROW --> ARE_ARROW["ARE/Symmetry Arrow"]
        ARE_ARROW --> COMMIT([Commit / Abort])
    end

    BC_MK & BC_MP & BC_LR --> L_MK
    BC_AT --> L_JE
    BC_SN & BC_SF --> L_SN
    BC_MS & BC_ER --> L_SY

    L_MK --> |gate| MK_ARROW
    L_JE --> |gate| JE_ARROW
    L_SN --> |gate| SN_ARROW
    L_SY --> |gate| ARE_ARROW

    MK_ARROW & JE_ARROW & SN_ARROW & ARE_ARROW --> BIND
    BIND --> TM_ARE & TM_MJ
    BIND --> WA --> WN --> MD
```

---

## Inventory Table

| File (relative to `.anomalon/sprints/140/`) | Component | Tier | Role | Status | Dependencies |
|---|---|---|---|---|---|
| `bedrock.py` | Bedrock, GenesisLedger | Perpendicular | 0-simplex byte constant + sealed registry | **PLACEHOLDER** | hashlib, time |
| `bedrock_genesis.py` | Genesis Bootstrap | Perpendicular | Registers 4 constants, seals ledger | **IMPLEMENTED** | bedrock.py |
| `latch.py` | Score, Latch, builtins | 0 | Profunctor measurement + semiring | **PLACEHOLDER** | bedrock.py |
| `monkey_latches.py` | Monkey Latches | 0 | local_only, exact_patch_count, lambda_allowlist | **IMPLEMENTED** | latch.Score, bedrock.GenesisLedger |
| `jester_latches.py` | Jester Latches | 0 | prune_schema_ok, allowed_tags | **IMPLEMENTED** | latch.Score, bedrock.GenesisLedger |
| `kleisli_router.py` | KleisliRouter, RouterMonad | 1 | Traced monoidal category; bind, registry, routing | **PLACEHOLDER** | bedrock, latch, temporal_monitor, witness |
| `temporal_monitor.py` | TemporalMonitor | 2 | LTL-lite trace validator | **PLACEHOLDER** | — |
| `witness.py` | Witness, MerkleDAG | 3 | SHA-3 pre/post hashing, DAG commit | **PLACEHOLDER** | hashlib |
| `physics_miner.py` | PhysicsMiner | Support | Observation -> MinedConstant proposals | **PLACEHOLDER** | pathlib, json |
| `test_monkey_latches.py` | Test | — | Unit: Monkey latches + suite | **IMPLEMENTED** | monkey_latches, bedrock_genesis |
| `test_jester_latches.py` | Test | — | Unit: Jester latches + suite | **IMPLEMENTED** | jester_latches, bedrock_genesis |
| `test_router_monkey_jester.py` | Test | — | Smoke: Router happy/sad paths | **IMPLEMENTED** | kleisli_router |
| `test_router.py` | Test | — | Router unit tests | **PLACEHOLDER** | kleisli_router |
| `test_lawsuite.py` | Test | — | Monad laws (identity, associativity) | **PLACEHOLDER** | kleisli_router |
| `test_temporal_monitor.py` | Test | — | Temporal contract violations | **PLACEHOLDER** | temporal_monitor |
| `test_witness.py` | Test | — | Witness chain continuity | **PLACEHOLDER** | witness |

### Bedrock Constants Registered at Genesis

| Name | Raw Bytes | Parsed Value | Read By |
|---|---|---|---|
| `MONKEY_LOCAL_ONLY` | `b"MONKEY_LOCAL_ONLY=true"` | `true` | `monkey_latches.run_monkey_suite` |
| `MONKEY_PATCH_COUNT` | `b"MONKEY_PATCH_COUNT=3"` | `3` | `monkey_latches.run_monkey_suite` |
| `LAMBDA_RANGE` | `b"LAMBDA_RANGE=1..420"` | `(1, 420)` | `monkey_latches.run_monkey_suite` |
| `ALLOWED_TAGS` | `b"ALLOWED_TAGS=branch,attack,stabilizer"` | `['branch','attack','stabilizer']` | `jester_latches.run_jester_suite` |

### Constants Proposed (in design docs, not yet registered)

| Name | Proposed Value | Read By | Source Doc |
|---|---|---|---|
| `SENTINEL_NO_GLOBAL_MUTABLE` | `true` | sentinel_latches (unimplemented) | design_doc_0003.md |
| `SENTINEL_FLOAT_GRID` | `0.001` | sentinel_latches (unimplemented) | design_doc_0003.md |
| `MIN_SPECIMENS` | `3` | symmetry_latches (unimplemented) | design_doc_0003.md |
| `EVIDENCE_REQUIRED` | `true` | symmetry_latches (unimplemented) | design_doc_0003.md |

---

## Constraint -> Latch Matrix

| Constraint (Bedrock) | Enforcing Latch | Input Shape | Pass Condition | Fail Action | Physics? |
|---|---|---|---|---|---|
| `MONKEY_LOCAL_ONLY=true` | `local_only(patches)` | `List[Dict]` with `scope` key | All `scope == "local"` | `Score.zero()` -> `ConstraintViolation` | **YES (code)** |
| `MONKEY_PATCH_COUNT=3` | `exact_patch_count(patches, k)` | `List[Dict]`, int k | `len(patches) == k` | `Score.zero()` -> `ConstraintViolation` | **YES (code)** |
| `LAMBDA_RANGE=1..420` | `lambda_allowlist(patches, lo, hi)` | `List[Dict]` with `lambda_id` | All `lo <= lambda_id <= hi` | `Score.zero()` -> `ConstraintViolation` | **YES (code)** |
| `ALLOWED_TAGS=branch,attack,stabilizer` | `allowed_tags(obj, allowed)` | `Dict` with `tags` list | All tags in allowed set | `Score.zero()` -> `ConstraintViolation` | **YES (code)** |
| Jester schema | `prune_schema_ok(obj)` | `Dict` | Has `report:dict` and `tags:list` | `Score.zero()` -> `ConstraintViolation` | **YES (code, no bedrock constant)** |
| `SENTINEL_NO_GLOBAL_MUTABLE` | `no_global_mutable(code)` | `str` (Python source) | No module-level mutable state (AST check) | Hard stop | **TEXT ONLY (design doc)** |
| `SENTINEL_FLOAT_GRID=0.001` | `floats_on_grid(code, grid)` | `str`, float grid | All float literals on grid | Hard stop | **TEXT ONLY (design doc)** |
| `MIN_SPECIMENS=3` | `min_specimens(proposal, min_n)` | `Dict` with `specimen_count` | `specimen_count >= min_n` | Hard stop | **TEXT ONLY (design doc)** |
| `EVIDENCE_REQUIRED=true` | `evidence_required(proposal)` | `Dict` with `evidence` list | `len(evidence) > 0` | Hard stop | **TEXT ONLY (design doc)** |
| Fuel termination | Router `bind()` | RouterMonad | `fuel > 0` before each step | `LoopExhausted` | **TEXT ONLY (placeholder)** |
| Context immutability | `MappingProxyType` + deepcopy lenses | RouterMonad.context | No mutation of nested objects | `TypeError` or fail-to-persist | **TEXT ONLY (placeholder)** |
| Witness chain continuity | Merkle DAG commit | Witness nodes | `pre_hash[N] == post_hash[N-1]` | Chain break detected | **TEXT ONLY (placeholder)** |
| Temporal: ARE => Commit/Abort | TemporalMonitor | Trace | Within 2 steps | `TemporalViolation` | **TEXT ONLY (placeholder)** |

---

## Temporal Contracts

These are the LTL-lite specifications the `TemporalMonitor` must enforce over execution traces.

### T1: ARE Research Bounded Liveness
```
Always( ARE => Eventually<=2 (Commit | Abort) )
```
**Meaning:** Every ARE (Anomalon Research Engine) invocation must resolve to a Commit or Abort within 2 subsequent transitions. Prevents infinite auditing loops.

### T2: Monkey-Jester Sequencing
```
Monkey => Eventually<=1 Jester
```
**Meaning:** After a Monkey arrow executes, the Jester arrow must execute within the next step. Prevents unreviewed monkey patches from reaching later stages.

### T3: Auth-Log Integrity
```
Always( Auth => Eventually Log )
```
**Meaning:** Every authentication event must eventually produce a log entry. The Blue team's "Write-Ahead Witness" defends against zombie transactions where the process dies between auth and log.

### T4: Fuel Monotonic Decrease
```
Always( fuel[t+1] < fuel[t] )
```
**Meaning:** Fuel must strictly decrease at every step. No Arrow may reset or inflate fuel. Enforced by the `_generation` counter on the Monad.

---

## Witness / Merkle Inclusion

### Witness Node Shape
```python
@dataclass(frozen=True)
class WitnessNode:
    step_id: str                        # Route ID or Arrow name
    pre_hash: str                       # SHA3(request + context) BEFORE arrow
    post_hash: str                      # SHA3(result + context) AFTER arrow
    proofs: Dict[str, str]              # Per-constraint pass/fail verdicts
    fuel_consumed: int                  # Delta fuel for this step
    timestamp: float                    # UTC epoch
```

### Chain Invariant
For any consecutive steps `N` and `N+1`:
```
WitnessNode[N].post_hash == WitnessNode[N+1].pre_hash
```
If this breaks, the Merkle path is invalid and the press rejects the artifact.

### Write-Ahead Witness (Zombie Defense)
Before execution, a "pending" witness is emitted. If no "complete" witness follows within a timeout, the transaction is treated as a Zombie and an alert fires. This addresses the Red team's "Zombie Trace" attack.

---

## Open Physics (Text-Only -> Candidates for Bedrock)

These invariants exist as design intent but have **no runnable code or tests**:

| Invariant | Current State | Bedrock Candidate? | Effort to Physicalize |
|---|---|---|---|
| Fuel termination (Delta per step) | Design spec in backlog_part1_kleisli.md | Yes: `MAX_FUEL=100`, `FUEL_DELTA=1` | Medium: Requires RouterMonad.bind() |
| Context deep immutability | Blue team defense #1 in backlog | Yes: `CONTEXT_FREEZE=deep` | Medium: Requires lens deepcopy impl |
| Sealed Monad constructor | Blue team defense #3 in backlog | No (enforcement pattern, not constant) | Low: `_generation` counter |
| Temporal monitor specs | Described in design, no `.anompolicy` | Yes: compile to policy file | Medium: TemporalMonitor + DSL |
| Sentinel: no_global_mutable | design_doc_0003.md | Yes: `SENTINEL_NO_GLOBAL_MUTABLE=true` | Low: AST check is straightforward |
| Sentinel: floats_on_grid | design_doc_0003.md | Yes: `SENTINEL_FLOAT_GRID=0.001` | Low: AST literal scan |
| ARE: min_specimens | design_doc_0003.md | Yes: `MIN_SPECIMENS=3` | Low: Dict field check |
| ARE: evidence_required | design_doc_0003.md | Yes: `EVIDENCE_REQUIRED=true` | Low: Non-empty list check |
| Witness chain continuity | backlog_part1_kleisli.md | No (structural invariant, not a constant) | High: Requires MerkleDAG impl |
| Write-ahead zombie detection | Blue team defense #2 | No (timeout-based, infrastructure) | High: Requires DAG + timer |

---

## Green/Red/Blue Dialectic Summary

### GREEN (Builder) — Intended Architecture

The system forms a **double category**:
- **Horizontal (Dataflow):** Request -> Monkey -> Jester -> Sentinel -> ARE -> Commit. Each arrow is a Kleisli morphism `A -> RouterMonad[B]`, composed via `bind`.
- **Vertical (Proofflow):** Each dataflow step emits a WitnessNode. The chain of nodes forms a Merkle path. Temporal monitors validate the trace. The commuting square: `(dataflow-pre ; arrow) == (proofflow-pre ; witness-check)`.

**Golden Press Path:** Monkey(patches) -> [latch gate] -> Jester(prune) -> [latch gate] -> Sentinel(AST verify) -> [latch gate] -> ARE(symmetry check) -> [latch gate] -> Commit + Merkle root.

**Golden SDLC Path:** PhysicsMiner(telemetry) -> proposals/ -> Human/Council review -> Hard Fork -> GenesisLedger.register() -> seal() -> New constants active.

### RED (Adversary) — Attack Surface (high intensity)

| ID | Attack | Phase | Vector | Impact |
|---|---|---|---|---|
| R1 | Shallow Proxy Exploit | Router (Context) | `MappingProxyType` is shallow; nested dict mutation bypasses lenses | Context smuggling |
| R2 | Zombie Trace | Router (Witness) | Arrow crashes after side effect but before monitor runs | Side effects leak without audit |
| R3 | Fuel Hoarding | Router (Monad) | Arrow creates new RouterMonad with fresh fuel | Infinite loops re-enabled |
| R4 | False Vacuum | Bedrock | Forge Bedrock with hidden thunk/mutable payload | Physics spoofing |
| R5 | Isotope Collision | Bedrock | Distinct values with same hash or ambiguous encoding | Aliasing attack |
| R6 | Heat Death | Bedrock | Spam massive constants to DOS Tier 0 checking | Resource exhaustion |
| R7 | Schema Dodge (Jester) | Latch | Pass schema check with valid shape but malicious content | Latch circumvention |
| R8 | Lambda Boundary | Latch (Monkey) | lambda_id at exact boundary (0 or 421) | Off-by-one |
| R9 | Vacuous Temporal Pass | Monitor | Trace never enters ARE, so `Always(ARE => ...)` is vacuously true | Temporal evasion |
| R10 | Partial Witness Verification | Witness | Only verify root hash, not per-step proofs | Tamper detection gap |
| R11 | Generation Counter Bypass | Router | Subclass or monkey-patch `_generation` on Monad | Fuel/trace continuity broken |
| R12 | Empty Patch List | Latch (Monkey) | `patches=[]` passes local_only, lambda_allowlist (vacuously true) | Vacuous pass on empty input |

### BLUE (Synthesizer) — Hardenings

| Red ID | Fix | Affected Component | Bedrock Change | Expected Witness Shape |
|---|---|---|---|---|
| R1 | Deep-freeze lenses: `lens_set` uses `deepcopy`; Context values must be frozen dataclasses or tuples | `kleisli_router.py` (Lens impl) | `CONTEXT_FREEZE=deep` | Witness includes context hash pre/post deepcopy |
| R2 | Write-ahead witness: emit "pending" before execution; timeout -> Zombie alert | `witness.py`, `kleisli_router.py` | None (infrastructure pattern) | WitnessNode with `status=pending` then `status=complete` |
| R3 | Sealed Monad constructor: `_generation` counter validated by Router; Arrows cannot create raw Monads | `kleisli_router.py` | None (enforcement pattern) | Witness includes generation lineage |
| R4 | Bedrock accepts **only bytes**; frozen dataclass; `object.__new__` prevents subclass injection | `bedrock.py` | Existing: `@dataclass(frozen=True)` | SHA-3 hash is identity proof |
| R5 | Canonical encoding: all Bedrock values are `UTF-8 bytes`; no alternate encodings permitted; hash is over raw bytes | `bedrock.py` | `BEDROCK_ENCODING=utf-8` | Hash collision = bug report |
| R6 | GenesisLedger enforces `MAX_CONSTANTS` limit; O(1) measurement per latch | `bedrock.py`, `bedrock_genesis.py` | `MAX_CONSTANTS=256` | Ledger size in witness metadata |
| R7 | Add content-depth latches: Jester `report` must have non-empty `summary` field of type `str` | `jester_latches.py` | `JESTER_REPORT_MIN_FIELDS=1` | Proofs dict includes `JESTER_CONTENT_DEPTH` |
| R8 | Test: lambda_id=0 and lambda_id=421 must fail; boundary constants are exclusive | `test_monkey_latches.py` | Already covered by `LAMBDA_RANGE=1..420` | Test assertion |
| R9 | Temporal monitor must reject traces that **never enter** a monitored state (anti-vacuous-truth clause) | `temporal_monitor.py` | `TEMPORAL_REQUIRE_ENTRY=true` | Monitor verdict includes `entered=true/false` |
| R10 | Witness verification must check per-step proofs AND root hash; verifier walks the full path | `witness.py` | None (verification protocol) | Full path in verification output |
| R11 | `RouterMonad.__init_subclass__` raises `TypeError`; `_generation` is a `Final` frozen field | `kleisli_router.py` | None (Python enforcement) | Generation in every witness |
| R12 | Add `MIN_PATCH_COUNT=1` bedrock constant; `exact_patch_count` must also enforce `>= 1` | `monkey_latches.py`, `bedrock_genesis.py` | `MONKEY_MIN_PATCHES=1` | Proofs dict includes `MONKEY_MIN_PATCHES` |

---

## Cross-References to Existing Codebase

The `anomalon_kernel/` directory contains the production system. Key integration points:

| Kernel Component | Sprint 140 Touchpoint | Integration Pattern |
|---|---|---|
| `anomalon_kernel/agents_mcp/event_spine.py` | Upstream: stores Merkle roots produced by Router | Router emits roots to EventSpine |
| `anomalon_kernel/application/press/` | Downstream: Diamond Press invoked as Arrow | `TaskType.CRYSTALLIZE` registered in Router |
| `anomalon_kernel/agents_mcp/handlers/sentinel_handlers.py` | Sentinel latches | Handlers call `run_sentinel_suite` |
| `anomalon_kernel/domain/result.py` | RouterMonad.error | Align error types |
| `anomalon_kernel/infrastructure/persistence/` | MerkleDAG storage | Witness nodes persisted via repository |
| `anomalon_kernel/agents_mcp/crystallizer.py` | Press path terminal | Receives Commit from Router |
