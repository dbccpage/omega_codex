# Change Log — Sprint 140 Proposed Diffs

**Date:** 2026-02-10  
**Scope:** Proposed code moves and migrations. NO source edits — diffs only.

---

## 1. Package Structure Creation

### Move: Create `anomalon_kernel/invariant/` package

**Rationale:** Sprint 140 design references `src/anomalon/*` but no such package exists. The production codebase uses `anomalon_kernel/`. Creating a sub-package `invariant/` keeps the kernel organized and avoids a parallel `src/` tree.

```
NEW  anomalon_kernel/invariant/__init__.py
NEW  anomalon_kernel/invariant/bedrock.py           <- from sprint 140 design_0001 inline code
NEW  anomalon_kernel/invariant/latch.py              <- from sprint 140 design_0001 inline code
NEW  anomalon_kernel/invariant/kleisli_router.py     <- from sprint 140 backlog spec
NEW  anomalon_kernel/invariant/temporal_monitor.py   <- NEW (from temporal spec)
NEW  anomalon_kernel/invariant/witness.py            <- NEW (from witness spec)
NEW  anomalon_kernel/invariant/physics_miner.py      <- from sprint 140 design_0001 inline code
NEW  anomalon_kernel/invariant/bedrock_genesis.py    <- from .anomalon/sprints/140/bedrock_genesis.py
NEW  anomalon_kernel/invariant/errors.py             <- NEW (error hierarchy)
NEW  anomalon_kernel/invariant/latches/__init__.py
NEW  anomalon_kernel/invariant/latches/monkey_latches.py   <- from .anomalon/sprints/140/monkey_latches.py
NEW  anomalon_kernel/invariant/latches/jester_latches.py   <- from .anomalon/sprints/140/jester_latches.py
NEW  anomalon_kernel/invariant/latches/sentinel_latches.py <- NEW (from design_doc_0003 spec)
NEW  anomalon_kernel/invariant/latches/symmetry_latches.py <- NEW (from design_doc_0003 spec)
```

### Move: Create `tests/invariant/` test package

```
NEW  tests/invariant/__init__.py
MOVE .anomalon/sprints/140/test_monkey_latches.py  -> tests/invariant/test_monkey_latches.py
MOVE .anomalon/sprints/140/test_jester_latches.py  -> tests/invariant/test_jester_latches.py
MOVE .anomalon/sprints/140/test_router_monkey_jester.py -> tests/invariant/test_router_monkey_jester.py
NEW  tests/invariant/test_bedrock.py
NEW  tests/invariant/test_latch.py
NEW  tests/invariant/test_lawsuite.py
NEW  tests/invariant/test_router.py
NEW  tests/invariant/test_temporal_monitor.py
NEW  tests/invariant/test_witness.py
NEW  tests/invariant/test_sentinel_latches.py
NEW  tests/invariant/test_symmetry_latches.py
NEW  tests/invariant/test_router_sentinel.py
NEW  tests/invariant/test_router_are.py
NEW  tests/invariant/test_physics_miner.py
NEW  tests/invariant/conftest.py                    <- shared fixtures (ledger, arrows)
```

---

## 2. Import Adjustments

### Current (Sprint 140 design)
```python
from src.anomalon.latches.monkey_latches import local_only, ...
from src.anomalon.bedrock_genesis import bootstrap_genesis
from src.anomalon.kleisli_router import KleisliRouter, RouterMonad
```

### Proposed (after move)
```python
from anomalon_kernel.invariant.latches.monkey_latches import local_only, ...
from anomalon_kernel.invariant.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.invariant.kleisli_router import KleisliRouter, RouterMonad
```

### Internal imports within latches
```python
# Current (monkey_latches.py):
from ..latch import Score
from ..bedrock import GenesisLedger

# Proposed (same relative imports, just from new location):
from anomalon_kernel.invariant.latch import Score
from anomalon_kernel.invariant.bedrock import GenesisLedger
```

---

## 3. Bedrock Constants Migration

### Current `bedrock_genesis.py` (4 constants)
```python
def bootstrap_genesis() -> GenesisLedger:
    g = GenesisLedger()
    g.register('MONKEY_LOCAL_ONLY', Bedrock.from_str('MONKEY_LOCAL_ONLY=true'))
    g.register('MONKEY_PATCH_COUNT', Bedrock.from_str('MONKEY_PATCH_COUNT=3'))
    g.register('LAMBDA_RANGE',       Bedrock.from_str('LAMBDA_RANGE=1..420'))
    g.register('ALLOWED_TAGS',       Bedrock.from_str('ALLOWED_TAGS=branch,attack,stabilizer'))
    g.seal()
    return g
```

### Proposed `bedrock_genesis.py` (13 constants)
```python
def bootstrap_genesis() -> GenesisLedger:
    g = GenesisLedger()
    # Monkey constraints
    g.register('MONKEY_LOCAL_ONLY',  Bedrock.from_str('MONKEY_LOCAL_ONLY=true'))
    g.register('MONKEY_PATCH_COUNT', Bedrock.from_str('MONKEY_PATCH_COUNT=3'))
    g.register('MONKEY_MIN_PATCHES', Bedrock.from_str('MONKEY_MIN_PATCHES=1'))
    g.register('LAMBDA_RANGE',      Bedrock.from_str('LAMBDA_RANGE=1..420'))
    # Jester constraints
    g.register('ALLOWED_TAGS',      Bedrock.from_str('ALLOWED_TAGS=branch,attack,stabilizer'))
    g.register('JESTER_REPORT_MIN_FIELDS', Bedrock.from_str('JESTER_REPORT_MIN_FIELDS=1'))
    # Sentinel constraints
    g.register('SENTINEL_NO_GLOBAL_MUTABLE', Bedrock.from_str('SENTINEL_NO_GLOBAL_MUTABLE=true'))
    g.register('SENTINEL_FLOAT_GRID',        Bedrock.from_str('SENTINEL_FLOAT_GRID=0.001'))
    # ARE/Symmetry constraints
    g.register('MIN_SPECIMENS',      Bedrock.from_str('MIN_SPECIMENS=3'))
    g.register('EVIDENCE_REQUIRED',  Bedrock.from_str('EVIDENCE_REQUIRED=true'))
    # System constraints
    g.register('MAX_FUEL',           Bedrock.from_str('MAX_FUEL=100'))
    g.register('FUEL_DELTA',         Bedrock.from_str('FUEL_DELTA=1'))
    g.register('TEMPORAL_REQUIRE_ENTRY', Bedrock.from_str('TEMPORAL_REQUIRE_ENTRY=true'))
    g.seal()
    return g
```

**Delta:** +9 constants. All additive, no modifications to existing 4.

---

## 4. Error Hierarchy (New File)

### Proposed: `anomalon_kernel/invariant/errors.py`

```python
from dataclasses import dataclass
from typing import Dict, Optional

@dataclass(frozen=True)
class RouterError:
    """Base error for all router failures."""
    code: str
    message: str
    context: Optional[Dict[str, str]] = None

@dataclass(frozen=True)
class ConstraintViolation(RouterError):
    """A Tier 0 latch rejected the artifact."""
    proofs: Dict[str, str] = None  # constraint_name -> 'pass'|'fail'

@dataclass(frozen=True)
class LoopExhausted(RouterError):
    """Fuel reached zero; execution terminated."""
    fuel_consumed: int = 0

@dataclass(frozen=True)
class TemporalViolation(RouterError):
    """A temporal contract was violated."""
    contract: str = ""  # The LTL-lite spec that failed
    trace: tuple = ()   # The trace that violated

@dataclass(frozen=True)
class WitnessChainBreak(RouterError):
    """Witness hash chain is inconsistent."""
    step_index: int = 0
    expected_hash: str = ""
    actual_hash: str = ""

@dataclass(frozen=True)
class ZombieTransaction(RouterError):
    """Write-ahead witness without completion."""
    pending_step_id: str = ""
    timeout_s: int = 0
```

---

## 5. CI Configuration (New File)

### Proposed: `.github/workflows/invariant-tests.yml`

```yaml
name: Invariant Kernel Tests
on:
  pull_request:
    paths:
      - 'anomalon_kernel/invariant/**'
      - 'tests/invariant/**'
      - '*.anompolicy'
  push:
    branches: [main]
    paths:
      - 'anomalon_kernel/invariant/**'

jobs:
  invariant-tests:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-python@v5
        with:
          python-version: '3.12'
      - name: Install dependencies
        run: pip install pytest mypy hypothesis
      - name: Run invariant tests
        run: pytest tests/invariant/ -v --tb=short
      - name: Type check
        run: mypy anomalon_kernel/invariant/ --strict
      - name: Law suite (monad laws)
        run: pytest tests/invariant/test_lawsuite.py -v
```

---

## 6. Policy File (New File)

### Proposed: `policy/temporal_bridge.anompolicy`

See `out/policy_bridge.anompolicy` for full content. This file should be placed at:
```
policy/temporal_bridge.anompolicy
```

---

## 7. Physics Proposals Directory (New)

### Proposed structure:
```
physics/
  proposals/
    index.json            <- PhysicsMiner output; agenda for next press
    MONKEY_LOCAL_ONLY.bedrock
    MONKEY_PATCH_COUNT.bedrock
    ...
```

This directory is populated by `PhysicsMiner.write()` and reviewed by Council before Hard Fork.

---

## 8. Migration Notes for Next Diamond Press (Fork)

### Pre-Fork Checklist

1. **Verify all placeholder files are materialized** — `bedrock.py`, `latch.py`, `kleisli_router.py`, `temporal_monitor.py`, `witness.py` must have real implementations.
2. **Run full LawSuite** — Monad laws, semiring laws, profunctor laws must pass.
3. **Run full press path demo** — Monkey -> Jester -> Sentinel -> ARE with witness proofs.
4. **Verify Merkle chain** — `verify_chain()` on the demo DAG must pass.
5. **Verify temporal contracts** — All 6 temporal specs must pass against the demo trace.
6. **Review `physics/proposals/index.json`** — All proposed constants approved or rejected.
7. **Type check passes** — `mypy --strict` on `anomalon_kernel/invariant/`.
8. **Coverage >= 90%** — `pytest --cov --cov-fail-under=90`.

### Post-Fork Actions

1. **Clear `physics/proposals/`** — All approved proposals are now in genesis.
2. **Bump epoch** — `GenesisLedger(epoch="epoch-140-YYYYMMDD")`.
3. **Update `.anompolicy`** — Remove any deprecated temporal specs.
4. **Notify downstream** — EventSpine, DiamondPress, Crystallizer need new Merkle root format.

### Breaking Changes

| Change | Affected Component | Migration |
|---|---|---|
| New import paths (`anomalon_kernel.invariant.*`) | Any code importing `src.anomalon.*` | Update imports |
| RouterMonad is `frozen=True` | Code that mutated monad fields | Use `bind`/`lens_set` |
| Context is deep-frozen | Code that mutated nested context | Use lens copy-on-write |
| Latch suites run automatically on route | Custom arrows that skip validation | Register arrows with correct task type |
| Witness emission is mandatory | Code that routes without witnesses | Wire MerkleDAG or use NullDAG |

---

## 9. File Inventory (Proposed vs Current)

| File | Current State | Proposed State | Action |
|---|---|---|---|
| `anomalon_kernel/invariant/__init__.py` | DNE | Package init | CREATE |
| `anomalon_kernel/invariant/bedrock.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from design_0001 spec |
| `anomalon_kernel/invariant/latch.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from design_0001 spec |
| `anomalon_kernel/invariant/kleisli_router.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from backlog spec |
| `anomalon_kernel/invariant/temporal_monitor.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from temporal spec |
| `anomalon_kernel/invariant/witness.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from witness spec |
| `anomalon_kernel/invariant/physics_miner.py` | DNE (placeholder in sprints/) | Full implementation | CREATE from design_0001 spec |
| `anomalon_kernel/invariant/bedrock_genesis.py` | Implemented (4 constants) | Extended (13 constants) | COPY + EXTEND |
| `anomalon_kernel/invariant/errors.py` | DNE | Error hierarchy | CREATE |
| `anomalon_kernel/invariant/latches/__init__.py` | DNE | Package init | CREATE |
| `anomalon_kernel/invariant/latches/monkey_latches.py` | Implemented in sprints/ | Copy with import fix | COPY + FIX IMPORTS |
| `anomalon_kernel/invariant/latches/jester_latches.py` | Implemented in sprints/ | Copy with import fix | COPY + FIX IMPORTS |
| `anomalon_kernel/invariant/latches/sentinel_latches.py` | DNE | Full implementation | CREATE from design_doc_0003 spec |
| `anomalon_kernel/invariant/latches/symmetry_latches.py` | DNE | Full implementation | CREATE from design_doc_0003 spec |
| `policy/temporal_bridge.anompolicy` | DNE | Full policy file | CREATE |
| `physics/proposals/index.json` | Empty `[]` in sprints/ | Populated by miner | CREATE dir + seed |
| `.github/workflows/invariant-tests.yml` | DNE | CI pipeline | CREATE |
