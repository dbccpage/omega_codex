# Sprint 121-0: Cleanup -- "Debt Collection"

## Sprint Goal

Address systemic tech debt and deferred items surfaced by the Blackrod audit of sprints 114-0 through 120-0. Focus on the 3 CRITICAL gaps and highest-impact WARNING items that compound risk if left unresolved.

**Capacity:** 13 points (5 stories)
**Branch:** `sprint-121-0`
**Prerequisite:** Sprint 120 committed and merged to main.

---

## ADR-121-0-001: Scope Reduction from Audit Findings

**Context:** The Blackrod audit identified 3 CRITICAL and 11 WARNING items across 8 retrospectives. Investigation during planning revealed important nuances:

- **C-001 (BLOB/calibration tools unavailable):** Investigation shows the MCP tools `submit_commitment` / `submit_outcome` are **fully implemented** in `mcp_servers/agents_mcp/handlers/evaluation_handlers.py` with v6.2 schema validation, Brier score computation, and local-state resilience fallback. The issue is not missing code -- it is that agents are not consistently *using* the tools during sprint execution. This is a process/enforcement gap, not a code gap.

- **C-002 (No integration test for DevelopmentEngine + GateRegistry + EventStore):** Investigation shows `tests/test_development_engine_e2e.py` already tests DevelopmentEngine + GateRegistry end-to-end with real filesystem gates (9 tests). The genuine gap is that **EventStore is not wired into DevelopmentEngine at all** -- the engine has no event emission mechanism. This is a wiring story (add `event_store` parameter + emit calls), not a missing-test story.

- **C-003 (InMemoryEventStore still temporary):** `EventStoreProtocol` already exists (`sprint_events.py:96-115`). The Protocol is clean and ready for a DB-backed implementation. The gap is that no PostgreSQL-backed `EventStore` has been written.

**Decision:** Rescope the 3 CRITICAL items based on investigation and add the highest-impact WARNING items that are achievable in a cleanup sprint.

| Audit Item | Original Finding | Rescoped Story |
|---|---|---|
| C-001 | BLOB tools unavailable | STORY-121-0-001: Enforcement gate (process fix, not code) |
| C-002 | No integration test | STORY-121-0-002: Wire EventStore into DevelopmentEngine + integration test |
| C-003 | InMemoryEventStore permanent | STORY-121-0-003: PostgreSQL EventStore implementation |
| W-006 | local_ci.py failures ignored | STORY-121-0-004: Fix pre-existing local_ci failures |
| W-002 | DevelopmentEngine not triggered | Deferred -- requires API endpoint design (Sprint 122+) |
| W-003 | No automated prerequisite verification | Absorbed into STORY-121-0-005 |

---

## Stories

### STORY-121-0-001: BLOB Commitment Enforcement Gate (2 pts, P0)

**As a** scrum master
**I want** a pre-commit gate that warns when no BLOB commitment was submitted during the sprint
**So that** the calibration loop actually runs instead of being skipped silently

**Background:** The BLOB tools work (`evaluation_handlers.py`, 1318 lines, v6.2 schema, Brier calculator). The problem is agents skip `submit_commitment` at activation and `submit_outcome` at deactivation. This is a process enforcement gap.

**Modified files:**
- `scripts/local_ci.py` -- Add BLOB check job
- `mcp_servers/agents_mcp/handlers/blob_resilience.py` -- Add `has_active_blobs()` query
- `tests/test_blob_enforcement.py` -- New, 4+ tests

**Acceptance Criteria:**
- [ ] `blob_resilience.py` exposes `has_active_blobs() -> bool` that checks `~/.claude/state/active_blobs.json`
- [ ] `local_ci.py` adds a non-blocking "blob_check" job that warns if no active BLOBs found
- [ ] Warning message includes: "No BLOB commitments detected. Run submit_commitment at sprint start."
- [ ] Job is non-blocking (warning only, does not fail CI)
- [ ] 4+ tests covering: active blob present, no blobs, malformed state file, missing state file

---

### STORY-121-0-002: Wire EventStore into DevelopmentEngine (3 pts, P0)

**As a** system architect
**I want** DevelopmentEngine to emit SprintEvents to an EventStore instance
**So that** sprint lifecycle events are recorded for retrospective metrics

**Background:** DevelopmentEngine (`backend/sdlc/development/engine.py`) currently has no event emission mechanism. Its `__init__` accepts `sprint_dir_root` and `workflows_dir` but no event store. `InMemoryEventStore` is thread-safe and ready. The wiring (new constructor parameter + emit calls at phase/gate/story boundaries) is the work.

**Modified files:**
- `backend/sdlc/development/engine.py` -- Accept `EventStoreProtocol`, emit events
- `tests/test_development_engine_e2e.py` -- Add integration test verifying events emitted
- `tests/test_development_engine.py` -- Update unit tests for new constructor parameter

**Acceptance Criteria:**
- [ ] `DevelopmentEngine.__init__` accepts optional `event_store: EventStoreProtocol`
- [ ] Phase transitions emit `PHASE_START` / `PHASE_COMPLETE` events
- [ ] Gate results emit `GATE_PASSED` / `GATE_FAILED` events
- [ ] Story completions emit `STORY_DONE` events
- [ ] Integration test in `test_development_engine_e2e.py` verifies: run full lifecycle, query EventStore, assert >= 4 events recorded
- [ ] Existing tests continue to pass (event_store defaults to None / no-op)

---

### STORY-121-0-003: PostgreSQL EventStore Implementation (5 pts, P1)

**As a** system architect
**I want** a PostgreSQL-backed EventStore that implements EventStoreProtocol
**So that** sprint events survive process restarts and can be queried historically

**Background:** `InMemoryEventStore` has been the only implementation since Sprint 117. `EventStoreProtocol` (append + query) is already defined. The `sdlc` database with `agents` schema is the correct target.

**New files:**
- `backend/engine_lib/events/pg_event_store.py` -- `PgEventStore(EventStoreProtocol)`
- `alembic_sdlc/versions/a121_001_add_sprint_events_table.py` -- Migration
- `tests/test_pg_event_store.py` -- 8+ tests (mocked DB, no live PostgreSQL required)

**Acceptance Criteria:**
- [ ] `PgEventStore` implements `EventStoreProtocol` (append + query)
- [ ] Alembic migration creates `agents.sprint_events` table with columns: id, event_type, sprint_id, phase, step_name, timestamp, metadata (JSONB)
- [ ] `append()` inserts a row; `query()` filters by sprint_id and optional event_type
- [ ] Migration has proper `upgrade()` and `downgrade()` functions
- [ ] 8+ tests with mocked database connection (no live DB dependency)
- [ ] `InMemoryEventStore` remains available (not removed)

---

### STORY-121-0-004: Fix Pre-existing local_ci Failures (2 pts, P1)

**As a** developer
**I want** `python scripts/local_ci.py` to pass clean on the current codebase
**So that** CI results are trustworthy and not ignored

**Background:** Multiple retrospectives noted local_ci failures that were waved through. The cleanup sprint must establish a green baseline.

**Modified files:**
- Various files as needed to fix lint/type/test failures
- `scripts/local_ci.py` -- If any jobs need config adjustments

**Acceptance Criteria:**
- [ ] `python scripts/local_ci.py` exits 0 on the current codebase (after all other stories committed)
- [ ] No test files excluded or skipped to achieve green
- [ ] Any config changes documented in commit message

---

### STORY-121-0-005: Sprint Prerequisite Verification Script (1 pt, P2)

**As a** scrum master
**I want** a script that checks sprint prerequisites before execution begins
**So that** sprints don't start with missing foundations

**Background:** Sprint 121 plan identified that Sprint 120 SBE code was uncommitted. This script prevents that class of error.

**New files:**
- `scripts/check_sprint_prereqs.py` -- Standalone prerequisite checker
- `tests/test_sprint_prereqs.py` -- 4+ tests

**Acceptance Criteria:**
- [ ] Script accepts `--sprint NNN` argument
- [ ] Checks: (1) current branch matches `sprint-{NNN}`, (2) main branch is up-to-date with origin, (3) no uncommitted files from prior sprints in working tree
- [ ] Outputs PASS/WARN/FAIL for each check
- [ ] 4+ tests with mocked git subprocess calls

---

## Execution Strategy

```
Batch 0 (Independent, parallel):
  STORY-121-0-001 (2pts) -- BLOB enforcement gate
  STORY-121-0-004 (2pts) -- Fix local_ci failures
  STORY-121-0-005 (1pt)  -- Prerequisite verification script

Batch 1 (Depends on batch 0 complete):
  STORY-121-0-002 (3pts) -- Wire EventStore into DevelopmentEngine

Batch 2 (Depends on 002):
  STORY-121-0-003 (5pts) -- PostgreSQL EventStore
```

## Quality Gates

| Gate | Criteria |
|------|----------|
| Ruff lint | 0 errors on all new/modified files |
| mypy | 0 errors on all new/modified files |
| pytest | All tests pass |
| Test count | >= 20 new tests across 4 test files |
| local_ci.py | All jobs pass (STORY-121-0-004 gate) |
| EventStore Protocol | PgEventStore passes `isinstance(store, EventStoreProtocol)` |
| Migration | `alembic -c alembic_sdlc.ini upgrade head` succeeds |

## New/Modified File Inventory

| File | Story | Action |
|------|-------|--------|
| `scripts/local_ci.py` | 001, 004 | Modified |
| `mcp_servers/agents_mcp/handlers/blob_resilience.py` | 001 | Modified |
| `tests/test_blob_enforcement.py` | 001 | New |
| `backend/sdlc/development/engine.py` | 002 | Modified |
| `tests/test_development_engine_e2e.py` | 002 | Modified |
| `tests/test_development_engine.py` | 002 | Modified |
| `backend/engine_lib/events/pg_event_store.py` | 003 | New |
| `alembic_sdlc/versions/a121_001_add_sprint_events_table.py` | 003 | New |
| `tests/test_pg_event_store.py` | 003 | New |
| `scripts/check_sprint_prereqs.py` | 005 | New |
| `tests/test_sprint_prereqs.py` | 005 | New |

## Blackrod Audit Cross-Reference

| Audit ID | Severity | Status in This Sprint |
|----------|----------|-----------------------|
| C-001 | CRITICAL | STORY-121-0-001 (enforcement gate) |
| C-002 | CRITICAL | STORY-121-0-002 (EventStore wiring + integration test) |
| C-003 | CRITICAL | STORY-121-0-003 (PostgreSQL EventStore) |
| W-002 | WARNING | Deferred -- requires API endpoint (Sprint 122+) |
| W-003 | WARNING | STORY-121-0-005 (prerequisite script) |
| W-006 | WARNING | STORY-121-0-004 (fix local_ci failures) |

## Verification

1. Run `python scripts/local_ci.py` -- all jobs must pass (including new blob_check)
2. Run `pytest tests/test_blob_enforcement.py tests/test_pg_event_store.py tests/test_sprint_prereqs.py tests/test_development_engine_e2e.py -v` -- all new tests pass
3. Run `alembic -c alembic_sdlc.ini upgrade head` -- migration succeeds
4. Verify: `from backend.engine_lib.events.pg_event_store import PgEventStore` works
5. Verify: `isinstance(PgEventStore(...), EventStoreProtocol)` returns True
