# Sprint 110: "The Conscience" -- Layer 0 Implementation

**Start Date:** 2026-02-06
**Theme:** Verification & Conscience infrastructure (Event Spine, Sentinel hardening, Calibration store)
**Status:** COMPLETE
**Type:** Infrastructure + Backend (Medium-Risk)
**Points:** 20 (cap: 20)

---

## Sprint Goal

> Build the observability backbone: dual-write event emission on every MCP tool call, tighter calibration thresholds with graduated enforcement, per-agent calibration snapshots, and an enhanced sentinel dashboard.

**Context:** Sprint 110 implements Layer 0 (Verification & Conscience) from the Epic Education System (`epic_education_system.md`). Layer 0 provides the observability and enforcement infrastructure that all subsequent layers depend on. This sprint executes 4 of the 7 Layer 0 stories, totalling 20 points.

---

## Carryover / Prior Work

Sprint 105-0 created the sentinel schema (observations, alerts, enforcements, blobs). Sprints 108-109 restored MCP tools and established sentinel monitoring. Sprint 112 wired agent team spawn tools. The Epic Education System plan (Sprint 110 debate synthesis) defined 75 stories across 12 layers with a four-phase roadmap spanning Sprints 110-127.

---

## Sprint Backlog

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| L0-001 | 8 | P0 | **Event Spine v1** -- Dual-write event emitter (JSONL + DB) on every MCP tool call |
| L0-003 | 5 | P0 | **Sentinel Threshold + AUTO Enforcement** -- Brier threshold 0.40→0.30, graduated severity, WARNING enforcement |
| L0-004 | 5 | P1 | **Calibration Filesystem Store** -- Per-agent markdown snapshots after BLOB-2 commit |
| L0-007 | 2 | P1 | **Sentinel Dashboard CLI** -- Rewrite with --json, --live, 5 data sections |

**Total: 20 points**

---

## Stories

### L0-001: Event Spine v1 (8 pts, P0)

Dual-write event emitter: every MCP tool call emits to `sentinel.observations` (DB) + `events.jsonl` (filesystem). Fire-and-forget via `asyncio.create_task()` with sync I/O in `run_in_executor()`.

**New Files:**
- `mcp_servers/agents_mcp/event_spine.py` -- `SpineEvent` frozen dataclass + `EventSpine` class with dual-write, JSONL rotation (10MB max, 5 rotated files), singleton `get_event_spine()`
- `tests/test_event_spine.py` -- 12 unit tests

**Modified Files:**
- `mcp_servers/agents_mcp/config.py` -- Add `EVENTS_DIR`, `EVENTS_FILE` constants
- `mcp_servers/agents_mcp/server.py` -- Wrap `call_tool()` with event emission (invoke/complete/error events with call_id and elapsed_ms)

**Key Design Decisions:**
- New module (not extending `workflow/domain/events.py` -- that's workflow-specific)
- `run_in_executor()` for sync psycopg/file I/O to avoid blocking async loop
- Independent try/except per write target -- DB failure doesn't block JSONL

**Acceptance Criteria:**
- [x] SpineEvent is frozen dataclass with event_id, occurred_at, event_type, subject_type, subject_id, severity, details
- [x] Dual-write: JSONL file + sentinel.observations DB
- [x] Fire-and-forget: failures logged, never propagated to tool caller
- [x] JSONL rotation at 10MB with max 5 rotated files
- [x] `call_tool()` emits invoke/complete/error events
- [x] 12 tests passing

---

### L0-003: Sentinel Threshold + AUTO Enforcement (5 pts, P0)

Lower Brier threshold from 0.40 to 0.30. Add graduated severity tiers. Add WARNING auto-enforcement after 24h. Differentiate enforcement actions (SUSPEND vs RESTRICT).

**Modified Files:**
- `mcp_servers/agents_mcp/sentinel_triggers.py` -- Threshold 0.40→0.30, graduated severity (>0.6 CRITICAL, >0.45 WARNING, >0.30 INFO), WARNING enforcement after 24h → RESTRICT_AGENT, CRITICAL → SUSPEND_AGENT
- `mcp_servers/agents_mcp/handlers/sentinel_handlers.py` -- Rating thresholds aligned with new 0.30 boundary (excellent ≤0.10, good ≤0.20, needs_improvement ≤0.30, poor ≤0.45, critical >0.45)

**New Tests (in test_sentinel_triggers.py):**
- `test_brier_035_now_triggers` -- Brier 0.35 now detected (was missed at 0.40 threshold)
- `test_severity_tiers` -- Graduated CRITICAL/WARNING/INFO tiers
- `test_brier_025_does_not_trigger` -- Below 0.30 not detected
- `test_critical_triggers_suspend` -- CRITICAL → SUSPEND_AGENT
- `test_warning_24h_triggers_restrict` -- WARNING > 24h → RESTRICT_AGENT
- `test_orphan_triggers_restrict` -- agent_orphan → RESTRICT_AGENT

**Acceptance Criteria:**
- [x] Threshold changed from 0.40 to 0.30
- [x] Graduated severity: >0.6 CRITICAL, >0.45 WARNING, >0.30 INFO
- [x] WARNING auto-enforcement after 24h → RESTRICT_AGENT
- [x] CRITICAL → SUSPEND_AGENT (unchanged)
- [x] Handler rating thresholds aligned
- [x] 6 tests passing

---

### L0-004: Calibration Filesystem Store (5 pts, P1)

Write per-agent calibration snapshots as markdown files to `.anomalon/calibration/{agent_code}.md` after each BLOB-2 commit. Queries recent BLOB-2 history from DB for running average.

**New Files:**
- `mcp_servers/agents_mcp/calibration_store.py` -- `write_calibration_snapshot()`, `add_hindsight_note()`, `_rating_from_brier()`, `_build_snapshot_md()`, `_fetch_recent_history()`
- `tests/test_calibration_store.py` -- 13 unit tests

**Modified Files:**
- `mcp_servers/agents_mcp/handlers/evaluation_handlers.py` -- After BLOB-2 DB commit, call `write_calibration_snapshot()` in try/except (non-fatal, fire-and-forget)

**Acceptance Criteria:**
- [x] `write_calibration_snapshot()` creates `.anomalon/calibration/{agent_code}.md`
- [x] Running average from DB history + current score
- [x] Rating function aligned with L0-003 thresholds
- [x] Integrated into BLOB-2 commit path (fire-and-forget)
- [x] `add_hindsight_note()` appends to existing snapshots
- [x] 13 tests passing

---

### L0-007: Sentinel Dashboard CLI (2 pts, P1)

Rewrite `scripts/sentinel_dashboard.py` with `--json` and `--live` flags. Default is one-shot summary. Add enforcements, calibration leaderboard, and orphan BLOB-1 count.

**Modified Files:**
- `scripts/sentinel_dashboard.py` -- Rewritten with argparse, `get_dashboard_data()` returns dict, `print_dashboard()` formats for terminal

**New Files:**
- `tests/test_sentinel_dashboard.py` -- 5 tests with mocked DB

**5 Data Sections:**
1. Alert summary by severity (existing)
2. Active alerts top 10 (existing)
3. Enforcement summary last 7 days (NEW -- uses `enforced_at`)
4. Calibration leaderboard all agents last 30 days (NEW -- sorted best-to-worst)
5. Orphan BLOB-1 count (NEW)

**Acceptance Criteria:**
- [x] `--json` flag for machine-readable output
- [x] `--live` flag for 5s refresh mode (opt-in)
- [x] Default: one-shot health summary
- [x] 5 data sections
- [x] `get_dashboard_data()` returns dict, `print_dashboard()` formats for terminal
- [x] 5 tests passing

---

## Execution Order

```
SEQUENTIAL (each builds on prior):
  L0-001 (Event Spine) -- core module + server.py integration
  L0-003 (Sentinel Threshold) -- threshold + enforcement changes
  L0-004 (Calibration Store) -- depends on L0-003 rating alignment
  L0-007 (Dashboard CLI) -- uses enforcement and calibration data
```

---

## Risk Assessment

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Event Spine blocks async loop | Low | `run_in_executor()` for sync I/O; fire-and-forget pattern |
| DB write failure blocks JSONL | Low | Independent try/except per write target |
| Threshold change causes alert spam | Medium | 24h dedup window on calibration alerts |
| Dashboard queries slow on large datasets | Low | LIMIT clauses on all queries; 30-day window for leaderboard |
| New connection per event (Event Spine) | Medium | Deferred to L0-002 (connection pooling) |

---

## File Summary

### New Files (5)

| File | Story | Purpose |
|------|-------|---------|
| `mcp_servers/agents_mcp/event_spine.py` | L0-001 | SpineEvent + EventSpine dual-write |
| `mcp_servers/agents_mcp/calibration_store.py` | L0-004 | Per-agent markdown calibration snapshots |
| `tests/test_event_spine.py` | L0-001 | Event spine unit tests (12) |
| `tests/test_calibration_store.py` | L0-004 | Calibration store unit tests (13) |
| `tests/test_sentinel_dashboard.py` | L0-007 | Dashboard CLI tests (5) |

### Modified Files (6)

| File | Story | Change |
|------|-------|--------|
| `mcp_servers/agents_mcp/server.py` | L0-001 | Wrap call_tool() with event emission (~25 lines) |
| `mcp_servers/agents_mcp/config.py` | L0-001 | Add EVENTS_DIR, EVENTS_FILE constants (4 lines) |
| `mcp_servers/agents_mcp/sentinel_triggers.py` | L0-003 | Threshold 0.40→0.30, WARNING enforcement, severity tiers |
| `mcp_servers/agents_mcp/handlers/sentinel_handlers.py` | L0-003 | Update calibration rating thresholds |
| `mcp_servers/agents_mcp/handlers/evaluation_handlers.py` | L0-004 | Add calibration snapshot write after BLOB-2 |
| `scripts/sentinel_dashboard.py` | L0-007 | Rewrite with --json, --live, enforcements, leaderboard, orphans |

### Runtime Directories (created automatically, gitignored)

- `.anomalon/events/` -- Event Spine JSONL files
- `.anomalon/calibration/` -- Per-agent calibration snapshots

---

## Schema Note

- `sentinel.enforcements` uses `enforced_at` (not `created_at`) -- dashboard query uses `enforced_at`
- Observation types `invoke`, `complete`, `error` already valid in sentinel schema
- No new migrations needed

---

## Remaining Layer 0 Stories (deferred)

| Story | Points | Description | Target Sprint |
|-------|--------|-------------|---------------|
| L0-002 | 3 | Event Spine connection pooling | Next |
| L0-005 | 5 | Cartographer congruence validation | Next |
| L0-006 | 3 | Monkey chaos injection | Next |

---

## Verification Results

| Check | Command | Result |
|-------|---------|--------|
| Ruff lint | `ruff check mcp_servers/ scripts/ tests/` | 0 errors |
| pytest (sprint) | `pytest tests/test_event_spine.py tests/test_calibration_store.py tests/test_sentinel_dashboard.py tests/test_sentinel_triggers.py -k "not integration"` | 36/36 passed |
| Total new tests | -- | 36 |
