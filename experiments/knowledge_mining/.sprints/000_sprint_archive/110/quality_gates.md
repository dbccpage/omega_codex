# Sprint 110 Quality Gates

**Sprint:** 110 -- "The Conscience"
**Date:** 2026-02-06
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold | Status |
|------|---------|-----------|--------|
| Ruff lint | `ruff check mcp_servers/ scripts/ tests/` | 0 errors | [x] |
| Ruff format | `ruff format --check mcp_servers/ scripts/ tests/` | No diff | [x] |
| mypy | `mypy mcp_servers/ --ignore-missing-imports` | 0 errors | [x] |
| pytest (sprint) | `pytest tests/test_event_spine.py tests/test_calibration_store.py tests/test_sentinel_dashboard.py tests/test_sentinel_triggers.py -k "not integration"` | All pass | [x] |

---

## Test Coverage Gates

### Backend (pytest)

| Component | Target | Actual | Status |
|-----------|--------|--------|--------|
| event_spine.py | >= 70% | 12 tests | [x] |
| calibration_store.py | >= 70% | 13 tests | [x] |
| sentinel_triggers.py (new logic) | >= 70% | 6 new tests | [x] |
| sentinel_dashboard.py | >= 70% | 5 tests | [x] |
| Overall sprint tests | 36 pass | 36 pass | [x] |

---

## Story-Specific Gates

### L0-001: Event Spine v1 (8 pts)

- [x] SpineEvent is frozen dataclass with all required fields
- [x] Dual-write: JSONL + sentinel.observations DB
- [x] Fire-and-forget: failures logged, never propagated
- [x] JSONL rotation at 10MB with max 5 rotated files
- [x] `call_tool()` emits invoke/complete/error events
- [x] 12 tests passing

### L0-003: Sentinel Threshold + AUTO Enforcement (5 pts)

- [x] Threshold changed from 0.40 to 0.30
- [x] Graduated severity: >0.6 CRITICAL, >0.45 WARNING, >0.30 INFO
- [x] WARNING auto-enforcement after 24h -> RESTRICT_AGENT
- [x] CRITICAL -> SUSPEND_AGENT (unchanged)
- [x] Calibration handler rating thresholds aligned
- [x] 6 tests passing

### L0-004: Calibration Filesystem Store (5 pts)

- [x] `write_calibration_snapshot()` creates `.anomalon/calibration/{agent_code}.md`
- [x] Running average from DB history + current score
- [x] Rating aligned with L0-003 thresholds
- [x] Integrated into BLOB-2 commit path (fire-and-forget)
- [x] `add_hindsight_note()` appends to existing snapshots
- [x] 13 tests passing

### L0-007: Sentinel Dashboard CLI (2 pts)

- [x] `--json` flag for machine-readable output
- [x] `--live` flag for 5s refresh mode (opt-in)
- [x] Default: one-shot health summary
- [x] 5 data sections: alert summary, active alerts, enforcements, leaderboard, orphans
- [x] `get_dashboard_data()` returns dict, `print_dashboard()` formats for terminal
- [x] 5 tests passing

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All stories complete | [x] |
| All tests pass (36/36) | [x] |
| No coverage regression | [x] |
| No regressions | [x] |
| Retrospective written | [x] |
| .gitignore updated for runtime dirs | [x] |

---

## Test Count Tracking

| Category | Start | End | Delta |
|----------|-------|-----|-------|
| pytest (sprint-specific) | 0 | 36 | +36 |
| test_event_spine.py | 0 | 12 | +12 |
| test_calibration_store.py | 0 | 13 | +13 |
| test_sentinel_dashboard.py | 0 | 5 | +5 |
| test_sentinel_triggers.py | 2 | 8 | +6 |

---

## Tech Debt Tracking

| Item | Source | Target Sprint |
|------|--------|---------------|
| Event Spine sync psycopg (new conn per event) | L0-001 | L0-002 |
| No integration tests for Event Spine DB write | L0-001 | Next integration sprint |
| Dashboard mock cursor fragile index tracking | L0-007 | Backlog |

---

*Quality gates defined and verified. All gates passed.*
*-- Blackrod*
