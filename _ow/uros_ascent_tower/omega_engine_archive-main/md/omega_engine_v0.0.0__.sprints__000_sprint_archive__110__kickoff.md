# Sprint 110 Kickoff: "The Conscience" (Layer 0 Implementation)

**Date:** 2026-02-06
**Theme:** Verification & Conscience infrastructure (Event Spine, Sentinel hardening, Calibration store)
**Facilitator:** Blackrod
**Sprint Duration:** Standard

---

## Context

Sprint 110 implements a subset of Layer 0 (Verification & Conscience) from the Epic Education System. Layer 0 provides the observability and enforcement infrastructure that all subsequent layers depend on.

**Prior Sprints:** Sprint 108-109 restored MCP tools and established sentinel monitoring. Sprint 105-0 created the sentinel schema (observations, alerts, enforcements, blobs). Sprint 112 wired agent team tools.

**Key Input:** The Epic Education System plan (`.anomalon/sprints/110/epic_education_system.md`) defines 75 stories across 12 layers. This sprint executes 4 stories from Layer 0.

---

## Sprint Goal

> Build the observability backbone: dual-write event emission on every MCP tool call, tighter calibration thresholds with graduated enforcement, per-agent calibration snapshots, and an enhanced sentinel dashboard.

---

## What We're Building

### 1. Event Spine v1 (8 pts) -- L0-001
**Why:** No telemetry exists for MCP tool calls. The Event Spine provides dual-write (JSONL + DB) event emission for every tool invocation, enabling downstream monitoring and analysis.
**Output:** `event_spine.py` module, `call_tool()` wrapper in `server.py`, JSONL rotation (10MB, max 5 rotated files).

### 2. Sentinel Threshold + AUTO Enforcement (5 pts) -- L0-003
**Why:** The current Brier threshold (0.40) is too lenient. Agents scoring 0.35 slip through undetected. No intermediate enforcement exists between "no action" and "suspend."
**Output:** Threshold lowered to 0.30, graduated severity tiers (CRITICAL/WARNING/INFO), WARNING auto-enforcement after 24h (RESTRICT_AGENT).

### 3. Calibration Filesystem Store (5 pts) -- L0-004
**Why:** Calibration data is locked in the database. Agents and humans need a quick, readable snapshot per agent without DB queries.
**Output:** `.anomalon/calibration/{agent_code}.md` snapshots written after each BLOB-2 commit, with running average, per-target scores, history, and hindsight notes.

### 4. Sentinel Dashboard CLI (2 pts) -- L0-007
**Why:** The current dashboard is live-only with 3 sections. No JSON output, no enforcement visibility, no calibration leaderboard.
**Output:** `--json` and `--live` flags, 5 data sections (alerts, active alerts, enforcements, leaderboard, orphans).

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

## Risks and Mitigations

| Risk | Mitigation |
|------|-----------|
| Event Spine blocks async loop | `run_in_executor()` for sync I/O; fire-and-forget pattern |
| DB write failure blocks JSONL | Independent try/except per write target |
| Threshold change causes alert spam | 24h dedup window on calibration alerts |
| Dashboard queries slow on large datasets | LIMIT clauses on all queries; 30-day window for leaderboard |

---

## Definition of Done

- [x] All 4 stories complete with tests
- [x] `ruff check mcp_servers/ scripts/ tests/` -- 0 errors
- [x] `pytest tests/test_event_spine.py tests/test_calibration_store.py tests/test_sentinel_dashboard.py tests/test_sentinel_triggers.py` -- all 36 pass
- [x] No new DB migrations required
- [x] Retrospective written

---

*Kickoff complete. Sprint executed.*
*-- Blackrod*
