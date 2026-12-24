# Sprint 113 Kickoff: "Layer 0 Complete" (Remaining Verification & Conscience)

**Date:** 2026-02-06
**Theme:** Complete all Layer 0 stories from the Epic Education System
**Facilitator:** Blackrod
**Sprint Duration:** Standard

---

## Context

Sprint 113 completes Layer 0 (Verification & Conscience) from the Epic Education System. Sprint 110 delivered the first 4 stories (Event Spine, Sentinel Threshold, Calibration Store, Dashboard CLI -- 20 pts). This sprint delivers the remaining 4 stories to close Layer 0 entirely.

**Prior Sprints:** Sprint 110 delivered L0-001/003/004/007 (20 pts). Sprint 111 consolidated GitHub operations. Sprint 112 wired Agent Teams. The `crystallizer_memory` table exists from migration 070. The `cartographer_validate.py` script (387 lines) implements congruence validation. The `validate_manifests.py` script validates skill manifests.

**Key Input:** Epic Education System plan (`.anomalon/sprints/110/epic_education_system.md`) defines 75 stories across 12 layers. This sprint closes Layer 0 (8/8 stories).

---

## Sprint Goal

> Complete all remaining Layer 0 stories: Cartographer congruence MCP tool, Crystallizer pattern detection, EFF manual baselines, and skills parity report. This unblocks Layer 1 (Agent-Pipeline Integration) and Layer 10 (Opponent Processing).

---

## What We're Building

### 1. Cartographer Congruence MCP Tool (5 pts) -- L0-002
**Why:** The congruence validation script exists (`cartographer_validate.py`, 387 lines, 32 tests) but agents can't invoke it. Wrapping it as an MCP tool enables programmatic BLOB-2 verification during pipeline execution.
**Output:** `validate_blob_congruence` MCP tool, Event Spine integration, 8 new tests.

### 2. Crystallizer v1 (5 pts) -- L0-006
**Why:** The system makes the same decisions repeatedly without learning. The Crystallizer detects repeated resolution patterns in `sentinel.execution_logs` and crystallizes them as constants. The `crystallizer_memory` DB table already exists (migration 070).
**Output:** `crystallizer.py` module, `run_crystallizer_scan` and `get_crystallized_constants` MCP tools, 10 tests.

### 3. EFF Manual Baseline (3 pts) -- L0-005
**Why:** No baseline utility scores exist for agents. EFF calculations need a starting point. Without baselines, cost/benefit analysis is impossible.
**Output:** `.anomalon/eff/baseline.yaml` with per-agent scores, validation script, 6 tests.

### 4. Skills Parity Report (3 pts) -- L0-008
**Why:** Two skill stores exist (`.anomalon/skills/` and `.claude/skills/`) with no automated drift detection. Manual comparison is error-prone at 100+ skills each.
**Output:** `skills_parity_report.py` with markdown/JSON output, drift detection, 8 tests.

---

## Execution Order

```
PARALLEL BATCH 1 (no dependencies):
  L0-005 (EFF Baseline) -- standalone YAML + validation
  L0-008 (Skills Parity Report) -- standalone script

BATCH 2 (depends on Sprint 110 Event Spine):
  L0-002 (Cartographer Congruence MCP) -- wraps existing script
  L0-006 (Crystallizer v1) -- scans execution_logs
```

---

## Risks and Mitigations

| Risk | Mitigation |
|------|------------|
| Cartographer import path issues (scripts/ to mcp_servers/) | Use relative import or sys.path; test in CI |
| Crystallizer pattern detection too noisy | Aggressive text normalization; minimum text length |
| EFF baseline scores subjective | Conservative defaults (5-7); recalibrate from BLOB data later |
| Skills directory structure differences | Compare by directory name, not internal layout |

---

## Definition of Done

- [ ] All 4 stories complete with tests
- [ ] `ruff check mcp_servers/ scripts/ tests/` -- 0 errors
- [ ] `pytest tests/test_cartographer_mcp.py tests/test_crystallizer.py tests/test_eff_baseline.py tests/test_skills_parity.py` -- all 32 pass
- [ ] 1 migration only: `071_crystallizer_unique_hash.py` (unique index for ON CONFLICT)
- [ ] `python scripts/validate_eff_baseline.py` -- exits 0
- [ ] Retrospective written

---

*Kickoff complete. Awaiting review approval.*
*-- Blackrod*
