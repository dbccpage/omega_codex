# Sprint 120-0 Quality Gates

**Sprint:** 120-0 (Cleanup)
**Date:** 2026-02-06
**Type:** Tech Debt Cleanup

---

## Quality Gate Definitions

| Gate | Criteria | Threshold | Applicable Stories |
|------|----------|-----------|--------------------|
| G1 | Ruff lint on modified files | 0 errors | STORY-003, STORY-004 |
| G2 | Soviet Inspector on test files | Exit code 0 | STORY-003 |
| G3 | mypy on modified files | 0 errors | STORY-004, STORY-005 |
| G4 | Existing tests still pass | All pass | STORY-003 |
| G5 | PPT docs exist for Sprint 121 | Verified at close | STORY-001 |

---

## Verification Commands

| Check | Command | Expected Result |
|-------|---------|-----------------|
| Ruff on pipeline.py | `ruff check backend/education/pipeline.py` | 0 errors |
| Ruff on event_spine.py | `ruff check mcp_servers/agents_mcp/event_spine.py` | 0 errors |
| Soviet Inspector | `python scripts/test_quality_inspector.py tests/test_sbe_dispatcher.py` | Exit code 0 |
| Tests pass | `pytest tests/test_sbe_dispatcher.py -v` | All pass |
| mypy on sprint_events | `py -3.12 -m mypy backend/engine_lib/events/sprint_events.py` | 0 errors |

---

## Per-Story Gate Mapping

### STORY-120-0-001: Restore PPT Workflow Discipline (1 pt)
- **Gate:** G5
- **Verification:** Process story -- verified when Sprint 121 produces all PPT docs

### STORY-120-0-002: Fix Branch Hygiene Documentation (1 pt)
- **Gate:** None (documentation review)
- **Verification:** Read github skill and sprint-execution skill for branch hygiene sections

### STORY-120-0-003: Fix Weak Assertion (2 pts)
- **Gates:** G1, G2, G4
- **Verification:**
  - `ruff check tests/test_sbe_dispatcher.py` returns 0 errors
  - `python scripts/test_quality_inspector.py tests/test_sbe_dispatcher.py` returns exit code 0
  - `pytest tests/test_sbe_dispatcher.py -v` all pass

### STORY-120-0-004: Fix Pre-Existing local_ci Issues (3 pts)
- **Gates:** G1, G3
- **Verification:**
  - `ruff check backend/education/pipeline.py` returns 0 errors
  - `ruff check mcp_servers/agents_mcp/event_spine.py` returns 0 errors
  - `py -3.12 -m mypy backend/education/pipeline.py` returns 0 errors

### STORY-120-0-005: Document SprintEvent API (3 pts)
- **Gates:** G3
- **Verification:**
  - `py -3.12 -m mypy backend/engine_lib/events/sprint_events.py` returns 0 errors
  - No remaining callers of `.create()` if deprecated

---

## Exit Criteria

- [ ] All G1-G4 gates PASS for applicable stories
- [ ] G5 verified as process commitment (Sprint 121)
- [ ] No new lint/mypy errors introduced
- [ ] All existing tests continue to pass
- [ ] completion.md written before retrospective
