# Sprint 153-0: Cleanup Sprint

**Source:** Sprint 153 Retrospective Action Items
**Date:** 2026-02-13
**Type:** Cleanup sprint

## Sprint Objective

Resolve technical debt and action items from Sprint 153 retrospective. Fix broken tests, deliver SAGA-005 completion report, and address process gaps.

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-153-0-001: Fix test_witness.py import breakage (ChainIntegrityError) | 2 | P1 | Claude | Retro Action #1 |
| STORY-153-0-002: Fix 4 pre-existing test failures (cosmology, router) | 3 | P2 | Claude | Retro Action #2 |
| STORY-153-0-003: Write SAGA-005 completion report | 3 | P2 | Claude | Retro Action #3 |
| STORY-153-0-004: Add Python 3.14 compatibility note to CI skill | 1 | P3 | Claude | Retro Action #5 |

**Total Points:** 9

## Story Details

### STORY-153-0-001: Fix test_witness.py import breakage

**Problem:** `test_witness.py` imports `ChainIntegrityError` from `anomalon_kernel.invariant.witness`, but this name is not exported. This causes `ImportError` when running the test file.

**Acceptance Criteria:**
- `ChainIntegrityError` is either added to `witness.py` exports or the test import is corrected
- `pytest tests/invariant/test_witness.py` passes with no import errors
- All 58 witness tests pass

### STORY-153-0-002: Fix pre-existing test failures

**Failures:**
1. `test_cosmology.py::TestLatencyBudget::test_pit_has_zero_budget` — asserts budget=0 but gets 5
2. `test_router.py::TestKleisliRouterBasic::test_route_happy_path` — LAMBDA_IN_REGISTRY=fail
3. `test_router.py::TestRouterMultiTask::test_monkey_and_jester_together` — LAMBDA_IN_REGISTRY=fail
4. `test_router_integration.py::TestFullPressPath::test_all_four_pass` — LAMBDA_IN_REGISTRY=fail

**Acceptance Criteria:**
- All 4 tests either fixed or deliberately skipped with documented reason
- No new test failures introduced

### STORY-153-0-003: Write SAGA-005 completion report

**Deliverable:** `anomalon_kernel/.sprints/SAGAS/SAGA_005_COMPLETION.md` documenting:
- All 4 phases completed (Sprints 150, 151, 152, 153)
- Success criteria audit (all 7 criteria from backlog)
- Final crystallization metrics
- Lessons learned across the SAGA

### STORY-153-0-004: Python 3.14 compatibility note

**Deliverable:** Update CI-related skills with note about `sys.modules` registration requirement for `importlib.util` dynamic imports on Python 3.14.

## Dependencies

- Sprint 153 complete (all 8 stories delivered)

## Exit Criteria

- All 4 stories complete
- Zero new test failures
- SAGA-005 completion report delivered
