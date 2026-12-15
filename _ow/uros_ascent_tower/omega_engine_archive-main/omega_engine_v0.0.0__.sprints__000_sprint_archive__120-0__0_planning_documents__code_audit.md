# Sprint 120-0 Code Audit

**Date:** 2026-02-06
**Auditor:** developer
**Scope:** Files affected by Sprint 120 retrospective action items

---

## STORY-003: Weak Assertion in test_sbe_dispatcher.py

**File:** `tests/test_sbe_dispatcher.py:115`
**Finding:** `assert len(results) >= 1` in `test_cancellation_on_critical_break()`
**Context:** Test dispatches 5 claims with `max_concurrency=1` and `distance_threshold=0.0001` (forces violations). With `cancel_on_critical=True` and sequential execution, expect 1-2 results before cancel_event is set.
**Fix:** Change to `assert 1 <= len(results) < 5`
**Risk:** Low -- assertion is genuinely weak; bounded assertion validates cancellation behavior

## STORY-004: Unused Imports in pipeline.py

**File:** `backend/education/pipeline.py:20-21`
**Finding:** `PhaseResult` and `PhaseStatus` imported but unused
**Fix:** Remove unused imports
**Risk:** Low -- purely dead code

**File:** `mcp_servers/agents_mcp/event_spine.py`
**Finding:** NO unused imports found. All imports verified as used in the module body.
**Correction:** The retrospective claimed event_spine.py had unused imports, but code audit confirms this is not the case. Story scope adjusted to focus on pipeline.py only, with event_spine.py verification.

## STORY-005: SprintEvent API Inconsistency

**File:** `backend/engine_lib/events/sprint_events.py`
**Finding:** `SprintEvent.create()` classmethod accepts `**metadata` kwargs; constructor accepts `metadata: dict`. Both auto-fill `timestamp`.
**Callers of `.create()`:** `lambda_commit.py`, `diamond_press.py`
**Callers of constructor:** `sbe.py`, `sbe_dispatcher.py`
**Recommendation:** Deprecate `.create()` -- it adds no value over the constructor and causes kwargs confusion.
