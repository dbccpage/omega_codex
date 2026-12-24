# Sprint 138-0 Pre-Sprint Code Audit

**Sprint:** 138-0  
**Date:** 2026-02-10  
**Scope:** Defined stories STORY-138-0-001 through STORY-138-0-005

---

## Summary

Audit scoped to the five cleanup stories. No broad codebase scan.

---

## STORY-138-0-001: Lint fix and remove unused pytest

| Check | Result |
|-------|--------|
| `tests/test_verification_worker.py` exists | EXISTS |
| Ruff on Sprint 138–touched files | To be run during execution (`python scripts/local_ci.py --fix`) |
| Unused `pytest` import | CONFIRMED: file has `import pytest` but no `pytest.` usage (no pytest.mark, pytest.raises, etc.). Remove import. |

**Action:** Remove line `import pytest` from `tests/test_verification_worker.py`; run local_ci --fix.

---

## STORY-138-0-002: Fix test_diamond_press weak assertion

| Check | Result |
|-------|--------|
| `tests/test_diamond_press.py` exists | EXISTS |
| Weak assertion location | Line ~494: `assert call_args_list, "invoke_phase must be called at least once"` |
| Test context | `test_noether_pilot_expand_receives_task`: max_iterations=1 → exactly 4 phases (expand, prune, compress, audit) |

**Action:** Replace truthiness check with exact count: `assert len(invoker.invoke_phase.call_args_list) == 4` for this test (or equivalent strong assertion). Verify no other weak assertions in file (e.g. `>= 1`).

---

## STORY-138-0-003: Document or resolve DB revision mismatch

| Check | Result |
|-------|--------|
| Alembic SDLC config | `alembic_sdlc.ini` / `alembic_sdlc/versions/` |
| Revision `130_admit_with_hold` | Grep in repo for references; document in runbook or README when/why it appears vs migration tree |

**Action:** No pre-existing implementation; story is doc/resolution only.

---

## STORY-138-0-004: Commit Sprint 138 and open PR

| Check | Result |
|-------|--------|
| Sprint 138 merged to main | User confirmed "all PRs are merged to main" |

**Note:** If Sprint 138 is already merged, this story may be **pre-complete** (verify branch deleted, completion.md updated). If work was committed on a different branch (e.g. sprint-138-audit → sprint-138), confirm all 138 deliverables are on main and PR is closed. Update story status during execution if already done.

---

## STORY-138-0-005: Document verification worker startup

| Check | Result |
|-------|--------|
| Worker entrypoint | `backend.sentinel.verification_worker` (e.g. `python -m backend.sentinel.verification_worker`) |
| Runbooks / README | Identify one place to add startup, env vars, migration-at-head prerequisite |

**Action:** No code change to worker; doc-only story.

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-138-0-001 | `test -f tests/test_verification_worker.py` | EXISTS | Implement fix (remove pytest import, run Ruff) |
| STORY-138-0-002 | `test -f tests/test_diamond_press.py` | EXISTS | Implement strong assertion |
| STORY-138-0-003 | Alembic revision docs | N/A | Document or resolve |
| STORY-138-0-004 | Sprint 138 on main | User confirmed merged | Mark pre-complete or verify and close |
| STORY-138-0-005 | Runbook/README location | TBD during execution | Add doc |

---

## Blockers

None identified. STORY-138-0-004 may be pre-complete; confirm during execution.
