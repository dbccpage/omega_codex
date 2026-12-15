# Sprint 113-0 Kickoff: Cleanup Sprint

**Date:** 2026-02-06
**Facilitator:** Blackrod
**Sprint Type:** Cleanup / Tech Debt / Branch Hygiene
**Points:** 11 (4 stories)
**Branch:** sprint-113

---

## Sprint Context

Sprint 113-0 is a cleanup sprint triggered by Sprint 113 and Sprint 115 retrospective action items. Most implementation work was completed in a prior session but never committed. This sprint verifies correctness and commits atomically.

**Layer 0 Status:** COMPLETE (Sprints 110 + 113)
**Layer 1 Status:** Partially complete (Sprint 115 delivered L1-005 through L1-008; Sprint 114's L1-001 through L1-004 still unexecuted)

---

## Stories

| # | Story | Pts | Priority | Owner | Pre-existing Work? |
|---|-------|-----|----------|-------|-------------------|
| 001 | Fix BLOB tracking availability | 3 | P1 | orchestrator | `test_blob_health_check.py` exists |
| 002 | Refactor cartographer import path | 3 | P2 | developers | `cartographer_core.py` exists |
| 003 | Fix FK errors in test suite | 3 | P2 | database_sme | Migration 072 exists |
| 005 | Commit cleanup + branch housekeeping | 2 | P1 | github-mgr | N/A |

---

## Definition of Done

- [ ] All acceptance criteria met per story
- [ ] Ruff lint: 0 errors on all new/modified files
- [ ] pytest: Sprint-specific tests pass
- [ ] pytest: Full suite regression -- 0 collection errors
- [ ] Migration 072 applied successfully
- [ ] BLOB tools verified operational (or root cause documented)
- [ ] All changes committed and pushed
- [ ] Completion.md written
- [ ] Retrospective written
- [ ] Quality gates doc filled in

---

## Execution Order

```
PARALLEL (verify existing work):
  001 - BLOB tracking: run blob_health_check, fix DB, verify tools
  002 - Cartographer: verify imports, run tests
  003 - FK fix: verify migration, run test_sprint_000_fixes.py

SEQUENTIAL (after verification):
  005 - Delete junk files, stage all, commit, push
```

---

## BLOB Readiness Check (SOFT GATE)

**Status:** PENDING -- This is the sprint where we fix this.

BLOB tools have been "unavailable" for 4 consecutive sprints. Root cause: `is_database_available()` returns False. The `blob_health_check` diagnostic tool will be run as part of STORY-113-0-001.

---

## Risks & Dependencies

| Risk | Mitigation |
|------|------------|
| PostgreSQL service not running | Start before execution |
| Migration conflicts | Check `alembic current` before applying |
| Uncommitted work has stale conflicts | Run lint + tests before committing |

---

*Kickoff complete. Execution may begin.*
*-- Blackrod*
