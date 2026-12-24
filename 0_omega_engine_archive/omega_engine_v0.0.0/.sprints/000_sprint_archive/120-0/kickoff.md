# Sprint 120-0 Kickoff

**Date:** 2026-02-06
**Type:** Cleanup Sprint
**Sprint Goal:** Address Sprint 120 retrospective action items
**Points:** 10
**Stories:** 5

## Team

| Role | Agent |
|------|-------|
| Scrum Master | scrum |
| Enforcer | blackrod |
| Developer | developer |
| GitHub Manager | github-mgr |

## Sprint Scope

This cleanup sprint addresses 5 action items from the Sprint 120 retrospective:

1. **PPT workflow discipline** -- Sprints 119-120 both bypassed formal planning/review
2. **Branch hygiene** -- Sprint 120 committed to wrong branch (sprint-119)
3. **Weak assertion** -- Soviet Inspector found `>= 1` in test_sbe_dispatcher.py
4. **Pre-existing lint** -- Unused imports in education/pipeline.py
5. **SprintEvent API** -- Inconsistent `.create()` vs constructor usage

## Dependencies

- PostgreSQL: Available (verified)
- No frontend stories
- No migration stories
- No external dependencies

## Risks

| Risk | Mitigation |
|------|------------|
| event_spine.py mypy errors deeper than expected | Scope to lint-only if mypy issues are architectural |
| STORY-001 is forward-looking (verified by Sprint 121) | Accept as process commitment |

## Execution Order

Stories 003 and 004 can run in parallel. Story 005 is independent.
Stories 001 and 002 are documentation/process -- complete during planning or at close.

```
BATCH 0 (Parallel):
  STORY-120-0-003 (Fix weak assertion, 2pts)
  STORY-120-0-004 (Fix local_ci issues, 3pts)

BATCH 1:
  STORY-120-0-005 (Document SprintEvent API, 3pts)

PROCESS (verified at close):
  STORY-120-0-001 (PPT discipline, 1pt)
  STORY-120-0-002 (Branch hygiene docs, 1pt)
```
