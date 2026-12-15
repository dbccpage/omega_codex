# Sprint 123 Plan: "Clean Slate"

**Date:** 2026-02-07
**Branch:** `sprint-123`
**Points:** 22
**Objectives:** O1 (Code Hygiene) + O2 (Process Enforcement)

## Stories

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| STORY-123-001 | 5 | P0 | Fix 12 failing tests |
| STORY-123-002 | 3 | P0 | Commit orphaned engine files |
| STORY-123-003 | 2 | P1 | Register engines in __init__.py |
| STORY-123-004 | 2 | P1 | Numpy compatibility guards |
| STORY-123-005 | 2 | P1 | Resolve uow.py merge state |
| STORY-123-006 | 3 | P1 | Subagent post-merge lint step |
| STORY-123-007 | 5 | P1 | PPT ceremony compliance proof |

## Execution Order

Phase 1 (parallel): STORY-123-001 + STORY-123-005
Phase 2 (sequential): STORY-123-002 (depends on 001)
Phase 3 (parallel): STORY-123-003 + STORY-123-004 + STORY-123-006
Phase 4 (final): STORY-123-007 (meta-story)
