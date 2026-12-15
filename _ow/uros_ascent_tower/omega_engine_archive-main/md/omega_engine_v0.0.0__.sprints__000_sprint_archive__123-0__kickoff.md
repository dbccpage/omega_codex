# Sprint 123-0 Kickoff

**Date:** 2026-02-07
**Sprint:** "Clean Slate Cleanup"
**Type:** Cleanup Sprint (retrospective action items)
**Branch:** `sprint-124` (current working branch)
**Points:** 8

## Sprint Goal

Address the 3 action items from Sprint 123 retrospective:
1. Integrate post-merge CI into the sprint execution workflow skill
2. Run mypy verification on sprint-123-modified files
3. Audit the sprint-124 bulk commit for additional regressions

## Source

Sprint 123 Retrospective Action Items:
- AI-001: Add post-merge CI check to sprint workflow (P0)
- AI-002: Run mypy as part of sprint execution verification (P1)
- AI-003: Review sprint-124 commit for additional regressions (P1)

## Stories

| Story | Points | Priority |
|-------|--------|----------|
| STORY-123-0-001: Add post-merge CI to sprint execution workflow | 3 | P0 |
| STORY-123-0-002: Run mypy verification on sprint 123 files | 2 | P1 |
| STORY-123-0-003: Audit sprint-124 commit for regressions | 3 | P1 |

## Pre-Sprint Discovery Summary

- `local_ci.py post-merge` subcommand already exists (Sprint 123, STORY-123-006)
- CLAUDE.md CI section already documents the command
- Sprint execution skill (`.claude/skills/sprint-execution/skill.md`) does NOT reference post-merge -- this is the gap
- mypy 1.19.1 available
- 2 regressions already fixed during retrospective (engine registrations + tier tests)

## Risks

| Risk | Mitigation |
|------|------------|
| mypy may surface many pre-existing type errors | Document as pre-existing; only track sprint-123-introduced issues |
| Regression audit may find additional overwrites | Fix immediately; re-run full test suite |

## Definition of Done

- Sprint execution skill updated with mandatory post-merge step
- mypy results documented in sprint 123 quality_gates.md
- Regression audit complete with 0 unresolved issues
- All existing tests pass (per Sprint 123-0 quality gates checklist)
