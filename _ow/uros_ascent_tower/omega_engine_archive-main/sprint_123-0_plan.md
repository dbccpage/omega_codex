# Sprint 123-0: Cleanup Sprint

**Source:** Sprint 123 Retrospective Action Items
**Date:** 2026-02-07
**Branch:** `sprint-124` (current working branch)
**Points:** 8

## Sprint Goal

Address the 3 action items from Sprint 123 retrospective: integrate post-merge CI into sprint execution workflow, verify mypy on sprint-123-modified files, and audit sprint-124 commit for additional regressions.

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-123-0-001: Add post-merge CI to sprint execution workflow | 3 | P0 | process | Retro AI-001 |
| STORY-123-0-002: Run mypy verification on sprint 123 files | 2 | P1 | qa | Retro AI-002 |
| STORY-123-0-003: Audit sprint-124 commit for additional regressions | 3 | P1 | qa | Retro AI-003 |

## Pre-Sprint Discovery

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-123-0-001 | `grep -F "post-merge" .claude/skills/sprint-execution/skill.md` | NOT FOUND | Skill needs update |
| STORY-123-0-001 | `grep "post-merge" CLAUDE.md` | EXISTS | Already documented in CI section |
| STORY-123-0-001 | `grep "post-merge" scripts/local_ci.py` | EXISTS | Subcommand already implemented (STORY-123-006) |
| STORY-123-0-002 | `py -3.12 -m mypy --version` | 1.19.1 available | Run as planned |
| STORY-123-0-003 | `git log --oneline 634ff937` | Commit exists | Audit as planned |

## Story Details

### STORY-123-0-001: Add post-merge CI to sprint execution workflow (3 pts, P0)

**As a** sprint orchestrator
**I want** the sprint execution skill to include a mandatory `local_ci.py post-merge` step after merges
**So that** regressions like the sprint-124 overwrite are caught immediately

**Acceptance Criteria:**
- [ ] `.claude/skills/sprint-execution/skill.md` includes post-merge verification step
- [ ] Step is documented as MANDATORY after any merge/rebase operation
- [ ] Step references `python scripts/local_ci.py post-merge` command
- [ ] CLAUDE.md sprint workflow section already references post-merge check (verified pre-existing)

**Test Requirements:**
- [ ] Test type: process verification (skill file content validation)
- [ ] Test file: N/A (verified by skill file content audit)
- [ ] Coverage target: N/A
- [ ] Assertion quality criteria:
  - [ ] Skill file contains "post-merge" keyword
  - [ ] Skill file marks post-merge step as MANDATORY
  - [ ] Step appears after merge/rebase steps in the workflow

**Technical Notes:**
- `scripts/local_ci.py post-merge` already implemented (Sprint 123, STORY-123-006)
- CLAUDE.md CI section already documents the command
- The gap is that `.claude/skills/sprint-execution/skill.md` does not reference post-merge
- Need to add a step after any merge/rebase operation in the sprint execution workflow

**Files to modify:**
- `.claude/skills/sprint-execution/skill.md`

---

### STORY-123-0-002: Run mypy verification on sprint 123 files (2 pts, P1)

**As a** developer
**I want** mypy to run on all sprint-123-modified engine files
**So that** type safety is confirmed

**Acceptance Criteria:**
- [ ] `mypy backend/engines/` passes (or known issues documented)
- [ ] `mypy mcp_servers/` passes (or known issues documented)
- [ ] Results captured in sprint 123 quality_gates.md status column

**Test Requirements:**
- [ ] Test type: verification (run mypy, document results)
- [ ] Test file: N/A (mypy output captured in quality_gates.md)
- [ ] Coverage target: N/A
- [ ] Assertion quality criteria:
  - [ ] mypy exit code captured for each directory
  - [ ] Any errors documented with file:line references
  - [ ] Known issues tagged as pre-existing vs sprint-introduced

**Technical Notes:**
- mypy 1.19.1 available
- Sprint 123 modified: backend/engines/ (sbe.py, sbe_detector.py, sbe_embedder.py, cognition_defender.py, content_gates.py, task_router.py, local_inference.py, diamond_press_content.py, __init__.py)
- Sprint 123 modified: mcp_servers/agents_mcp/workflow/handlers/uow.py
- Goal is to run and document, not necessarily fix all pre-existing type issues

**Files to modify:**
- `.anomalon/sprints/123/quality_gates.md` (update with mypy results)

---

### STORY-123-0-003: Audit sprint-124 commit for additional regressions (3 pts, P1)

**As a** quality enforcer
**I want** the bulk sprint-124 commit (`634ff937`) audited for other overwritten sprint-123 changes
**So that** no silent regressions remain

**Acceptance Criteria:**
- [ ] Diff sprint-123 final state against sprint-124 for all 19 files from sprint 123
- [ ] Any additional regressions identified and fixed
- [ ] Audit results documented in `.anomalon/sprints/123-0/regression_audit.md`

**Test Requirements:**
- [ ] Test type: audit (diff analysis + test verification)
- [ ] Test file: N/A (audit documented in regression_audit.md)
- [ ] Coverage target: N/A
- [ ] Assertion quality criteria:
  - [ ] Every file from sprint 123 completion.md diffed
  - [ ] Each diff categorized: intentional change vs regression
  - [ ] Already-fixed regressions (__init__.py, test_task_router.py) confirmed resolved
  - [ ] Full test suite passes after audit

**Technical Notes:**
- Sprint 123 changed 19 files (per completion.md)
- 2 regressions already found and fixed during retrospective: `__init__.py` and `test_task_router.py`
- Audit compares sprint-123 branch tip against sprint-124 commit `634ff937`
- Use `git diff <sprint-123-merge-commit> 634ff937 -- <file>` for each file

**Files to create:**
- `.anomalon/sprints/123-0/regression_audit.md`

---

## Execution Order

```
Phase 1 (parallel): STORY-123-0-002 + STORY-123-0-003
Phase 2 (sequential): STORY-123-0-001 (after audit confirms no further regressions)
```

## Quality Gates

| Gate | Threshold |
|------|-----------|
| mypy | Results documented (pass or known issues) |
| pytest | All existing tests pass (95+) |
| Regression audit | 0 unresolved regressions |
| Skill file updated | post-merge step in sprint-execution skill |

## Execution Notes

- This cleanup sprint executes on the current `sprint-124` branch
- STORY-123-0-001 regression fix (engine registrations + tier tests) already applied during retrospective
- No new test files expected -- this is a verification/documentation sprint
