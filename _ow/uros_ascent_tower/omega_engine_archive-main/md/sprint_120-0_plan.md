# Sprint 120-0: Cleanup Sprint

**Source:** Sprint 120 Retrospective Action Items
**Type:** Tech Debt Cleanup
**Points:** 10
**Stories:** 5
**Date:** 2026-02-06

---

## Sprint Goal

> Address action items from Sprint 120 retrospective: fix weak assertions, resolve pre-existing lint issues, and document SprintEvent API patterns.

---

## Pre-Sprint Discovery Checklist

Sprint: 120-0
Date: 2026-02-06

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-120-0-001 | Process story -- no code | N/A | Verified by Sprint 121 PPT docs |
| STORY-120-0-002 | GitHub skill branch hygiene section | EXISTS (Step 4) | Verify enforcement is adequate |
| STORY-120-0-003 | `tests/test_sbe_dispatcher.py:115` | `assert len(results) >= 1` confirmed weak | Fix to bounded assertion |
| STORY-120-0-004 | `backend/education/pipeline.py` imports | 2 unused: `PhaseResult`, `PhaseStatus` | Remove unused imports |
| STORY-120-0-004 | `mcp_servers/agents_mcp/event_spine.py` | No unused imports found | Verify mypy passes |
| STORY-120-0-005 | `SprintEvent.create()` in sprint_events.py | 2 engines use `.create()`, 2 use constructor | Document or unify |

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-120-0-001: Restore PPT workflow discipline | 1 | P0 | scrum_master | Retro AI-001 |
| STORY-120-0-002: Fix branch hygiene documentation | 1 | P1 | github-mgr | Retro AI-002 |
| STORY-120-0-003: Fix weak assertion in test_sbe_dispatcher.py | 2 | P2 | developer | Retro AI-003 |
| STORY-120-0-004: Fix pre-existing local_ci issues | 3 | P2 | developer | Retro AI-004 |
| STORY-120-0-005: Document SprintEvent constructor vs .create() | 3 | P3 | developer | Retro AI-005 |

---

### [STORY-120-0-001] Restore PPT Workflow Discipline (1 pt, P0)

**As a** scrum master
**I want** Sprint 121 to follow the full PPT workflow
**So that** BLOB calibration and Soviet Inspector gates are enforced

**Acceptance Criteria:**
- [ ] Sprint 121 uses `/sprint-planning` -> `/sprint-review` -> `/sprint-execution` -> `/sprint-retrospective`
- [ ] No implementation work begins before review.md exists with APPROVED status

**Test Requirements:**
- [ ] Test type: process verification
- [ ] Verified by: Sprint 121's existence of all PPT docs (kickoff.md, quality_gates.md, sprint_121_plan.md, review.md, completion.md, retrospective.md)
- [ ] No code assertions -- this is a process story

**Technical Notes:**
- This is a process story, not a code story
- Verified retroactively when Sprint 121 completes with full PPT workflow
- Sprints 119 and 120 both bypassed PPT -- this must not continue

**Estimate:** 1 pt, Low complexity

---

### [STORY-120-0-002] Fix Branch Hygiene Documentation (1 pt, P1)

**As a** developer
**I want** branch-sprint matching enforced before implementation
**So that** commits don't land on wrong branches

**Acceptance Criteria:**
- [ ] GitHub skill Step 4 (Branch Hygiene) already documents verification -- confirm it is adequate
- [ ] Sprint execution skill Step 4 includes: "Before starting sprint work, verify `git branch --show-current` matches `sprint-{N}`"
- [ ] Branch-sprint mismatch warning is documented as SOFT WARNING (not hard block)

**Test Requirements:**
- [ ] Test type: documentation review
- [ ] Verified by: reading github skill and sprint-execution skill for branch hygiene sections
- [ ] No code assertions -- this is a documentation story

**Technical Notes:**
- The github skill already has Step 4 Branch Hygiene in sprint-execution
- Sprint 120 committed to sprint-119 branch despite this documentation existing
- Root cause: enforcement is advisory, not blocking. Document this limitation.

**Estimate:** 1 pt, Low complexity

---

### [STORY-120-0-003] Fix Weak Assertion in test_sbe_dispatcher.py (2 pts, P2)

**As a** QA engineer
**I want** the dispatcher test to use a bounded assertion instead of `>= 1`
**So that** the Soviet Inspector passes clean

**Acceptance Criteria:**
- [ ] `tests/test_sbe_dispatcher.py:115` changed from `assert len(results) >= 1` to bounded check
- [ ] Soviet Inspector passes on test_sbe_dispatcher.py (exit code 0)
- [ ] Test still validates cancellation behavior correctly

**Test Requirements:**
- [ ] Test type: unit (modification of existing test)
- [ ] Test file: `tests/test_sbe_dispatcher.py`
- [ ] **Assertion quality criteria:**
  - [ ] Bounded assertion: `assert 1 <= len(results) < 5` (not all 5 claims complete due to cancellation)
  - [ ] Soviet Inspector exit code 0 on test_sbe_dispatcher.py
  - [ ] No tautological assertions

**Technical Notes:**
- Code audit finding: `test_cancellation_on_critical_break()` dispatches 5 claims with `max_concurrency=1` and `distance_threshold=0.0001` (forces violations)
- With cancel_on_critical=True and sequential execution, expect 1-2 results (first completes, cancel_event set)
- The assertion should verify cancellation worked: `assert 1 <= len(results) < 5`
- Existing assertion `assert any(r.violated for r in results)` on line 116 is fine

**Estimate:** 2 pts, Low complexity

---

### [STORY-120-0-004] Fix Pre-Existing local_ci Issues (3 pts, P2)

**As a** developer
**I want** local_ci.py lint checks to pass on all project files
**So that** CI gates are green

**Acceptance Criteria:**
- [ ] `backend/education/pipeline.py` unused imports removed (`PhaseResult`, `PhaseStatus`)
- [ ] `mcp_servers/agents_mcp/event_spine.py` mypy errors resolved (if any exist)
- [ ] `ruff check backend/education/pipeline.py` passes with 0 errors
- [ ] `ruff check mcp_servers/agents_mcp/event_spine.py` passes with 0 errors

**Test Requirements:**
- [ ] Test type: lint/type verification
- [ ] Verification commands: `ruff check` and `py -3.12 -m mypy` on fixed files
- [ ] **Assertion quality criteria:**
  - [ ] Ruff lint: 0 errors on `backend/education/pipeline.py`
  - [ ] Ruff lint: 0 errors on `mcp_servers/agents_mcp/event_spine.py`
  - [ ] mypy: 0 errors on fixed files

**Technical Notes:**
- Code audit found: `PhaseResult` and `PhaseStatus` imported but unused in `pipeline.py`
- Code audit found: `event_spine.py` has NO unused imports (all imports verified used)
- The event_spine.py mypy issue may be attr-defined errors from dynamic attribute access -- needs investigation during execution
- These are pre-existing issues, not introduced by Sprint 120

**Estimate:** 3 pts, Medium complexity

---

### [STORY-120-0-005] Document SprintEvent Constructor vs .create() (3 pts, P3)

**As a** developer
**I want** clear documentation on SprintEvent constructor vs .create() usage
**So that** future engines don't hit the same mypy arg-type confusion

**Acceptance Criteria:**
- [ ] Docstring on `SprintEvent.create()` explains when to use it vs constructor
- [ ] Or deprecate `.create()` in favor of direct constructor if it adds no value
- [ ] Inline documentation explaining the kwargs pattern difference

**Test Requirements:**
- [ ] Test type: documentation + optional code change
- [ ] Test file: N/A (docstring changes don't need tests)
- [ ] If `.create()` is deprecated: verify no callers remain

**Technical Notes:**
- Code audit finding: `SprintEvent.create()` accepts `**metadata` kwargs, constructor accepts `metadata: dict`
- `.create()` used by: `lambda_commit.py`, `diamond_press.py`
- Constructor used by: `sbe.py`, `sbe_dispatcher.py`
- The difference is syntactic: `.create(**meta)` vs constructor `metadata=dict(meta)`
- `.create()` auto-fills `timestamp` but the constructor's default does the same
- Recommendation: deprecate `.create()` and standardize on constructor (simpler, no kwargs confusion)

**Estimate:** 3 pts, Medium complexity

---

## Quality Gates

| Gate | Criteria | Threshold | Stories |
|------|----------|-----------|---------|
| G1 | Ruff lint | 0 errors on modified files | 003, 004 |
| G2 | Soviet Inspector | Exit code 0 on test_sbe_dispatcher.py | 003 |
| G3 | mypy | 0 errors on modified files | 004, 005 |
| G4 | Tests pass | All existing tests still pass | 003 |
| G5 | PPT docs exist | Sprint 121 follows full workflow | 001 |

---

## Verification

| Check | Command | Expected |
|-------|---------|----------|
| Ruff on pipeline.py | `ruff check backend/education/pipeline.py` | 0 errors |
| Ruff on event_spine.py | `ruff check mcp_servers/agents_mcp/event_spine.py` | 0 errors |
| Soviet Inspector | `python scripts/test_quality_inspector.py tests/test_sbe_dispatcher.py` | Exit code 0 |
| Tests pass | `pytest tests/test_sbe_dispatcher.py -v` | All pass |
| mypy on sprint_events | `py -3.12 -m mypy backend/engine_lib/events/sprint_events.py` | 0 errors |
