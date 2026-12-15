# Sprint 108-0: Cleanup Sprint

**Start Date:** 2026-02-05
**Theme:** Sprint 108 Process Gaps
**Status:** PLANNING
**Type:** Cleanup (Tech Debt + Process)
**Points:** 6
**Source:** Sprint 108 Retrospective Action Items

---

## Sprint Goal

> Close process gaps from Sprint 108: add per-story BLOB enforcement, fix asyncio compatibility, and document directory conventions.

---

## Carryover Context

Sprint 108 (MCP Restoration + Orchestration) delivered 20/20 points with 94 tests. The retrospective identified 4 action items. Pre-sprint discovery found:

- STORY-108-0-002 (Secretary frontmatter) is **pre-complete** -- all 3 secretary agents already have YAML frontmatter in `.claude/agents/`
- 3 `asyncio.get_event_loop()` occurrences found in `tests/stress/` and `tests/e2e/`

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-108-0-001 | 2 | P1 | scrum_master | Retro Action #1 (repeat from 107) |
| STORY-108-0-002 | 0 | -- | -- | Pre-complete (verified during discovery) |
| STORY-108-0-003 | 2 | P2 | qa_dev | Retro Action #3 |
| STORY-108-0-004 | 2 | P2 | sadc-lead | Retro Action #4 |

**Total: 6 points** (1 story pre-complete at 0 points)

---

## Stories

### STORY-108-0-001: Per-Story BLOB Enforcement Documentation (2 pts)

**As a** Scrum Master
**I want** the sprint-execution skill to have a clear per-story BLOB enforcement checklist
**So that** calibration data is always generated during sprint execution

#### Acceptance Criteria

- [ ] Add enforcement checklist to sprint-execution SKILL.md Step 3.7 with explicit gate logic
- [ ] Document that stories without BLOB-2 submission cannot be marked DONE
- [ ] Add a "BLOB Tracking" column to the story completion table template
- [ ] Add reminder note in Step 6 (Story Lifecycle) referencing Step 3.7

#### Test Requirements

- [ ] Test type: manual review (documentation change)
- [ ] Test file: N/A (skill documentation only)
- [ ] Coverage target: N/A
- [ ] **Assertion quality criteria:**
  - [ ] Gate logic is machine-readable (IF/THEN format)
  - [ ] Enforcement is clear and unambiguous
  - [ ] No vague language ("should", "consider") -- use "MUST"

#### Technical Notes

This has been a recurring action item since Sprint 107. The sprint-execution skill's Step 3.7 documents the requirement but uses non-enforceable language. This story strengthens the wording to make it a hard gate, consistent with Step 6.5 (Soviet Inspector).

**Files to modify:**
- `.claude/skills/sprint-execution/SKILL.md` (Steps 3.7 and 6)

#### Estimate

- Points: 2
- Complexity: Low (documentation only)

---

### STORY-108-0-002: Secretary Agent Frontmatter Verification (0 pts)

**Status:** COMPLETE (pre-existing implementation verified)

#### Acceptance Criteria

- [x] Verify if `secretary_cc.md`, `secretary_sadc.md`, `secretary_uc.md` exist (verified: `.claude/agents/secretary_cc.md`)
- [x] All 3 have YAML frontmatter with name and description (verified: all have `---` blocks with name, description, model fields)

#### Pre-Completion Notes

- **Discovered:** 2026-02-05 during sprint planning code audit
- **Evidence:** `head -5 .claude/agents/secretary_{cc,sadc,uc}.md` shows frontmatter present
- **Verification:** All 3 files have `name`, `description`, and `model` fields in YAML block

---

### STORY-108-0-003: Asyncio Pattern Audit in Test Files (2 pts)

**As a** developer
**I want** all test files to use `asyncio.run()` instead of deprecated `asyncio.get_event_loop()`
**So that** tests pass on Python 3.14 without RuntimeError

#### Acceptance Criteria

- [ ] Replace `asyncio.get_event_loop()` in `tests/stress/test_pool_exhaustion.py:351`
- [ ] Replace `asyncio.get_event_loop()` in `tests/e2e/test_watch_command.py:181,189`
- [ ] Verify no other `get_event_loop` occurrences remain in `tests/`
- [ ] Tests still pass after changes

#### Test Requirements

- [ ] Test type: integration (run affected test files)
- [ ] Test file: `tests/stress/test_pool_exhaustion.py`, `tests/e2e/test_watch_command.py`
- [ ] Coverage target: existing tests continue to pass
- [ ] **Assertion quality criteria:**
  - [ ] Grep confirms zero `get_event_loop` in tests/ after fix
  - [ ] Affected tests produce same results with `asyncio.run()`

#### Technical Notes

Python 3.14 removed `asyncio.get_event_loop()` implicit loop creation. The fix is straightforward:
- For `loop.time()`: Use `asyncio.get_running_loop().time()` inside async context, or `time.monotonic()` in sync context
- For `loop.run_until_complete()`: Use `asyncio.run()`

**Files to modify:**
- `tests/stress/test_pool_exhaustion.py` (line 351)
- `tests/e2e/test_watch_command.py` (lines 181, 189)

#### Estimate

- Points: 2
- Complexity: Low (3 line replacements + verification)

---

### STORY-108-0-004: Directory Conventions in CLAUDE.md (2 pts)

**As a** developer
**I want** CLAUDE.md to document the `.anomalon/` vs `.claude/` directory purposes
**So that** future sprints reference the correct paths for agents, skills, and sprints

#### Acceptance Criteria

- [ ] Add "Directory Conventions" section to CLAUDE.md
- [ ] Document `.anomalon/agents/` as primary agent store (~160 agents)
- [ ] Document `.claude/agents/` as secondary (Claude Code agents, ~29)
- [ ] Document `.anomalon/skills/` as MCP skills (agent invocations)
- [ ] Document `.claude/skills/` as Claude Code slash-command skills
- [ ] Document `.anomalon/sprints/` as sprint artifact directory
- [ ] Include table format for quick reference

#### Test Requirements

- [ ] Test type: manual review (documentation change)
- [ ] Test file: N/A
- [ ] Coverage target: N/A
- [ ] **Assertion quality criteria:**
  - [ ] All directory paths are absolute from repo root
  - [ ] Agent counts match actual file counts (verify with `ls | wc -l`)
  - [ ] No ambiguous language about which directory is "primary"

#### Technical Notes

Sprint 108 execution required 2 user corrections about directory paths. The sprint plan said ".claude/agents/" was primary but user corrected to ".anomalon/agents/". This section prevents future confusion.

**Files to modify:**
- `CLAUDE.md`

#### Estimate

- Points: 2
- Complexity: Low (documentation only)

---

## Dependencies

| Dependency | Status | Notes |
|------------|--------|-------|
| Sprint 108 complete | Complete | Retrospective written |
| sprint-execution SKILL.md | Available | For STORY-108-0-001 |
| test files | Available | For STORY-108-0-003 |
| CLAUDE.md | Available | For STORY-108-0-004 |

---

## Exit Criteria

- [ ] Per-story BLOB enforcement documented with hard gate logic
- [ ] Zero `asyncio.get_event_loop()` in `tests/` directory
- [ ] CLAUDE.md has Directory Conventions section
- [ ] All 3 active stories complete (108-0-002 pre-complete)

---

## Pre-Sprint Discovery Checklist

Sprint: 108-0
Date: 2026-02-05

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-108-0-001 | Step 3.7 in sprint-execution SKILL.md | EXISTS but weak enforcement | Strengthen wording |
| STORY-108-0-002 | `ls .anomalon/agents/secretary*.md` | NOT FOUND in .anomalon | Checked .claude/agents/ |
| STORY-108-0-002 | `head -5 .claude/agents/secretary_*.md` | FRONTMATTER EXISTS | Mark pre-complete |
| STORY-108-0-003 | `grep get_event_loop tests/` | 3 occurrences (stress, e2e) | Fix 3 files |
| STORY-108-0-004 | `grep "Directory Conventions" CLAUDE.md` | NOT FOUND | Create new section |

---

## Approval

| Role | Status |
|------|--------|
| Scrum Master | Pending |
| Blackrod | Pending |
| SADC Lead | Pending |

---

*Sprint 108-0: Closing process gaps before Sprint 109.*
