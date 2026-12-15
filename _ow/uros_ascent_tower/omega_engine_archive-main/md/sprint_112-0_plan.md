# Sprint 112-0: Cleanup Sprint

**Source:** Sprint 112 Retrospective Action Items
**Status:** PLANNING
**Type:** Cleanup / Process Fix
**Points:** 5
**Branch:** sprint-112

---

## Sprint Goal

> Fix sprint directory path references in sprint-workflow skills and address process gaps identified in Sprint 112 retrospective.

---

## Pre-Sprint Discovery Checklist

Sprint: 112-0
Date: 2026-02-05

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-112-0-001 | `grep -r "sdlc/sprints/" .claude/skills/sprint-*/SKILL.md` | 0 matches | Mark pre-complete |
| STORY-112-0-001 | `grep -r "sdlc/sprints/" .anomalon/skills/sprint-*/SKILL.md` | 0 matches | Mark pre-complete |
| STORY-112-0-002 | `grep "BLOB.*pre.flight\|pre.flight.*BLOB" .claude/skills/sprint-execution/SKILL.md` | NOT FOUND | Estimate as planned |

**Finding:** STORY-112-0-001 is already complete. All 8 skill files (4 in `.claude/skills/`, 4 in `.anomalon/skills/`) already use `.anomalon/sprints/` paths with zero `sdlc/sprints/` references remaining. The fix was applied during or before the Sprint 112 directory rename.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source | Status |
|-------|--------|----------|-------|--------|--------|
| STORY-112-0-001 | 3 | P1 | sadc-lead | Retro Action #1: Fix sprint directory path | COMPLETE (pre-existing) |
| STORY-112-0-002 | 2 | P2 | sentinel | Retro Action #2: BLOB tracking reminder | PLANNED |

**Total: 5 points (3 pre-complete + 2 planned)**

---

## Stories

### [STORY-112-0-001] Fix Sprint Directory Path in Workflow Skills

**Status**: COMPLETE (pre-existing implementation verified)

**As a** sprint workflow user
**I want** all sprint-workflow skills to reference `.anomalon/sprints/` instead of `sdlc/sprints/`
**So that** gate bash scripts correctly locate sprint documents

#### Acceptance Criteria
- [x] All `sdlc/sprints/` references updated to `.anomalon/sprints/` (verified: 0 matches in 8 files)
- [x] Gate bash scripts use correct path (verified: `SPRINT_DIR=".anomalon/sprints/{NNN}"`)
- [x] No remaining `sdlc/sprints/` references in sprint-workflow skills (verified: grep returns 0)

#### Pre-Completion Notes
- **Discovered**: 2026-02-05 during sprint planning code audit
- **Evidence**: `grep -r "sdlc/sprints/" .claude/skills/sprint-*/SKILL.md` returns 0 matches; `grep -r ".anomalon/sprints/" .claude/skills/sprint-*/SKILL.md` returns correct references
- **Verification**: All 8 SKILL.md files across `.claude/skills/` and `.anomalon/skills/` checked

#### Test Requirements
- [ ] Test type: Manual verification (no code changes)
- [ ] Test file: N/A (prompt-only change)
- [ ] Coverage target: N/A
- [ ] **Assertion quality criteria:**
  - [x] Exact counts tested (0 matches for old path, >0 for new path)
  - [x] All claimed behaviors have corresponding assertions (grep verification)

#### Estimate
- Points: 3
- Complexity: Low (already complete)

---

### [STORY-112-0-002] BLOB Tracking Pre-Flight Check

**As a** sprint execution agent
**I want** the pre-execution gate to verify BLOB/commitment tool availability
**So that** BLOB tracking gaps (like Sprint 112's zero submissions) are caught at sprint start

Sprint 112 had zero BLOB-1/BLOB-2 submissions because the MCP tools were being wired during the sprint itself. The existing Step 6 has BLOB gates per-story, but no pre-flight check verifies the tools are reachable before execution begins.

**Files to update:**
- `.claude/skills/sprint-execution/SKILL.md` — add BLOB readiness check to Pre-Execution Gate
- `.anomalon/skills/sprint-execution/SKILL.md` — mirror the same change

#### Acceptance Criteria
- [ ] Pre-execution gate includes explicit BLOB/commitment tool readiness check
- [ ] Warning message if `submit_commitment` tool is unavailable at sprint start
- [ ] Gate does NOT hard-block (warns only) since some sprints may legitimately lack MCP access

#### Test Requirements
- [ ] Test type: Manual verification (prompt-only change)
- [ ] Test file: N/A
- [ ] Coverage target: N/A
- [ ] **Assertion quality criteria:**
  - [ ] Section exists in Pre-Execution Gate
  - [ ] Warning message text is specified

#### Technical Notes
- Add between the existing planning doc checks and the "All gates pass" message
- Use soft gate (WARNING) not hard gate (BLOCK) because BLOB tools depend on MCP server availability which is external
- Mirror change to `.anomalon/skills/sprint-execution/SKILL.md`

#### Estimate
- Points: 2
- Complexity: Low

---

## Execution Order

1. STORY-112-0-001 — Already complete (verification only)
2. STORY-112-0-002 — Add BLOB pre-flight check to sprint-execution skill

---

## Risk Assessment

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Pre-complete story may have missed edge cases | Low | Grep verification covers all files |
| BLOB soft gate too easy to ignore | Medium | Include in completion.md tracking table |

---

## Quality Gates

| Gate | Threshold |
|------|-----------|
| No `sdlc/sprints/` in sprint-workflow skills | 0 matches |
| BLOB pre-flight section exists | grep match |
| Both `.claude/` and `.anomalon/` copies in sync | Diff check |
