# Sprint 108-0 Kickoff: Cleanup Sprint

**Date:** 2026-02-05
**Theme:** Sprint 108 Process Gaps
**Facilitator:** Blackrod
**Type:** Cleanup Sprint
**Sprint Duration:** Lightweight (documentation + 3 line fixes)

---

## Context

Sprint 108-0 addresses 4 action items from the Sprint 108 retrospective. Pre-sprint discovery found 1 story pre-complete (secretary frontmatter already exists), reducing active work to 3 stories / 6 points.

**Prior Sprint:** Sprint 108 (MCP Restoration + Orchestration) -- delivered 20/20 points. Retrospective identified process gaps around BLOB tracking, asyncio compatibility, and directory documentation.

---

## Sprint Goal

> Close process gaps from Sprint 108: add per-story BLOB enforcement, fix asyncio compatibility, and document directory conventions.

---

## What We're Building

### 1. Per-Story BLOB Enforcement (2 pts) -- STORY-108-0-001
**Why:** Per-story BLOB tracking has been an unfulfilled action item since Sprint 107. The sprint-execution skill documents the requirement but doesn't enforce it.
**Output:** Strengthened gate logic in sprint-execution SKILL.md.

### 2. Secretary Agent Frontmatter (0 pts) -- STORY-108-0-002
**Status:** PRE-COMPLETE. All 3 secretary agents already have YAML frontmatter.

### 3. Asyncio Pattern Audit (2 pts) -- STORY-108-0-003
**Why:** 3 test files use deprecated `asyncio.get_event_loop()` which fails on Python 3.14.
**Output:** Fix 3 occurrences in stress/e2e tests.

### 4. Directory Conventions (2 pts) -- STORY-108-0-004
**Why:** Sprint 108 required 2 user corrections about `.anomalon/` vs `.claude/` paths.
**Output:** New "Directory Conventions" section in CLAUDE.md.

---

## Execution Order

```
Phase 1: STORY-108-0-001 (BLOB enforcement) -- documentation
Phase 2: STORY-108-0-003 (asyncio audit) -- code changes
Phase 3: STORY-108-0-004 (directory conventions) -- documentation
Done:    STORY-108-0-002 (pre-complete)
```

---

## Exit Criteria

- [ ] Per-story BLOB enforcement documented with hard gate logic
- [ ] Zero `asyncio.get_event_loop()` in `tests/` directory
- [ ] CLAUDE.md has Directory Conventions section

---

## Team Assignments

| Agent | Stories |
|-------|---------|
| scrum_master | 108-0-001 |
| qa_dev | 108-0-003 |
| sadc-lead | 108-0-004 |

---

*Sprint 108-0 kicked off. Lightweight cleanup before Sprint 109.*
