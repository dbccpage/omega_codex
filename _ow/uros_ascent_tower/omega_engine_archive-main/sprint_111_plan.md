# Sprint 111 Plan

**Theme:** GitHub Consolidation -- "The Master GitHub Guru"
**Date:** 2026-02-05
**Points:** 20
**Branch:** sprint-112 (combined with Sprint 112 work)
**Status:** BACKFILLED (retroactive documentation -- Sprint 111 was executed without formal planning docs)

---

## Sprint Goal

Unify all GitHub/git operations under a single `github` skill (v2.0.0) and `github-mgr` agent (v9), deprecating the separate `commit` skill and `master-github-manager` agent.

## Source

- `.anomalon/sprints/111/ooutwire_backlog.md` (O1: GitHub Consolidation Finalization)
- `.anomalon/sprints/111/github-manager/` (reference materials from Sprint 101)

---

## Sprint Backlog

| Story | Pts | Priority | Owner | Description |
|-------|-----|----------|-------|-------------|
| STORY-111-001 | 5 | P0 | developers | Merge commit skill content into github skill |
| STORY-111-002 | 3 | P0 | developers | Promote Sprint 111 playbooks to github skill |
| STORY-111-003 | 3 | P1 | developers | Integrate git_discipline policy and v2.0 markers |
| STORY-111-004 | 2 | P1 | developers | Copy agent and archive deprecated artifacts |
| STORY-111-005 | 2 | P1 | developers | Fix stale sdlc/ path references |
| STORY-111-006 | 3 | P1 | developers | Enhance service interface and Windows coverage |
| STORY-111-007 | 2 | P2 | qa | Final integration testing |

---

## Story Details

### STORY-111-001: Merge commit skill content into github skill (5 pts)

**As a** developer agent
**I want** all commit workflow content merged into the github skill
**So that** there is a single source of truth for git operations

#### Acceptance Criteria
- [x] Soviet Inspector Gate integrated into github skill
- [x] ONE COMMIT PER SPRINT policy in github skill
- [x] Autoskill check for skill changes in github skill
- [x] Windows git add patterns in github skill
- [x] commit/SKILL.md replaced with deprecation redirect

### STORY-111-002: Promote Sprint 111 playbooks to github skill (3 pts)

**As a** developer agent
**I want** recovery playbooks accessible from the github skill
**So that** common git recovery scenarios have documented solutions

#### Acceptance Criteria
- [x] All 10 recovery playbooks integrated
- [x] Quick Decision Tree included
- [x] Source attribution to Sprint 111 playbooks.md

### STORY-111-003: Integrate git_discipline policy and v2.0 markers (3 pts)

**As a** governance stakeholder
**I want** git discipline policy in canonical location with version markers
**So that** policy is discoverable and versioned

#### Acceptance Criteria
- [x] `.anomalon/policies/` directory created
- [x] git_discipline.md in canonical location
- [x] Version 2.0.0 header in github skill
- [x] github-mgr agent bumped to v9

### STORY-111-004: Copy agent and archive deprecated artifacts (2 pts)

**As a** system maintainer
**I want** github-mgr in both agent stores and old agent archived
**So that** the agent hierarchy is clean

#### Acceptance Criteria
- [x] github-mgr.md in `.claude/agents/`
- [x] master-github-manager.md moved to `_archived/`

### STORY-111-005: Fix stale sdlc/ path references (2 pts)

**As a** developer
**I want** no stale sdlc/ path references in active files
**So that** file paths resolve correctly

#### Acceptance Criteria
- [x] All `.claude/skills/` and `.anomalon/skills/` audited
- [x] Only legitimate references remain (alembic_sdlc, deprecation docs)
- [x] github-mgr.md paths updated

### STORY-111-006: Enhance service interface and Windows coverage (3 pts)

**As a** developer agent on Windows
**I want** concrete service examples and Windows-specific documentation
**So that** agent-to-agent delegation works reliably on Windows

#### Acceptance Criteria
- [x] 6 service request/response examples added
- [x] Agent-to-Agent Delegation Contract section
- [x] Windows section (Section 12) with 7 issues

### STORY-111-007: Final integration testing (2 pts)

**As a** QA reviewer
**I want** all verification checks passing
**So that** the consolidation is complete and correct

#### Acceptance Criteria
- [x] All 9 verification checks pass (see completion summary)

---

**BACKFILL NOTE:** This plan was created retroactively from `sprint_111_completion.md` and `ooutwire_backlog.md`. Sprint 111 was executed without formal planning documents, which is a PPT workflow violation.
