# Sprint 114-0: Cleanup Sprint

**Source:** Sprint 114 Retrospective Action Items
**Date:** 2026-02-06
**Type:** Tech Debt Cleanup
**Points:** 10

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-114-0-001: Merge sprint-113 branch to main | 3 | P1 | github-mgr | Retro Action #1 |
| STORY-114-0-002: Document phantom sprint anti-pattern | 2 | P2 | sprint-planning | Retro Action #2 |
| STORY-114-0-003: Update plan templates for minimum test counts | 2 | P3 | sprint-planning | Retro Action #3 |
| STORY-114-0-004: Verify PipelineAgentInvoker wiring in pipeline.py | 3 | P2 | education pipeline | Retro Action #4 |

---

## Stories

### STORY-114-0-001: Merge sprint-113 branch to main

**As a** developer
**I want** the sprint-113 branch merged to main via PR
**So that** the shared branch (sprints 113/114/115) is properly integrated and future sprints can branch from clean main

#### Acceptance Criteria
- [ ] PR created from sprint-113 to main
- [ ] All tests pass on the branch
- [ ] PR squash-merged to main
- [ ] sprint-113 branch deleted after merge
- [ ] Local main updated

#### Technical Notes
- sprint-113 branch contains work from sprints 113, 113-0, 114, and 115
- Use `gh pr create` then `gh pr merge --squash --delete-branch`
- Going forward, enforce one branch per sprint

#### Estimate
- Points: 3
- Complexity: Medium (shared branch, multiple sprints of work)

---

### STORY-114-0-002: Document phantom sprint anti-pattern

**As a** sprint planner
**I want** the phantom sprint anti-pattern documented in the sprint-planning skill
**So that** future sprints are executed in order and the pattern is avoided

#### Acceptance Criteria
- [ ] New section added to `.claude/skills/sprint-planning/SKILL.md`
- [ ] Documents what a phantom sprint is (planned/reviewed but not executed)
- [ ] Documents the consequences (out-of-order execution, confusion about code ownership)
- [ ] Documents prevention (execute sprints in order, or formally cancel/defer)
- [ ] References Sprint 114 as the source incident

#### Technical Notes
- Add after the "Cleanup Sprint Nomenclature" section
- Keep concise -- 15-20 lines max

#### Estimate
- Points: 2
- Complexity: Low

---

### STORY-114-0-003: Update plan templates for minimum test counts

**As a** sprint planner
**I want** plan templates to use "minimum N tests" instead of exact counts
**So that** plan verification sections don't claim inaccurate counts when actual tests exceed estimates

#### Acceptance Criteria
- [ ] Sprint planning skill updated with guidance on test count language
- [ ] Template verification section uses "minimum N tests" phrasing
- [ ] References Sprint 114 example (planned 29, delivered 47)

#### Technical Notes
- Update the "Verification" section template in sprint-planning skill
- Simple text change -- no code modifications

#### Estimate
- Points: 2
- Complexity: Low

---

### STORY-114-0-004: Verify PipelineAgentInvoker wiring in pipeline.py

**As a** education pipeline developer
**I want** PipelineAgentInvoker verified as wired into pipeline.py
**So that** the pipeline can invoke real agents through all 5 phases

#### Acceptance Criteria
- [ ] Verify `pipeline.py` uses `PipelineAgentInvoker` as phase_handler
- [ ] If not wired, implement the integration
- [ ] All 5 phases (OUTLINE, EXPAND, COMPRESS, VALIDATE, VERIFY) callable via invoker
- [ ] Existing pipeline tests still pass

#### Technical Notes
- Sprint 115 already delivered phases 4 and 5 (validate, verify)
- Sprint 114 L1-001 created the invoker but deferred wiring
- Check if Sprint 115 already wired this (commit `e934b31d`)
- If already done, mark as pre-complete with verification evidence

#### Estimate
- Points: 3
- Complexity: Medium (integration across multiple modules)
