# Sprint 111-0: Cleanup Sprint

**Source:** Sprint 111 Retrospective Action Items
**Date:** 2026-02-06
**Points:** 10
**Branch:** sprint-112 (combined -- pending next branch creation)
**Type:** Tech Debt Cleanup

---

## Sprint Goal

Address action items from Sprint 111 retrospective: fix pre-existing weak test assertions and improve PPT skip detection.

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-111-0-001: Fix 21 weak assertions in test_mcp_handlers.py | 3 | P2 | developers | Retro AI-001 |
| STORY-111-0-002: Add PPT skip detection to sprint-execution skill | 5 | P1 | developers | Retro AI-002 |
| STORY-111-0-003: Document BLOB enforcement gap from PPT bypass | 2 | P2 | developers | Retro AI-003 |

---

## Story Details

### STORY-111-0-001: Fix 21 weak assertions in test_mcp_handlers.py (3 pts)

**As a** quality-focused developer
**I want** all weak `assert len(result) >= 1` patterns in test_mcp_handlers.py replaced
**So that** the Soviet Inspector passes on all test files

#### Acceptance Criteria
- [ ] All 21 `assert len(result) >= 1` replaced with exact counts or truthy checks
- [ ] Soviet Inspector passes on tests/test_mcp_handlers.py
- [ ] All tests still pass after assertion changes

#### Test Requirements
- [ ] Test type: unit (self-testing -- fix assertions in existing tests)
- [ ] Test file: tests/test_mcp_handlers.py
- [ ] Coverage target: no regression
- [ ] Assertion quality criteria:
  - [ ] Exact counts tested where deterministic
  - [ ] Truthy checks (`assert result`) where count is non-deterministic
  - [ ] No `>= 1` or `>= 0` patterns remain

#### Technical Notes
- Pre-existing issue, not introduced by Sprint 111
- 21 violations all in one file, all same pattern

#### Estimate
- Points: 3
- Complexity: Low

---

### STORY-111-0-002: Add PPT skip detection to sprint-execution skill (5 pts)

**As a** governance stakeholder
**I want** the sprint-execution skill to detect when work is being done without formal planning docs
**So that** informal sprints like Sprint 111 are flagged in real time rather than discovered during retrospective

#### Acceptance Criteria
- [ ] sprint-execution skill includes a "PPT bypass detection" advisory
- [ ] When sprint folder exists but planning docs are missing, emit warning
- [ ] Warning is advisory (not blocking) to avoid breaking emergency work
- [ ] Documentation includes guidance on marking sprints as "INFORMAL"

#### Test Requirements
- [ ] Test type: manual verification (skill content review)
- [ ] Test file: N/A (prompt engineering)
- [ ] Coverage target: N/A
- [ ] Assertion quality criteria: N/A

#### Technical Notes
- This is prompt engineering, not code
- The detection should fire at commit-time when sprint-scoped files change
- Consider adding to the github skill's commit section as well

#### Estimate
- Points: 5
- Complexity: Medium

---

### STORY-111-0-003: Document BLOB enforcement gap from PPT bypass (2 pts)

**As a** calibration system maintainer
**I want** the BLOB tracking gap documented and the enforcement loop tightened
**So that** future informal sprints still generate some calibration data

#### Acceptance Criteria
- [ ] sprint-execution skill documents that BLOB tracking depends on formal execution workflow
- [ ] Note added that PPT bypass = zero calibration data
- [ ] Recommendation added for lightweight BLOB submission even for informal sprints

#### Test Requirements
- [ ] Test type: manual verification (skill content review)
- [ ] Test file: N/A (prompt engineering)
- [ ] Coverage target: N/A
- [ ] Assertion quality criteria: N/A

#### Technical Notes
- This is a symptom of STORY-111-0-002 (PPT skip)
- Could be addressed by a "lightweight BLOB" pattern for informal sprints
- Currently: BLOB requires sprint_id + agent_code + task_code -- all assume formal sprint structure

#### Estimate
- Points: 2
- Complexity: Low
