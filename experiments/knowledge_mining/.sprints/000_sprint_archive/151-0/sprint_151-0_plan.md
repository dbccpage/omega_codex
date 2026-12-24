--- yaml
title: sprint_151-0_plan
file_name: sprint_151-0_plan.md
file_location: ~/anomalon/anomalon_kernel/.sprints/151-0/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 151-0: Cleanup Sprint

**Source:** Sprint 151 Retrospective Action Items
**Date:** 2026-02-13

---

## Sprint Backlog

```jsonl
{"header": "sprint_151-0_backlog", "diamond_hardness": 9, "tier": "T0"}
```

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-151-0-001: Fix 15 SKILLS_ROOT test failures | 3 | P1 | developers_dev | Retro Action #1 |
| STORY-151-0-002: Resolve bedrock_genesis.py merge conflict | 2 | P2 | developers_dev | Retro Action #2 |
| STORY-151-0-003: Audit stale .anomalon/ comment references | 2 | P3 | developers_dev | Retro Action #3 |

**Total:** 7 points

---

## Stories

### [STORY-151-0-001] Fix 15 SKILLS_ROOT Test Failures in test_agents_mcp.py

**As a** test quality enforcer
**I want** all `SKILLS_ROOT` patch targets updated to `SKILL_ROOTS_ORDERED`
**So that** the full test suite passes without pre-existing attribute errors

#### Files to Fix

| File | Class | Count | Violation | Fix |
|------|-------|-------|-----------|-----|
| tests/test_agents_mcp.py | TestSkillsList | 2 | Patches `skills.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |
| tests/test_agents_mcp.py | TestSkillsGet | 2 | Patches `skills.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |
| tests/test_agents_mcp.py | TestSkillsRender | 3 | Patches `templating.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |
| tests/test_agents_mcp.py | TestSkillsScaffold | 3 | Patches `skills.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |
| tests/test_agents_mcp.py | TestErrorMessageSanitization | 3 | Patches `templating.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |
| tests/test_agents_mcp.py | TestTemplateInjectionPrevention | 2 | Patches `templating.SKILLS_ROOT` (removed) | Patch `SKILL_ROOTS_ORDERED` |

#### Acceptance Criteria
- [ ] All 15 previously failing tests pass
- [ ] No regressions in other test_agents_mcp.py tests
- [ ] Tests patch correct module-level variable

---

### [STORY-151-0-002] Resolve bedrock_genesis.py Merge Conflict

**As a** kernel developer
**I want** the bedrock_genesis.py merge conflict resolved
**So that** the conftest workaround can be removed

#### Changes
- [ ] Investigate bedrock_genesis.py conflict markers
- [ ] Resolve conflict preserving correct invariant logic
- [ ] Remove conftest workaround if applicable
- [ ] Verify invariant tests pass

#### Acceptance Criteria
- [ ] No conflict markers in bedrock_genesis.py
- [ ] All invariant/ tests pass
- [ ] conftest workaround documented or removed

---

### [STORY-151-0-003] Audit Stale .anomalon/ Comment References

**As a** codebase maintainer
**I want** stale `.anomalon/` path references in comments and docstrings updated
**So that** developer guidance points to correct kernel paths

#### Changes
- [ ] Search for `.anomalon/` in Python comments and docstrings
- [ ] Update references to `anomalon_kernel/` equivalents where applicable
- [ ] Leave historical references in witness docs and changelogs untouched

#### Acceptance Criteria
- [ ] No misleading path references in active code
- [ ] Historical docs preserved
- [ ] Ruff lint passes on changed files

---
