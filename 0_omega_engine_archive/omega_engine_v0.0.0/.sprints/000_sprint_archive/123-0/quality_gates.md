# Sprint 123-0 Quality Gates

**Date:** 2026-02-07
**Sprint:** "Clean Slate Cleanup"

## Quality Gate Checklist

| Gate | Threshold | Status | Notes |
|------|-----------|--------|-------|
| mypy backend/engines/ | Results documented | PENDING | |
| mypy mcp_servers/ | Results documented | PENDING | |
| pytest | All existing tests pass | PENDING | See Verification Commands section |
| Regression audit | 0 unresolved regressions | PENDING | |
| Sprint execution skill | Contains post-merge step | PENDING | |
| CLAUDE.md | References post-merge (pre-existing) | PASS | Verified during discovery |

## Story-Level Gates

| Story | Gate | Threshold | Status |
|-------|------|-----------|--------|
| STORY-123-0-001 | Skill file content | "post-merge" present + MANDATORY | PENDING |
| STORY-123-0-002 | mypy output | Captured in sprint 123 quality_gates.md | PENDING |
| STORY-123-0-003 | Diff audit | All 19 files checked, 0 unresolved | PENDING |

## Verification Commands

```bash
# STORY-123-0-001: Verify skill updated
grep -c "post-merge" .claude/skills/sprint-execution/SKILL.md

# STORY-123-0-002: Run mypy
py -3.12 -m mypy backend/engines/
py -3.12 -m mypy mcp_servers/

# STORY-123-0-003: Verify tests pass after audit
py -3.12 -m pytest tests/test_cognition_defender.py tests/test_task_router.py tests/test_local_inference.py tests/test_diamond_press_content.py tests/test_engine_imports.py tests/test_local_ci_postmerge.py -v
```
