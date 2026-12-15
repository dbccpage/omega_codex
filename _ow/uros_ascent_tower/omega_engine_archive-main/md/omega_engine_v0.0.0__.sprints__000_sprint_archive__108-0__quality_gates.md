# Sprint 108-0 Quality Gates

**Sprint:** 108-0 -- Sprint 108 Process Gaps (Cleanup)
**Date:** 2026-02-05
**Enforcer:** Blackrod

---

## Pre-Merge Gates

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check tests/` | 0 errors (for asyncio changes) |
| pytest | `pytest tests/test_mcp_handlers.py tests/test_mcp_agents.py` | All pass |
| No deprecated asyncio | `grep -r "get_event_loop" tests/ --include="*.py"` | 0 matches |

---

## Story-Specific Gates

### STORY-108-0-001: Per-Story BLOB Enforcement

- [ ] Sprint-execution SKILL.md Step 3.7 has hard gate logic (IF/THEN format)
- [ ] "MUST" language used (not "should" or "consider")
- [ ] Story completion table template includes BLOB Tracking column
- [ ] Step 6 references Step 3.7 enforcement

### STORY-108-0-002: Secretary Agent Frontmatter

- [x] PRE-COMPLETE: All 3 secretary agents have YAML frontmatter
- [x] Evidence: `head -5 .claude/agents/secretary_{cc,sadc,uc}.md`

### STORY-108-0-003: Asyncio Pattern Audit

- [ ] `tests/stress/test_pool_exhaustion.py` -- no `get_event_loop()` usage
- [ ] `tests/e2e/test_watch_command.py` -- no `get_event_loop()` usage
- [ ] `grep -r "get_event_loop" tests/` returns 0 results
- [ ] Affected tests still pass

### STORY-108-0-004: Directory Conventions in CLAUDE.md

- [ ] CLAUDE.md has "Directory Conventions" section
- [ ] `.anomalon/agents/` documented as primary (60 agents)
- [ ] `.claude/agents/` documented as secondary (~29 agents)
- [ ] `.anomalon/skills/` documented as MCP skills
- [ ] `.claude/skills/` documented as slash-command skills
- [ ] `.anomalon/sprints/` documented as sprint artifacts
- [ ] Agent counts verified against actual file counts

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| Per-story BLOB enforcement gate documented | [ ] |
| Zero `get_event_loop` in tests/ | [ ] |
| CLAUDE.md Directory Conventions section | [ ] |
| All active stories complete (3/3) | [ ] |
| 1 pre-complete story verified | [x] |

---

*Quality gates defined. Blackrod will enforce.*
*-- Blackrod*
