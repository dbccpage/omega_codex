# Sprint 113-0 Quality Gates

**Sprint:** 113-0 (Cleanup)
**Date:** 2026-02-06
**Enforcer:** Blackrod

---

## Pre-Merge Gates

| Gate | Command | Threshold | Status |
|------|---------|-----------|--------|
| Ruff lint | `ruff check mcp_servers/ backend/ scripts/` | 0 errors | [ ] |
| Ruff format | `ruff format --check mcp_servers/ backend/ scripts/` | No diff | [ ] |
| pytest (sprint) | `pytest tests/test_blob_health_check.py tests/test_cartographer_mcp.py tests/test_sprint_000_fixes.py -v` | All pass | [ ] |
| pytest (regression) | `pytest tests/ --timeout=120` | 0 collection errors | [ ] |
| Migration | `alembic -c alembic_sdlc.ini upgrade head` | Success | [ ] |
| No sys.path hack | `grep -r "sys.path.insert" mcp_servers/agents_mcp/handlers/cartographer_handlers.py` | 0 matches | [ ] |

---

## Story-Specific Gates

### STORY-113-0-001: Fix BLOB tracking availability

- [ ] `blob_health_check` MCP tool returns all checks passing
- [ ] `submit_commitment` callable with test payload (returns `success: true`)
- [ ] `submit_outcome` callable with matching test payload (returns `success: true`)
- [ ] `tests/test_blob_health_check.py` passes
- [ ] Sprint-execution skill updated with mandatory `blob_health_check` step

### STORY-113-0-002: Refactor cartographer import path

- [ ] `cartographer_core.py` exists with extracted core logic
- [ ] `cartographer_handlers.py` has zero `sys.path.insert` calls
- [ ] `scripts/cartographer_validate.py` imports from proper package path
- [ ] All cartographer tests pass (`tests/test_cartographer_mcp.py`)
- [ ] `evaluation_handlers.py` sys.path.insert documented (if still needed)

### STORY-113-0-003: Fix FK errors in test suite

- [ ] Migration 072 is reversible (upgrade + downgrade both defined)
- [ ] `alembic -c alembic_sdlc.ini upgrade head` succeeds
- [ ] `test_sprint_000_fixes.py` collects without InvalidForeignKey errors
- [ ] `test_sprint_000_fixes.py` all tests pass (was 49 collection errors, now 0)
- [ ] Full suite: 0 new failures introduced

### STORY-113-0-005: Commit cleanup + branch housekeeping

- [ ] `frontend/nul` deleted
- [ ] `nul` deleted
- [ ] All story deliverables staged
- [ ] Deleted archive files staged
- [ ] Sprint 113-0 docs included in commit
- [ ] Commit message: `fix(sprint-113-0): cleanup -- BLOB diagnostics, cartographer refactor, FK fix, branch hygiene`
- [ ] Push to `origin/sprint-113`
- [ ] Post-push `git status` shows clean working tree

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All 4 stories complete | [ ] |
| All sprint-specific tests pass | [ ] |
| No new test regressions | [ ] |
| No collection errors in full suite | [ ] |
| BLOB tools operational (or root cause documented) | [ ] |
| Working tree clean after commit | [ ] |
| Completion.md written | [ ] |
| Retrospective written | [ ] |

---

## Test Count Tracking

| Category | Before Sprint | After Sprint | Delta |
|----------|---------------|--------------|-------|
| pytest total | TBD | TBD | |
| Collection errors | 49 | 0 (target) | -49 |
| BLOB health tests | 0 | TBD | |

---

## Tech Debt Tracking

| Item | Source | Disposition |
|------|--------|-------------|
| `sys.path.insert` in evaluation_handlers.py | Sprint 113-0 discovery | Document; fix if feasible |
| GH-001 github-mgr reconciliation | Sprint 114 plan | Deferred to Sprint 114 |
| Sprint 115 on wrong branch | Sprint 115 retro | Accepted as-is (no history rewrite) |
| Process gates (prerequisite/retro/branch checks) | Sprint 115 retro | Deferred to backlog |

---

*Quality gates defined. Blackrod will enforce.*
*-- Blackrod*
