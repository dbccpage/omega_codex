# Sprint 113-0: Cleanup Sprint (Revised)

**Source:** Sprint 113 Retrospective + Sprint 115 Retrospective Action Items
**Type:** Cleanup / Tech Debt / Branch Hygiene
**Points:** 11
**Branch:** sprint-113
**Date:** 2026-02-06

---

## Sprint Goal

> Verify and commit the partially-completed cleanup work from Sprint 113-0, fix BLOB tracking infrastructure, and resolve branch hygiene issues accumulated across Sprints 113-115.

**Context:** Most 113-0 work was already implemented in a prior session but never committed. Migration 072 (FK fix), `cartographer_core.py` (import refactor), and `test_blob_health_check.py` all exist in the working tree. This sprint verifies correctness, runs quality gates, and commits atomically. Additionally, 52 deleted archive files and 2 junk `nul` files need cleanup.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source | Status |
|-------|--------|----------|-------|--------|--------|
| STORY-113-0-001: Fix BLOB tracking availability | 3 | P1 | orchestrator | Retro AI-001 (4 sprints, 0 BLOB submissions) | VERIFY |
| STORY-113-0-002: Refactor cartographer import path | 3 | P2 | developers | Retro AI-002 | VERIFY |
| STORY-113-0-003: Fix test_sprint_000_fixes.py FK errors | 3 | P2 | database_sme | Retro AI-003 | VERIFY |
| STORY-113-0-005: Commit cleanup + branch housekeeping | 2 | P1 | github-mgr | Sprint 115 retro + accumulated uncommitted work | NEW |

**Closed:** STORY-113-0-004 (Commit Sprint 113 work) -- completed as `1564d13e`.

---

## Pre-Sprint Discovery

Most stories already have implementation artifacts in the working tree (uncommitted). This sprint validates them.

| Story | Artifact | Exists? | Action |
|-------|----------|---------|--------|
| 001 | `tests/test_blob_health_check.py` | YES (untracked) | Verify tests pass, validate diagnostic flow |
| 001 | `blob_health_check` MCP tool | YES (registered) | Run diagnostics, fix DB connectivity |
| 002 | `mcp_servers/agents_mcp/cartographer_core.py` | YES (untracked) | Verify imports, confirm sys.path hack removed |
| 002 | `cartographer_handlers.py` changes | YES (modified) | Verify no sys.path.insert |
| 003 | `alembic_sdlc/versions/072_skills_name_unique.py` | YES (untracked) | Verify migration runs, tests pass |
| 003 | `backend/agents/models.py` changes | YES (modified) | Verify model aligns with migration |
| 005 | 52 deleted files, 2 junk `nul` files | YES (unstaged) | Stage deletions, remove nul files |

---

## Stories

### STORY-113-0-001: Fix BLOB tracking availability (3 pts, P1)

**As a** sprint operator
**I want** BLOB tools (submit_commitment/submit_outcome) verified and operational
**So that** per-story calibration data is captured starting next sprint

**Root Cause (diagnosed):** Tools ARE registered in `server.py` TOOL_HANDLERS. They fail silently when `is_database_available()` returns False in `evaluation_handlers.py`. The `blob_health_check` diagnostic tool exists but was never invoked during prior sprints.

**Acceptance Criteria:**
- [ ] Run `blob_health_check` MCP tool and capture structured diagnostic output
- [ ] If PostgreSQL not reachable: start service, verify connectivity
- [ ] If `sdlc` database missing: create and run `alembic -c alembic_sdlc.ini upgrade head`
- [ ] If `agents.evaluations_sprints` table missing: run SDLC migrations
- [ ] Verify `submit_commitment` returns `success: true` with test payload
- [ ] Verify `submit_outcome` returns `success: true` with matching test payload
- [ ] Verify `test_blob_health_check.py` tests pass
- [ ] Update sprint-execution skill BLOB readiness section to mandate `blob_health_check` before marking tools unavailable

**Key Files:**
- `mcp_servers/agents_mcp/handlers/evaluation_handlers.py` (lines 145-150, 424-432: silent failure)
- `mcp_servers/agents_mcp/database.py` (lines 132-161: `is_database_available()`)
- `tests/test_blob_health_check.py` (new, untracked)

**Source:** 4 consecutive sprints (111, 112, 113, 115) with 0 BLOB submissions

---

### STORY-113-0-002: Refactor cartographer import path (3 pts, P2)

**As a** developer
**I want** cartographer validation logic in a proper package location
**So that** both MCP handler and CLI script import cleanly without sys.path manipulation

**Implementation (already in working tree):** Core logic extracted to `mcp_servers/agents_mcp/cartographer_core.py`. Handler updated to import from core module.

**Acceptance Criteria:**
- [ ] `cartographer_core.py` contains CongruenceResult, CongruenceFailure, validate_l1/l2/l3, validate_blob_integrity
- [ ] `cartographer_handlers.py` imports from `cartographer_core` (no sys.path.insert)
- [ ] `scripts/cartographer_validate.py` imports from `mcp_servers.agents_mcp.cartographer_core`
- [ ] All existing cartographer tests pass
- [ ] No `sys.path.insert` in `cartographer_handlers.py`
- [ ] Also verify `evaluation_handlers.py` sys.path.insert (line 53) -- document if still needed or refactor

**Key Files:**
- `mcp_servers/agents_mcp/cartographer_core.py` (new, untracked)
- `mcp_servers/agents_mcp/handlers/cartographer_handlers.py` (modified)
- `scripts/cartographer_validate.py` (modified)

**Source:** Sprint 113 L0-002 sys.path hack

---

### STORY-113-0-003: Fix test_sprint_000_fixes.py FK errors (3 pts, P2)

**As a** developer
**I want** the full test suite to run without pre-existing schema errors
**So that** real regressions are not masked by FK collection errors

**Implementation (already in working tree):** Migration 072 adds explicit UNIQUE constraint on `agents.skills.name`, satisfying PostgreSQL FK target column requirement for the `parent_skill` self-referencing FK.

**Acceptance Criteria:**
- [ ] Migration 072 (`072_skills_name_unique.py`) is reversible (upgrade + downgrade)
- [ ] `alembic -c alembic_sdlc.ini upgrade head` succeeds
- [ ] `test_sprint_000_fixes.py` collects and runs without InvalidForeignKey errors
- [ ] Full test suite: 0 collection errors, all previously-passing tests still pass
- [ ] `backend/agents/models.py` Skill.name has `unique=True` matching migration

**Key Files:**
- `alembic_sdlc/versions/072_skills_name_unique.py` (new, untracked)
- `backend/agents/models.py` (modified)
- `tests/test_sprint_000_fixes.py` (existing, should now pass)

**Source:** Carried from Sprint 112 tech debt

---

### STORY-113-0-005: Commit cleanup + branch housekeeping (2 pts, P1)

**As a** repository maintainer
**I want** all accumulated cleanup work committed and junk files removed
**So that** the working tree is clean and all work is preserved

**Scope:**
- 62 uncommitted changes (52 deleted archive files, 8 modified files, new files from stories 001-003)
- 2 junk files (`frontend/nul`, `nul`) to be deleted
- Sprint 113-0 docs (this plan, kickoff.md, quality_gates.md) to be included

**Acceptance Criteria:**
- [ ] Delete `frontend/nul` and `nul` (junk files from failed commands)
- [ ] Stage all story deliverables (cartographer_core.py, migration 072, test_blob_health_check.py)
- [ ] Stage deleted archive files (Sprint 108/110/111 cleanup)
- [ ] Stage Sprint 113-0 docs
- [ ] Stage modified files (.claude/settings.local.json, sprint-execution SKILL.md, etc.)
- [ ] Commit with message: `fix(sprint-113-0): cleanup -- BLOB diagnostics, cartographer refactor, FK fix, branch hygiene`
- [ ] Push to `origin/sprint-113`
- [ ] Verify CI passes (or document pre-existing failures)

**Source:** Sprint 115 retro (wrong branch, no commit discipline)

---

## Execution Plan

```
PHASE 1: VERIFY (stories 001-003 in parallel)
  - Verify existing artifacts are correct
  - Run tests per story
  - Fix any issues found

PHASE 2: COMMIT (story 005, sequential)
  - Delete junk files
  - Stage all changes
  - Commit + push
  - Verify CI
```

---

## Verification Plan

| Check | Command | Expected |
|-------|---------|----------|
| Ruff lint | `ruff check mcp_servers/ backend/ scripts/ tests/test_blob_health_check.py tests/test_cartographer_mcp.py` | 0 errors |
| pytest (sprint tests) | `pytest tests/test_blob_health_check.py tests/test_cartographer_mcp.py tests/test_sprint_000_fixes.py -v` | All pass |
| pytest (regression) | `pytest tests/ -x --timeout=120` | 0 collection errors |
| Migration | `alembic -c alembic_sdlc.ini upgrade head` | Success |
| BLOB health | `blob_health_check` MCP tool | All checks pass |

---

## Risk Assessment

| Risk | Likelihood | Impact | Mitigation |
|------|------------|--------|------------|
| PostgreSQL not running | Medium | Blocks BLOB story | Start service first |
| Migration 072 conflict | Low | Blocks FK story | Check current migration head |
| sys.path hack still needed in evaluation_handlers | Medium | Incomplete refactor | Document if not removable |
| Existing test failures mask new issues | Low | False confidence | Run full suite, compare counts |

---

## Deferred Items

| Item | Target | Reason |
|------|--------|--------|
| GH-001: Reconcile github-mgr with github skill | Sprint 114 | Needs proper scoping (review finding: weak acceptance criteria, 2pts too low) |
| Sprint 114 execution (L1-001 through L1-004) | Sprint 114 | Feature work, not cleanup |
| Sprint 115 branch mismatch (committed to sprint-113) | Backlog | Would require history rewrite; accept as-is |
| Process gates (prerequisite/retrospective/branch checks) | Backlog | Per Sprint 115 retro action items |
