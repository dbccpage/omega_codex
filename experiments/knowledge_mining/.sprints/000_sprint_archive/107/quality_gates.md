# Sprint 107 Quality Gates

**Sprint:** 107 -- Foundation + Cartographer MVP
**Date:** 2026-02-05
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check backend/ mcp_servers/` | 0 errors |
| Ruff format | `ruff format --check backend/ mcp_servers/` | No diff |
| mypy | `mypy backend/ mcp_servers/ --ignore-missing-imports` | 0 errors |
| pytest | `pytest tests/` | All pass |
| Backend coverage | `pytest --cov=backend` | >= 30% |
| TypeScript | `cd frontend && npx tsc --noEmit` | 0 errors |
| React tests | `npm run test:react:run` | All pass |
| Bandit | `bandit -r backend/` | 0 HIGH/CRITICAL |

---

## Story-Specific Gates

### STORY-107-001: MCP Diagnostic Spike

- [ ] MCP server starts (process launches without crash)
- [ ] Diagnostic report exists at `107/mcp_diagnostic_report.md`
- [ ] Report lists every registered handler with pass/fail status
- [ ] Report documents root cause for each failing handler

### STORY-107-002: Education Engine Schema

- [ ] Migration 068 applied: `alembic -c alembic_sdlc.ini upgrade 8c7ed5fe7943`
- [ ] Migration 069 applied: `alembic -c alembic_sdlc.ini upgrade 069_education_engine`
- [ ] `SELECT count(*) FROM engines.engines` returns >= 8 rows (root + 4 sub + 3 teaching sub)
- [ ] Hierarchy query returns correct parent-child relationships
- [ ] Downgrade tested: `alembic -c alembic_sdlc.ini downgrade -1` succeeds

### STORY-107-003: Cartographer MVP

- [ ] `.claude/agents/cartographer.md` exists
- [ ] `validate_blob_integrity()` function implemented
- [ ] L1 check: Returns failure when claimed file does not exist
- [ ] L2 check: Returns failure when file exists but schema is invalid
- [ ] Returns `CongruenceResult` with `passed`, `score`, `failures`
- [ ] **EXIT CRITERIA:** Cartographer rejects a BLOB-2 with missing artifact (demonstrated)
- [ ] At least 2 tests (pass + reject case)

### STORY-107-004: Autoskill Approval Gate

- [ ] Gate protocol documented (checklist or workflow)
- [ ] Symmetry Hunter review step defined
- [ ] Manual test: bad skill proposal simulated and rejected
- [ ] Protocol added to canonical docs or `PROTOCOLS.md`

### STORY-107-005: Crystallizer Memory Table

- [ ] Migration written (next after 069)
- [ ] `sentinel.crystallizer_memory` table created with required columns
- [ ] **EXIT CRITERIA:** `sentinel.crystallizer_memory` table exists
- [ ] Index on `pattern_hash` verified
- [ ] Downgrade tested

### STORY-107-006: Archive panepistimion

- [ ] `.claude/agents/panepistimion.md` moved to `_archived/`
- [ ] No active workflows reference panepistimion
- [ ] Reason documented

---

## Sprint Exit Criteria (from Ratified Roadmap)

| Criterion | Status |
|-----------|--------|
| MCP server starts (even if handlers fail) | [ ] |
| Cartographer rejects a BLOB-2 with missing artifact | [ ] |
| `sentinel.crystallizer_memory` table exists | [ ] |
| All stories complete | [ ] |
| All tests pass | [ ] |
| No coverage regression | [ ] |
| Retrospective scheduled | [ ] |

---

## Test Count Tracking

| Category | Start | End | Delta |
|----------|-------|-----|-------|
| React tests | | | |
| pytest tests | | | |
| Backend coverage % | | | |

---

## Tech Debt Tracking

| Item | Source | Target Sprint |
|------|--------|---------------|
| ORM Base split-brain | Sprint 106 retro | 108+ |
| conftest.py manual CREATE TABLE | Sprint 106 retro | 108+ |
| requirements-dev.txt audit | Sprint 106 retro | 108+ |
| sentinel_poller deployment | Sprint 106 retro | 108+ |

---

*Quality gates defined. Blackrod will enforce.*
*-- Blackrod*
