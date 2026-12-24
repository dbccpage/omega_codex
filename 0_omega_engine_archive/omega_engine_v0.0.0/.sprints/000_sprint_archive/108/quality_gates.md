# Sprint 108 Quality Gates

**Sprint:** 108 -- MCP Restoration + Orchestration
**Date:** TBD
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

### STORY-108-001: MCP Handler Triage

- [ ] `record_agent_result` handler accepts missing `status` field without KeyError
- [ ] `bulk_assign_skills` handler accepts `yaml_content` or `assignments` parameter
- [ ] `update_skill_proficiency` handler accepts `new_proficiency` or `proficiency` parameter
- [ ] `skills_get` handler accepts `skill_slug` or `name` parameter
- [ ] `skills_render` handler accepts `skill_slug` or `name` parameter
- [ ] `skills_scaffold` handler accepts `skill_slug` or `name` parameter
- [ ] `AGENTS_ROOT` config no longer references non-existent legacy path (was `sdlc/agents/agents`, now `.anomalon/agents/`)
- [ ] `secretary_cc.md`, `secretary_sadc.md`, `secretary_uc.md` have YAML frontmatter
- [ ] **EXIT CRITERIA**: 6 MVP tools verified working:
  - [ ] `get_agent_prompt` -- returns agent prompt text
  - [ ] `list_agents` -- returns agent list (27+ agents)
  - [ ] `submit_evaluation_start` / `submit_commitment` -- accepts valid payload
  - [ ] `submit_evaluation_end` / `submit_outcome` -- accepts valid payload
  - [ ] `find_expert` -- returns expert match for a topic
  - [ ] `get_agent_skills` -- returns skill list for an agent
- [ ] All handler fixes use `.get()` with validation (no bare `arguments["key"]`)
- [ ] Tests: at least 1 happy-path test per MVP tool (6 minimum)

### STORY-108-002: WorkUnit Interfaces

- [ ] `backend/domain/orchestration/value_objects/work_unit.py` exists
- [ ] `WorkUnit` dataclass is frozen (immutable)
- [ ] `WorkUnitDispatch` schema defined with required fields (id, type, pipeline_id, payload)
- [ ] `EngineResult` schema defined with required fields (work_unit_id, status, outputs)
- [ ] Versioning field (`schema_version`) present on all interfaces
- [ ] Provenance fields (`model_version`, `created_by`) present on `WorkUnitDispatch`
- [ ] Tests: creation, validation, serialization, immutability
- [ ] No ORM/database migration (contracts only this sprint)

### STORY-108-003: Congruence L3 Check

- [ ] `validate_db_claims()` function exists in `scripts/cartographer_validate.py`
- [ ] L3 check: Returns failure when claimed row count does not match actual
- [ ] L3 check: Returns pass when claimed row count matches actual
- [ ] L3 check: Skips gracefully when no `db_claims` in BLOB-2 data
- [ ] L3 check: Handles DB connection failure gracefully (skip with warning)
- [ ] Combined score integrates L1+L2+L3 into single `CongruenceResult.score`
- [ ] Table names in `db_claims` validated against schema.table allowlist (no arbitrary SQL)
- [ ] **EXIT CRITERIA**: Congruence score calculable for any BLOB-2 (with or without DB claims)
- [ ] Tests: L3 pass, L3 fail, L3 skip (no claims), L3 DB unavailable

### STORY-108-004: Commitment/Outcome Rename Phase 1

- [ ] `PROTOCOLS.md` updated: "BLOB-1" → "Commitment", "BLOB-2" → "Outcome"
- [ ] `submit_commitment` tool alias registered in `server.py` TOOL_HANDLERS
- [ ] `submit_outcome` tool alias registered in `server.py` TOOL_HANDLERS
- [ ] Old tool names (`submit_evaluation_start/end`) still functional
- [ ] `tool_definitions.py` has deprecation notice on old tool descriptions
- [ ] `CLAUDE.md` updated: "BLOB Protocol (v6.2)" → "Commitment/Outcome Protocol (v7.0)"
- [ ] Phase 2 scope inventory documented (for future sprint)
- [ ] Tests: new aliases resolve to correct handlers; old names still work

---

## Sprint Exit Criteria (from Ratified Roadmap)

| Criterion | Status |
|-----------|--------|
| 6 MVP tools work: get_agent_prompt, list_agents, submit_commitment, submit_outcome, find_expert, get_agent_skills | [ ] |
| Congruence score calculable for any BLOB-2 | [ ] |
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
| ORM Base split-brain | Sprint 106 retro | 109+ |
| conftest.py manual CREATE TABLE | Sprint 106 retro | 109+ |
| requirements-dev.txt audit | Sprint 106 retro | 109+ |
| sentinel_poller deployment | Sprint 106 retro | 109+ |
| Dynamic module loading in evaluation_handlers.py | Sprint 108 code audit | 109+ |
| Sentinel raw SQL parameterization | Sprint 108 code audit | 109+ |
| Commitment/Outcome rename Phase 2 | Sprint 108 scope decision | 110+ |

---

*Quality gates defined. Blackrod will enforce.*
*-- Blackrod*
