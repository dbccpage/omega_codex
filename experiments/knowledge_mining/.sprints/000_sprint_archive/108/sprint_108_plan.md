# Sprint 108: MCP Restoration + Orchestration

**Start Date:** TBD (after Sprint 107 completion)
**Theme:** "The Tools Work"
**Status:** PLANNING
**Type:** Infrastructure + Verification
**Points:** 20 (capped per ratified roadmap)
**Source:** `FINAL_SPRINT_ROADMAP.md` (Debate Consensus, 2026-02-05)

---

## Sprint Goal

> Restore working MCP tools and define orchestration interfaces. By sprint end, 6 MVP MCP tools must work end-to-end, and the Cartographer must be able to verify database claims (L3).

**Principles (from Debate Consensus):**
- 20 pts/sprint cap until empirical velocity established
- MCP: Hybrid approach (fix existing + rebuild broken)
- BLOB → Commitment/Outcome rename (phase 1: protocol + MCP tools only)

---

## Carryover from Sprint 107

Sprint 107 (Foundation + Cartographer MVP) produced:

| Artifact | Status | Notes |
|----------|--------|-------|
| MCP Diagnostic Report | Complete | 63 handlers tested: 23 PASS, 34 WARN, 6 FAIL |
| Education Engine Schema | Complete (Sprint 107) | Migration 069 applied/verified |
| Cartographer MVP (L1-L2) | Complete | `scripts/cartographer_validate.py` + 7 tests |
| Autoskill Approval Gate | Complete (Sprint 107) | Protocol documented |
| Crystallizer Memory Table | Complete (Sprint 107) | Migration applied |
| Archive panepistimion | Complete (Sprint 107) | Agent archived |

**MCP Diagnostic Findings (input to 108-001):**
- 6 handlers have KeyError bugs (all same pattern: `arguments["key"]` without `.get()`)
- `AGENTS_ROOT` config points to non-existent `.anomalon/agents` path (was `sdlc/agents/agents`)
- 3 secretary agents lack YAML frontmatter
- Parameter name mismatches between `tool_definitions.py` and handler code

---

## Sprint Backlog

| Story | Points | Priority | Owner | Description |
|-------|--------|----------|-------|-------------|
| STORY-108-001 | 8 | P0 | devops_dev | **MCP Handler Triage** -- Fix 6 KeyError bugs, config issues, param audit |
| STORY-108-002 | 5 | P0 | sadc-lead | **WorkUnit Interfaces** -- Define input/output contracts for Education Engine |
| STORY-108-003 | 4 | P1 | cartographer | **Congruence L3 Check** -- Cartographer DB row verification |
| STORY-108-004 | 3 | P1 | sadc-lead | **Commitment/Outcome Rename** -- Phase 1: PROTOCOLS.md + MCP tool aliases |

**Total: 20 points**

---

## Stories

### STORY-108-001: MCP Handler Triage (8 pts)

**As a** system operator
**I want** all 6 failing MCP handlers fixed and parameter names audited
**So that** the 6 MVP tools work end-to-end for Sprint 109+ content production

#### Acceptance Criteria

- [ ] Fix `record_agent_result`: Add `status` field validation with `.get()` + default
- [ ] Fix `bulk_assign_skills`: Accept `yaml_content` OR `assignments` parameter (match tool_definitions.py)
- [ ] Fix `update_skill_proficiency`: Accept `new_proficiency` OR `proficiency` parameter
- [ ] Fix `skills_get`: Accept `skill_slug` OR `name` parameter
- [ ] Fix `skills_render`: Same param fix as `skills_get`
- [ ] Fix `skills_scaffold`: Same param fix as `skills_get`
- [ ] Update `AGENTS_ROOT` config to only use `.claude/agents/` (remove legacy `.anomalon/agents` path, was `sdlc/agents/agents`)
- [ ] Add YAML frontmatter to `secretary_cc.md`, `secretary_sadc.md`, `secretary_uc.md`
- [ ] Audit all `tool_definitions.py` parameter names against handler `arguments["key"]` lookups
- [ ] **EXIT CRITERIA**: 6 MVP tools verified working: `get_agent_prompt`, `list_agents`, `submit_evaluation_start`, `submit_evaluation_end`, `find_expert`, `get_agent_skills`
- [ ] All handler fixes use `.get()` with proper validation, not bare `arguments["key"]`

#### Test Requirements

- [ ] Test type: integration (handler-level)
- [ ] Test file: `tests/test_mcp_handlers.py`
- [ ] Coverage target: 6 MVP tools have at least 1 happy-path test each
- [ ] **Assertion quality criteria:**
  - [ ] Each fixed handler tested with both correct and missing parameters
  - [ ] All 6 MVP tools return structured success response (not error)
  - [ ] Config fix verified: agent index loads from `.claude/agents/` only
  - [ ] No tautological assertions

#### Technical Notes

**Root Cause (from 107 diagnostic):** All 6 FAIL handlers share the same bug pattern -- `arguments["key"]` raises `KeyError` when the parameter name in `tool_definitions.py` doesn't match the key the handler reads. Fix is to use `arguments.get("key")` with validation, or update `tool_definitions.py` to match handler expectations.

**Files to modify:**
- `mcp_servers/agents_mcp/handlers/agent_handlers.py` (record_agent_result)
- `mcp_servers/agents_mcp/handlers/assignment_handlers.py` (bulk_assign_skills, update_skill_proficiency)
- `mcp_servers/agents_mcp/handlers/skill_handlers.py` (skills_get, skills_render, skills_scaffold)
- `mcp_servers/agents_mcp/config.py` (AGENTS_ROOT)
- `mcp_servers/agents_mcp/tool_definitions.py` (audit param names)
- `.claude/agents/secretary_cc.md`, `secretary_sadc.md`, `secretary_uc.md` (frontmatter)

**Approach:** Fix parameter name mismatches by updating handler code to match tool_definitions.py (tool defs are the public API contract). Use `arguments.get()` with explicit validation for all fixed handlers.

#### Estimate

- Points: 8
- Complexity: Medium (6 individual bug fixes + systematic audit)

---

### STORY-108-002: WorkUnit Interfaces (5 pts)

**As a** system architect
**I want** typed input/output contracts for the Education Engine pipeline
**So that** orchestrator→engine→agent handoffs have defined schemas

#### Acceptance Criteria

- [ ] Create `backend/domain/orchestration/value_objects/work_unit.py` with `WorkUnit` dataclass
- [ ] Define `WorkUnitDispatch` schema (orchestrator→engine input contract)
- [ ] Define `EngineResult` schema (engine→orchestrator output contract)
- [ ] Include versioning field (`schema_version`) and provenance fields (`model_version`, `created_by`)
- [ ] Contracts are frozen dataclasses (immutable)
- [ ] Integration point documented: how Education Engine will consume `WorkUnit`
- [ ] At least 1 usage example in docstring or test

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_work_unit_interfaces.py`
- [ ] Coverage target: 90% of new module
- [ ] **Assertion quality criteria:**
  - [ ] WorkUnit creation with valid data succeeds
  - [ ] WorkUnit creation with invalid state rejected (ValueError)
  - [ ] WorkUnitDispatch serialization round-trip tested
  - [ ] EngineResult construction with all required fields tested
  - [ ] Immutability verified (frozen dataclass rejects mutation)
  - [ ] No tautological assertions

#### Technical Notes

**Current state:** No `WorkUnit` Python class exists. `SYSTEM.md` defines it conceptually:
```yaml
WorkUnit:
  id: UUID
  type: lesson | sprint | content | review
  pipeline_id: str
  current_phase: int
  state: pending | running | completed | failed
  payload: {}
  confidence_score: float
```

**Approach:** Create typed interfaces in `backend/domain/orchestration/value_objects/`. Do NOT create database migrations yet -- this sprint defines contracts only. DB mapping is future work.

**Existing code to consider:**
- `mcp_servers/agents_mcp/workflow/domain/value_objects.py` has `WorkflowState`, `UOWStatus` enums
- `backend/domain/orchestration/aggregates/mission.py` has `Mission` aggregate (different concept)
- Ensure `WorkUnit` does not conflict with existing `UOWStatus` enum

#### Estimate

- Points: 5
- Complexity: Medium (clean-room design, no legacy entanglement)

---

### STORY-108-003: Congruence L3 Check (4 pts)

**As a** Cartographer
**I want** to verify database row claims in BLOB-2 data
**So that** agents cannot claim "seeded 8 rows" when `SELECT count(*)` returns 0

#### Acceptance Criteria

- [ ] Add `validate_db_claims()` function to `scripts/cartographer_validate.py`
- [ ] L3 check accepts claims like `{"table": "engines.engines", "expected_count": 8}`
- [ ] L3 check executes `SELECT count(*) FROM <table>` and compares against claim
- [ ] L3 failures included in `CongruenceResult.failures` list
- [ ] L3 check is **optional** -- does not run if no DB claims in BLOB-2 data
- [ ] Congruence score integrates L1+L2+L3 checks into single score
- [ ] Table names in `db_claims` validated against allowlist (prevent SQL injection)
- [ ] **EXIT CRITERIA**: Congruence score calculable for any BLOB-2 (with or without DB claims)

#### Test Requirements

- [ ] Test type: integration (requires DB access)
- [ ] Test file: `tests/test_cartographer_validate.py` (extend existing)
- [ ] Coverage target: 80% of new L3 code paths
- [ ] **Assertion quality criteria:**
  - [ ] L3 pass: claim matches actual row count
  - [ ] L3 fail: claim does not match actual row count
  - [ ] L3 skip: no db_claims in BLOB-2 (score uses L1+L2 only)
  - [ ] Combined score: L1+L2+L3 integrated into single congruence score
  - [ ] Exact count tested (not `>= 1`)
  - [ ] No tautological assertions

#### Technical Notes

**Current state:** `scripts/cartographer_validate.py` implements L1+L2. The `CongruenceResult` dataclass and `validate_blob_integrity()` function are solid foundations.

**L3 BLOB-2 data extension:**
```python
blob_2_data = {
    "outputs_produced": [...],  # L1-L2 (existing)
    "db_claims": [              # L3 (new)
        {"table": "engines.engines", "expected_count": 8},
        {"table": "sentinel.crystallizer_memory", "expected_count": 1, "condition": "WHERE pattern_hash = 'abc123'"},
    ]
}
```

**DB connection:** Use `mcp_servers/agents_mcp/database.py` `get_db_connection()` for sync queries. Must handle connection failures gracefully (L3 check skipped if DB unavailable, with warning in failures list).

**Cartographer agent def** already documents L3: `.claude/agents/cartographer.md:29-30`.

#### Estimate

- Points: 4
- Complexity: Medium (DB integration + graceful degradation)

---

### STORY-108-004: Commitment/Outcome Rename -- Phase 1 (3 pts)

**As a** system architect
**I want** the BLOB naming convention updated to Commitment/Outcome
**So that** the protocol language is clearer and consensus-aligned

#### Acceptance Criteria

- [ ] Update `.anomalon/canonical_documents/PROTOCOLS.md`:
  - "BLOB-1" → "Commitment" (agent activation prediction)
  - "BLOB-2" → "Outcome" (agent deactivation actuals)
  - "BLOB Protocol" → "Commitment/Outcome Protocol"
  - Keep `blob_type` field values as-is for backwards compatibility
- [ ] Add MCP tool **aliases** (not renames):
  - `submit_commitment` → routes to `submit_evaluation_start` handler
  - `submit_outcome` → routes to `submit_evaluation_end` handler
  - Old tool names remain functional (deprecation, not removal)
- [ ] Update `CLAUDE.md` section: "BLOB Protocol (v6.2)" → "Commitment/Outcome Protocol (v7.0)"
- [ ] Add deprecation notice to old tool descriptions in `tool_definitions.py`
- [ ] Document rename scope inventory for Phase 2 (future sprint)

#### Test Requirements

- [ ] Test type: integration
- [ ] Test file: `tests/test_mcp_handlers.py` (extend)
- [ ] Coverage target: New aliases tested
- [ ] **Assertion quality criteria:**
  - [ ] `submit_commitment` tool resolves to correct handler
  - [ ] `submit_outcome` tool resolves to correct handler
  - [ ] Old names still work (backwards compatibility)
  - [ ] No tautological assertions

#### Technical Notes

**Scope decision:** Code audit found 56 files and 703+ references to "BLOB" patterns. Renaming everything in a single 3-point story is not feasible. Phase 1 focuses on:
1. Protocol documentation (source of truth)
2. MCP tool aliases (public API surface)
3. CLAUDE.md (developer-facing docs)

**Phase 2 (deferred to Sprint 110+):**
- Rename Python classes (`ActiveBlob` → `ActiveCommitment`, etc.)
- Rename handler files (`blob_converter.py` → `commitment_converter.py`)
- Update migration comments
- Update all skill/agent documentation references

**Files to modify (Phase 1 only):**
- `.anomalon/canonical_documents/PROTOCOLS.md` (primary)
- `mcp_servers/agents_mcp/tool_definitions.py` (add alias tools)
- `mcp_servers/agents_mcp/server.py` (add alias routes in TOOL_HANDLERS)
- `CLAUDE.md` (update section header and tool names)

**Backwards compatibility:** Old tool names (`submit_evaluation_start/end`) remain functional. New names (`submit_commitment/submit_outcome`) are aliases that route to the same handlers. This avoids breaking any existing integrations.

#### Estimate

- Points: 3
- Complexity: Low (documentation + alias registration)

---

## Dependencies

| Dependency | Status | Notes |
|------------|--------|-------|
| Sprint 107 complete | Required | MCP diagnostic data, Cartographer L1-L2, schemas |
| MCP Diagnostic Report | Complete | `.anomalon/sprints/108/mcp_diagnostic_report.md` |
| Cartographer MVP (L1-L2) | Complete | `scripts/cartographer_validate.py` + tests |
| `engines.engines` table | Required | Sprint 107 STORY-107-002 must be complete for L3 test data |
| PostgreSQL running | Required | 108-001 (MCP tests) and 108-003 (L3 checks) |

---

## Exit Criteria (from Ratified Roadmap)

- [ ] 6 MVP tools work: `get_agent_prompt`, `list_agents`, `submit_commitment`, `submit_outcome`, `find_expert`, `get_agent_skills`
- [ ] Congruence score calculable for any BLOB-2

---

## Risk Assessment

| Risk | Impact | Likelihood | Mitigation |
|------|--------|------------|------------|
| MCP handler fixes cause regressions | High | Low | Test each handler individually; run full test suite |
| WorkUnit interface conflicts with existing workflow types | Medium | Medium | Audit `UOWStatus` and `Mission` before design; document boundaries |
| L3 DB check fails on CI (no DB) | Medium | High | Skip L3 tests if DB unavailable; mark as integration tests |
| Commitment/Outcome rename scope creep | Medium | Medium | Strict Phase 1 scope: docs + aliases only |
| Parameter audit reveals more broken handlers | Low | Medium | Log findings for Sprint 109; don't fix beyond the 6 FAILs |

---

## Tech Debt Tracking (from Sprint 106/107)

| Item | Source | Target Sprint |
|------|--------|---------------|
| ORM Base split-brain refactor | Sprint 106 retro | 109+ |
| conftest.py manual CREATE TABLE | Sprint 106 retro | 109+ |
| requirements-dev.txt audit | Sprint 106 retro | 109+ |
| sentinel_poller deployment | Sprint 106 retro | 109+ |
| Dynamic module loading in evaluation_handlers.py | Sprint 108 code audit | 109+ |
| Sentinel raw SQL parameterization | Sprint 108 code audit | 109+ |
| Commitment/Outcome rename Phase 2 (Python classes, files, comments) | Sprint 108 scope | 110+ |

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-108-001 | MCP diagnostic report exists? | EXISTS at `108/mcp_diagnostic_report.md` | Use findings directly |
| STORY-108-001 | Handler files exist? | YES, 17 handler modules in `mcp_servers/agents_mcp/handlers/` | Fix in-place |
| STORY-108-002 | WorkUnit class exists? | NOT FOUND | Create new |
| STORY-108-002 | SYSTEM.md WorkUnit spec? | EXISTS in canonical docs | Use as design input |
| STORY-108-003 | Cartographer L1-L2 exists? | EXISTS at `scripts/cartographer_validate.py` | Extend with L3 |
| STORY-108-003 | Cartographer tests exist? | EXISTS at `tests/test_cartographer_validate.py` (7 tests) | Extend |
| STORY-108-004 | PROTOCOLS.md exists? | EXISTS at `.anomalon/canonical_documents/PROTOCOLS.md` | Update in-place |
| STORY-108-004 | tool_definitions.py exists? | EXISTS (68KB, ~81 tools) | Add alias entries |

---

## Approval

| Role | Status |
|------|--------|
| Scrum Master | Pending |
| Blackrod | Pending |
| SADC Lead | Pending |

---

*"The Tools Work." -- Sprint 108*
