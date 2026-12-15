# Sprint 107: Foundation + Cartographer MVP

**Start Date:** 2026-02-05
**Theme:** "The System Sees Itself"
**Status:** PLANNING
**Type:** Foundation + Verification
**Points:** 20 (capped per ratified roadmap)
**Source:** `FINAL_SPRINT_ROADMAP.md` (Debate Consensus, 2026-02-05)

---

## Sprint Goal

> Establish schema reality and basic verification. The system must be able to see its own state truthfully before it can build on top of it.

**Principles (from Debate Consensus):**
- 107+ numbering (continuation, not refounding)
- 20 pts/sprint cap until empirical velocity established
- Cartographer in Sprint 107 (moved earlier per Gemini/Grok)
- Filesystem-first memory (Graphiti deferred to 110+)

---

## Carryover from Sprint 106

Sprint 106 (Sentinel Activation) completed 18/18 points. Retro flagged these tech-debt items:

| Item | Priority | Disposition |
|------|----------|-------------|
| Refactor ORM Base (split brain: `backend.models.base` vs `shared_kernel`) | High | Track as tech debt, not sprint story |
| Fix conftest.py manual CREATE TABLE workarounds | Medium | Track as tech debt |
| Audit requirements-dev.txt | Low | Track as tech debt |
| Deploy sentinel_poller as service | High | Track as tech debt |

None of these are sprint stories; they are tracked in the tech debt section below.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Description |
|-------|--------|----------|-------|-------------|
| STORY-107-001 | 3 | P0 | devops_dev | **MCP Diagnostic Spike** -- Start server, capture errors, document what's broken |
| STORY-107-002 | 5 | P0 | database_dev | **Education Engine Schema** -- `education_engine` + sub-engines in DB |
| STORY-107-003 | 5 | P1 | sadc-lead | **Cartographer MVP** -- `validate_blob_integrity()` with L1-L2 checks |
| STORY-107-004 | 3 | P1 | symmetry-hunter | **Autoskill Approval Gate** -- Symmetry Hunter audit before skill commits |
| STORY-107-005 | 2 | P2 | database_dev | **Crystallizer Memory Table** -- New migration in sentinel schema |
| STORY-107-006 | 2 | P2 | sadc-lead | **Archive panepistimion** -- Move to `_archived/`, update agent registry |

**Total: 20 points**

---

## Stories

### STORY-107-001: MCP Diagnostic Spike (3 pts)

**As a** system operator
**I want** a documented diagnostic of the MCP server's current state
**So that** Sprint 108 can triage and fix handlers with known data

#### Acceptance Criteria

- [ ] Start MCP server (`python -m mcp_servers.agents_mcp.server`)
- [ ] Capture and log all startup errors
- [ ] Test each registered handler (at minimum: `get_agent_prompt`, `list_agents`, `submit_evaluation_start`, `submit_evaluation_end`, `find_expert`, `get_agent_skills`)
- [ ] Document: which handlers work, which fail, and why (DB missing, import error, schema mismatch, etc.)
- [ ] Output: `107/mcp_diagnostic_report.md`

#### Technical Notes

The MCP server (`mcp_servers/agents_mcp/server.py`, 266 lines) registers handlers for agents, BLOB protocol, content, workflow, education, sentinel, and memory. Roadmap says server is "partially broken" -- this spike determines the scope of 108-001.

**Time-box:** This is a spike. 30-minute investigation, then document findings. Do not fix anything.

---

### STORY-107-002: Education Engine Schema (5 pts)

**As a** system architect
**I want** the `education_engine` and sub-engines defined in the database
**So that** the Education Engine has a real schema backing it

#### Acceptance Criteria

- [ ] Migration 069 (`069_education_engine_infrastructure.py`) applied successfully
- [ ] `engines` schema exists with `engines.engines` table
- [ ] Seed data verified: `education` root + `pedagogy`, `teaching`, `learning`, `domain` sub-engines
- [ ] Teaching sub-engines seeded: `lesson_planner`, `multimedia`, `homework`
- [ ] Query validation: `SELECT * FROM engines.engines` returns correct hierarchy
- [ ] Rollback tested: `alembic -c alembic_sdlc.ini downgrade -1` succeeds cleanly

#### Technical Notes

Migration 069 already exists at `alembic_sdlc/versions/069_education_engine_infrastructure.py`. This story is about **applying** it, **verifying** the data, and ensuring the rollback path works. The migration creates recursive self-referential FK (`parent_engine_id` -> `engine_id`).

**Depends on:** Migration 068 (Sentinel FK constraints) must be applied first.

---

### STORY-107-003: Cartographer MVP (5 pts)

**As a** Blackrod (enforcer)
**I want** a `validate_blob_integrity()` function that checks L1-L2
**So that** agents cannot submit BLOB-2 claims without physical evidence

#### Acceptance Criteria

- [ ] Create `.claude/agents/cartographer.md` (from `NN0/profiles/cartographer.md`)
- [ ] Implement `validate_blob_integrity(blob_2_data: dict) -> CongruenceResult`
- [ ] **L1 Check (File Existence):** Every claimed output in BLOB-2 `outputs_produced` must exist on disk
- [ ] **L2 Check (Schema Validity):** Claimed outputs must match expected schema (e.g., lesson has `learning_objectives.md`, `master_outline.md`)
- [ ] Return `CongruenceResult` with: `passed: bool`, `score: float`, `failures: list[str]`
- [ ] Cartographer **rejects** a BLOB-2 with a missing artifact (exit criteria)
- [ ] Tests: at least 2 (pass case + reject case)

#### Technical Notes

Cartographer profile exists at `.anomalon/sprints/NN0/profiles/cartographer.md` (Temperature 0.3, Congruence Score metric). No `.claude/agents/cartographer.md` exists yet -- must be created.

**Congruence Formula** (ratified): `1 - (delta / claims)` where `delta = |LogClaims - PhysicalEvidence|`

L3 (DB row verification) is deferred to Sprint 108 (STORY-108-003).

---

### STORY-107-004: Autoskill Approval Gate (3 pts)

**As a** Symmetry Hunter
**I want** to audit skill proposals before they are committed
**So that** autoskill cannot poison the skill ecosystem

#### Acceptance Criteria

- [ ] Define approval gate protocol: autoskill proposes -> Symmetry Hunter reviews -> approve/reject
- [ ] Create hook or workflow that intercepts skill file writes (`.claude/skills/*/skill.md`)
- [ ] Symmetry Hunter checks: Does the proposed skill duplicate existing skills? Does it contradict existing patterns?
- [ ] Document gate in `PROTOCOLS.md` or separate protocol file
- [ ] Manual test: simulate a bad skill proposal and verify rejection

#### Technical Notes

This addresses P0 Kill Chain: "Autoskill Poison" (identified by all 4 debate players). The gate does not need to be automated in Sprint 107 -- a documented manual process with a checklist is acceptable as MVP.

---

### STORY-107-005: Crystallizer Memory Table (2 pts)

**As a** Sentinel operator
**I want** a `crystallizer_memory` table in the sentinel schema
**So that** repeated resolutions can be tracked and eventually crystallized

#### Acceptance Criteria

- [ ] Write migration (next sequence after 069) creating `sentinel.crystallizer_memory`
- [ ] Columns: `id`, `pattern_hash`, `resolution_text`, `occurrence_count`, `first_seen`, `last_seen`, `crystallized_at` (nullable), `created_at`
- [ ] `crystallized_at` is set when `occurrence_count >= 5` (ratified threshold)
- [ ] Index on `pattern_hash` for fast lookup
- [ ] Migration applies and rolls back cleanly

#### Technical Notes

Ratified decision: Crystallizer threshold = 5 identical resolutions (Q6). Crystallizer state stored in new table in sentinel schema (Q13). The Crystallizer Agent itself is deferred to Sprint 111.

---

### STORY-107-006: Archive panepistimion (2 pts)

**As a** system architect
**I want** the panepistimion agent archived
**So that** the agent registry reflects only active, maintained agents

#### Acceptance Criteria

- [ ] Move `.claude/agents/panepistimion.md` to `.claude/agents/_archived/panepistimion.md`
- [ ] Update any references in CLAUDE.md or agent registry docs
- [ ] Verify no active workflows or skills depend on panepistimion
- [ ] If DB agent record exists, mark as `archived` status
- [ ] Document reason: responsibilities distributed across domain councils (ratified decision Q11)

#### Technical Notes

Ratified decision: "Archive panepistimion only" (Q11). The Panepistimion's responsibilities have been distributed across specialized domain councils (pedagogy, physics-prof, math-prof, etc.).

---

## Dependencies

| Dependency | Status | Notes |
|------------|--------|-------|
| Migration 068 (Sentinel FK) | Written | Must apply before 069 |
| Migration 069 (Education Engine) | Written | Must apply and verify |
| Cartographer profile | Exists | `NN0/profiles/cartographer.md` |
| MCP server code | Exists | `mcp_servers/agents_mcp/server.py` |
| Panepistimion agent | Exists | `.claude/agents/panepistimion.md` |
| Sentinel schema | Complete | Sprint 105/106 |

---

## Exit Criteria (from Ratified Roadmap)

- [ ] MCP server starts (even if handlers fail)
- [ ] Cartographer rejects a BLOB-2 with missing artifact
- [ ] `sentinel.crystallizer_memory` table exists

---

## Risk Assessment

| Risk | Impact | Likelihood | Mitigation |
|------|--------|------------|------------|
| Migration 069 fails on existing data | High | Low | Test on dev DB first, verify 068 applied |
| MCP server won't start at all | Medium | Medium | Time-boxed spike; document blockers for 108 |
| ORM split-brain affects new work | Medium | Medium | Use raw SQL where needed; track as tech debt |
| Cartographer scope creep to L3 | Low | Medium | Strict L1-L2 only; L3 is 108-003 |

---

## Tech Debt Tracking (from Sprint 106 Retro)

| Item | Source | Target Sprint |
|------|--------|---------------|
| ORM Base split-brain refactor | Sprint 106 retro | 108+ |
| conftest.py manual CREATE TABLE | Sprint 106 retro | 108+ |
| requirements-dev.txt audit | Sprint 106 retro | 108+ |
| sentinel_poller deployment | Sprint 106 retro | 108+ |

---

## Approval

| Role | Status |
|------|--------|
| Scrum Master | Pending |
| Blackrod | Pending |
| SADC Lead | Pending |

---

*"The System Sees Itself." -- Sprint 107*
