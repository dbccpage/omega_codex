# Sprint 112: Agent Teams Integration

**Start Date:** 2026-02-05
**Theme:** Parallel Agent Team Coordination (Opus 4.6)
**Status:** IN PROGRESS
**Type:** Prompt Engineering + Infrastructure Wiring (Low-Risk)
**Points:** 19 (cap: 20)

---

## Sprint Goal

> Enable Anomalon's orchestration layer to coordinate parallel agent teams by updating agent prompts with team coordination protocols, registering orphaned spawn MCP tools, and documenting agent team patterns.

**Context:** Claude Code's Agent Teams feature (Opus 4.6) enables parallel subagent coordination at the IDE level. Sprint 112 adds prompt-level patterns and wires up existing but unregistered MCP tools to support this capability.

---

## Carryover / Prior Work

Sprint 108-111 delivered MCP restoration, orchestration interfaces, and sentinel monitoring. Three spawn handlers (`handle_spawn_subagent`, `handle_update_subagent_status`, `handle_get_subagent_lineage`) were implemented in `spawn_handlers.py` during Sprint 038 but never registered in the MCP server.

---

## Sprint Backlog

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| STORY-112-001 | 5 | P0 | **Orchestrator Team Coordination Protocol** -- Fan-out/fan-in patterns, failure handling, worked example |
| STORY-112-002 | 3 | P0 | **Register Spawn MCP Tools** -- Wire 3 existing handlers into server |
| STORY-112-003 | 3 | P1 | **Blackrod Team Oversight Protocol** -- Merge gate, conflict detection, team BLOB |
| STORY-112-004 | 3 | P1 | **Parallel Council Audit** -- Parallelization guide for cross-council-symmetry |
| STORY-112-005 | 5 | P1 | **SDD Agent Teams Update** -- Dependency graph, parallel dispatch, anti-patterns |
| STORY-112-006 | 0 | P2 | **Sentinel Design Spike** -- Design doc only (no code) |

**Total: 19 points**

---

## Stories

### STORY-112-001: Orchestrator Team Coordination Protocol (5 pts, P0)

Add a "## Team Coordination Protocol" section to the orchestrator agent prompt documenting:
- Team formation rules (1 agent vs N agents based on task independence)
- Fan-out pattern (parallel dispatch via Task tool)
- Fan-in pattern (result collection and synthesis)
- Failure handling (retry/continue/abort when 1 of N fails)
- File conflict prevention (no two parallel agents modify same file)
- Worked example with Anomalon agents

**File:** `.claude/agents/orchestrator.md`

**Acceptance Criteria:**
- [x] "## Team Coordination Protocol" section exists with fan-out/fan-in patterns
- [x] Worked example included
- [x] References spawn_subagent MCP tools for lineage tracking

---

### STORY-112-002: Register Spawn MCP Tools (3 pts, P0)

Three fully-implemented handlers exist in `spawn_handlers.py` but were NOT imported or registered:
- `handle_spawn_subagent` (lineage tracking, depth, parent-child)
- `handle_update_subagent_status` (running/completed/failed)
- `handle_get_subagent_lineage` (recursive CTE for descendants)

**Files:**
- `mcp_servers/agents_mcp/handlers/__init__.py` -- 3 imports + `__all__` entries
- `mcp_servers/agents_mcp/server.py` -- 3 entries in `TOOL_HANDLERS` dict
- `mcp_servers/agents_mcp/tool_definitions.py` -- 3 Tool schema definitions

**Acceptance Criteria:**
- [x] All 3 tools registered in TOOL_HANDLERS
- [x] Tool definitions match handler parameter signatures
- [x] `ruff check` and `mypy` pass on all modified files

---

### STORY-112-003: Blackrod Team Oversight Protocol (3 pts, P1)

Add a "## Team Oversight Protocol" section to blackrod's prompt:
- Team quality gate (verify combined output from N parallel agents)
- Conflict detection (same-file modifications across agents)
- Team-level BLOB evaluation (aggregate predictions/actuals)
- Team Brier score (average of individual scores weighted by complexity)
- Sentinel's role in monitoring parallel team health

**File:** `.claude/agents/blackrod.md`

**Acceptance Criteria:**
- [x] "## Team Oversight Protocol" section exists with merge gate
- [x] Complements (not replaces) existing individual oversight

---

### STORY-112-004: Parallel Council Audit in cross-council-symmetry (3 pts, P1)

Add a "## Parallel Execution Mode" section to the skill:
- Steps 1-2 (map building, pairwise comparison) parallelizable
- Steps 3-5 (classification, actions, routing) sequential (require global view)
- Fan-out template for 3+ council audits
- Merge protocol for combining subagent contract maps

**File:** `.claude/skills/cross-council-symmetry/SKILL.md`

**Acceptance Criteria:**
- [x] "## Parallel Execution Mode" section exists
- [x] Documents which steps parallelize and which don't

---

### STORY-112-005: Subagent-Driven-Development Agent Teams Update (5 pts, P1)

Major update to the SDD skill for parallel team patterns:
- Independence analysis (determine which tasks can run in parallel)
- Dependency graph construction (tasks sharing files = dependent)
- Parallel dispatch + review patterns
- Conflict resolution protocol
- Worked example (5-task plan, 3 parallel + 2 sequential)
- Anti-patterns section
- Team checkpoint protocol

**File:** `.claude/skills/subagent-driven-development/SKILL.md`

**Acceptance Criteria:**
- [x] "## Parallel Team Mode" section with dependency graph analysis
- [x] Worked example included
- [x] Anti-patterns documented
- [x] References MCP spawn tools

---

### STORY-112-006: Spike -- Team-Aware Sentinel Design (0 pts, P2)

Design document only (30-min timebox). No code changes.
- How `sentinel.observations` could track team events
- How `agents.subagent_invocations` relates to team membership
- Proposed (not implemented) schema changes

**File:** `.anomalon/sprints/110/team_sentinel_design.md`

**Acceptance Criteria:**
- [x] Design document exists
- [x] Covers both schema options with recommendation

---

## Execution Order

```
PARALLEL BATCH 1 (no dependencies):
  STORY-112-001 (orchestrator prompt)
  STORY-112-002 (register spawn tools)
  STORY-112-003 (blackrod prompt)
  STORY-112-004 (cross-council skill)

BATCH 2 (after 001 -- references patterns defined there):
  STORY-112-005 (SDD skill update)

BATCH 3 (anytime):
  STORY-112-006 (sentinel design spike)
```

---

## Risk Assessment

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Prompts too prescriptive, limiting flexibility | Medium | Use guidelines not rigid rules; include "adapt to context" |
| Spawn tool registration breaks MCP startup | Low | Handlers have DB-unavailable fallback; test startup |
| Parallel patterns untested in practice | High | Sprint 113 dry-run story to exercise patterns |
| File conflict resolution hard to specify | Medium | Document principle ("no shared files") not complex merge |

---

## Backlog Items Created

| Item | File | Target Sprint |
|------|------|---------------|
| Agent Teams Dry-Run | `.anomalon/sprints/backlog/sprint_113_team_dryrun.md` | 113 |
| MCP Mirroring | `.anomalon/sprints/backlog/sprint_114_mcp_mirroring.md` | 114-116 |

---

## Verification Results

| Check | Command | Result |
|-------|---------|--------|
| Ruff lint | `ruff check mcp_servers/` | 0 errors |
| mypy | `mypy mcp_servers/ --ignore-missing-imports` | 0 errors (89 files) |
| MCP handler tests | `pytest tests/test_mcp_agents.py` | 15/15 passed |
| Full test suite | `pytest tests/` | 1551 passed (12 failed, 43 errors -- all pre-existing) |
