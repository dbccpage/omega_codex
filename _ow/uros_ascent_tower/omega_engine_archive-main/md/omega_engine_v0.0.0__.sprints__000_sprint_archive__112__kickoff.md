# Sprint 112 Kickoff: Agent Teams Integration

**Date:** 2026-02-05
**Theme:** Parallel Agent Team Coordination (Opus 4.6)
**Facilitator:** Blackrod
**Sprint Duration:** Standard

---

## Context

Sprint 112 introduces prompt-level and infrastructure-wiring support for Claude Code's Agent Teams feature (Opus 4.6). This capability enables parallel subagent coordination -- dispatching multiple agents concurrently via the Task tool and collecting results.

**Prior Sprints:** Sprints 107-111 restored MCP tools, defined orchestration interfaces, and established sentinel monitoring. Sprint 038 implemented spawn handlers (`spawn_handlers.py`) but never registered them in the MCP server.

**Key Input:** Three fully-implemented handlers exist in `spawn_handlers.py` with DB fallback support but are orphaned (not importable via the MCP server).

---

## Sprint Goal

> Enable Anomalon's orchestration layer to coordinate parallel agent teams by updating agent prompts with team coordination protocols, registering orphaned spawn MCP tools, and documenting agent team patterns.

---

## What We're Building

### 1. Orchestrator Team Coordination Protocol (5 pts) -- STORY-112-001
**Why:** The orchestrator has no guidance on dispatching parallel agent teams. Claude Code supports this natively via multiple Task tool calls in a single message, but the orchestrator prompt doesn't describe the pattern.
**Output:** Fan-out/fan-in patterns, failure handling matrix, file conflict prevention rules, worked example.

### 2. Register Spawn MCP Tools (3 pts) -- STORY-112-002
**Why:** Three working handlers (`spawn_subagent`, `update_subagent_status`, `get_subagent_lineage`) exist but are unreachable. This is a wiring gap, not a code gap.
**Output:** 3 tools registered in `TOOL_HANDLERS`, 3 Tool schemas added, imports wired.

### 3. Blackrod Team Oversight Protocol (3 pts) -- STORY-112-003
**Why:** Blackrod enforces quality on individual agents. With parallel teams, a merge gate is needed to verify combined output before acceptance.
**Output:** Team quality gate, conflict detection table, team-level BLOB evaluation template, team Brier score formula.

### 4. Parallel Council Audit (3 pts) -- STORY-112-004
**Why:** Cross-council symmetry audits of 3+ councils can partially parallelize (Steps 1-2), reducing wall-clock time.
**Output:** Parallelization guide with fan-out template and merge protocol.

### 5. SDD Agent Teams Update (5 pts) -- STORY-112-005
**Why:** The Subagent-Driven-Development skill only describes sequential task dispatch. Parallel team mode requires dependency graph analysis and batch dispatch.
**Output:** Dependency graph construction, parallel dispatch pattern, conflict resolution, worked example (5 tasks: 3 parallel + 2 sequential), checkpoint protocol.

### 6. Sentinel Design Spike (0 pts) -- STORY-112-006
**Why:** Design exploration for how Sentinel should observe team events. No code changes.
**Output:** Design document with schema analysis and recommendation.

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

## Risks and Mitigations

| Risk | Mitigation |
|------|-----------|
| Patterns too rigid | Use "guidelines not rules" language; include "adapt to context" |
| Spawn tools break startup | Handlers have DB-unavailable fallback; verify with import test |
| Patterns untested | Sprint 113 dry-run backlog item to exercise patterns on real work |

---

## Definition of Done

- [ ] All 6 stories complete with acceptance criteria met
- [ ] `ruff check mcp_servers/` -- 0 errors
- [ ] `mypy mcp_servers/ --ignore-missing-imports` -- 0 errors
- [ ] `pytest tests/test_mcp_agents.py` -- all pass
- [ ] Sprint planning docs in `.anomalon/sprints/112/`
- [ ] Backlog items created for Sprint 113 dry-run and Sprint 114 MCP mirroring

---

*Kickoff complete. Executing sprint.*
*-- Blackrod*
