# Sprint 114 Kickoff: "Wire Pipeline" (Layer 1, Part 1)

**Date:** 2026-02-06
**Theme:** Agent-Pipeline Integration -- build the invoker and wire first 3 phases
**Facilitator:** Blackrod
**Sprint Duration:** Standard

---

## Context

Sprint 114 begins Layer 1 (Agent-Pipeline Integration) from the Epic Education System. Layer 0 is complete (Sprints 110 + 113). The education pipeline infrastructure exists (`EducationPipelineExecutor`, `PhaseExecutor`, `LinearStateMachine`) but lacks the `phase_handler` implementation that actually calls agents. All 5 agent profiles are defined with input/output JSON schemas. MCP `get_agent_prompt` is operational.

**Prior Sprints:** Sprint 110 delivered Layer 0 Part 1 (Event Spine, Sentinel). Sprint 113 delivers Layer 0 Part 2 (Cartographer MCP, Crystallizer, EFF, Skills Parity). Sprint 111-112 handled GitHub Consolidation and Agent Teams.

**Key Input:** Epic Education System Layer 1 stories (L1-001 through L1-008, 35 pts). This sprint covers L1-001 through L1-004 (19 pts). Sprint 115 will cover L1-005 through L1-008 (14 pts).

---

## Sprint Goal

> Build the Pipeline Agent Invoker and wire the first 3 education pipeline phases (OUTLINE, EXPAND, COMPRESS) to their assigned agents via MCP. This enables the first half of the content production pipeline.

---

## What We're Building

### 1. Pipeline Agent Invoker (8 pts) -- L1-001
**Why:** The `EducationPipelineExecutor` accepts a `phase_handler` callable but no implementation exists. The invoker is the bridge between pipeline phases and agent invocations.
**Output:** `PipelineAgentInvoker` class that loads agent prompts via MCP, calls Anthropic API, parses JSON output, emits Event Spine events. 10 tests.

### 2. OUTLINE Phase (3 pts) -- L1-002
**Why:** First real agent-driven phase. Lesson planner produces structured outlines with learning objectives, sections, and Bloom's taxonomy alignment.
**Output:** `outline.py` phase module with input preparation and output validation. 6 tests.

### 3. EXPAND Phase / Monkey (5 pts) -- L1-003
**Why:** Monkey takes the outline and produces an expansive first draft with hooks, analogies, claims, and thought experiments.
**Output:** `expand.py` phase module with coverage validation (all outline sections expanded). 7 tests.

### 4. COMPRESS Phase / Jester (3 pts) -- L1-004
**Why:** Jester red-teams and compresses the expanded draft. Removes fluff, attacks weak claims, produces attack report.
**Output:** `compress.py` phase module with compression validation and attack report. 6 tests.

---

## Execution Order

```
SEQUENTIAL (each builds on prior):
  L1-001 (Pipeline Agent Invoker) -- core infrastructure
  L1-002 (OUTLINE Phase) -- first phase, validates invoker
  L1-003 (EXPAND Phase) -- reads outline output
  L1-004 (COMPRESS Phase) -- reads expanded output
```

---

## Risks and Mitigations

| Risk | Mitigation |
|------|------------|
| Agent output not valid JSON | JSON parsing with fallback extraction; retry on parse failure |
| MCP server not running during tests | All tests mock MCP calls |
| Anthropic API rate limiting | Exponential backoff retry; mocked responses in tests |
| Jester dual-role confusion | Phase context in input distinguishes content compression from org role |

---

## Definition of Done

- [ ] All 4 stories complete with tests
- [ ] `ruff check backend/education/ tests/` -- 0 errors
- [ ] `pytest tests/test_pipeline_agent_invoker.py tests/test_phase_outline.py tests/test_phase_expand.py tests/test_phase_compress.py` -- all 29 pass
- [ ] No new DB migrations required
- [ ] Retrospective written

---

*Kickoff complete. Awaiting review approval.*
*-- Blackrod*
