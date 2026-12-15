# Sprint 108 Kickoff: MCP Restoration + Orchestration

**Date:** TBD (after Sprint 107 completion)
**Theme:** "The Tools Work"
**Facilitator:** Blackrod
**Sprint Duration:** Standard (per empirical velocity measurement)

---

## Context

Sprint 108 is the second sprint under the **ratified 4-sprint roadmap** (107-110) produced by the 4-player debate (Claude Opus 4.5, Gemini 3.5 High, Grok, NotebookLLM). The roadmap was ratified on 2026-02-05.

**Prior Sprint:** Sprint 107 (Foundation + Cartographer MVP) -- delivered MCP diagnostic report, Cartographer L1-L2 validation, Education Engine schema, and Crystallizer memory table.

**Key Input:** The MCP Diagnostic Report (STORY-107-001) found 63 handlers: 23 PASS, 34 WARN, 6 FAIL. All 6 failures are KeyError bugs from parameter name mismatches.

**Key Constraint:** 20 pts/sprint cap until empirical velocity is established.

---

## Sprint Goal

> Restore working MCP tools and define orchestration interfaces. The system's tools must function reliably before content production begins in Sprint 109.

---

## What We're Building

### 1. MCP Handler Triage (8 pts) -- STORY-108-001
**Why:** 6 MCP handlers crash with KeyError bugs. The diagnostic from Sprint 107 identified all root causes. This story fixes them and verifies the 6 MVP tools work end-to-end.
**Output:** 6 bug fixes, config cleanup, parameter audit. All 6 MVP tools verified.

### 2. WorkUnit Interfaces (5 pts) -- STORY-108-002
**Why:** The Education Engine needs typed contracts for orchestrator→engine→agent handoffs. Currently no WorkUnit class exists -- only a conceptual definition in SYSTEM.md.
**Output:** `WorkUnit`, `WorkUnitDispatch`, `EngineResult` frozen dataclasses with tests.

### 3. Congruence L3 Check (4 pts) -- STORY-108-003
**Why:** Cartographer can verify files exist (L1) and match schemas (L2), but cannot verify database claims. An agent claiming "seeded 8 rows" goes unchecked. L3 closes this gap.
**Output:** `validate_db_claims()` function extending existing Cartographer code.

### 4. Commitment/Outcome Rename Phase 1 (3 pts) -- STORY-108-004
**Why:** Debate consensus (3/4 players) agreed to rename "BLOB" terminology. Phase 1 updates the protocol docs and adds MCP tool aliases (`submit_commitment`, `submit_outcome`).
**Output:** Updated PROTOCOLS.md, MCP tool aliases, CLAUDE.md update.

---

## Execution Order

```
Phase 1: STORY-108-001 (MCP Triage) -- unblocks MVP tool verification
Phase 2: STORY-108-004 (Rename Phase 1) -- builds on 108-001 MCP work
Phase 3: STORY-108-002 (WorkUnit Interfaces) -- independent of MCP fixes
Phase 4: STORY-108-003 (L3 Check) -- depends on DB being available
Final:   Exit criteria validation + sprint review
```

---

## Exit Criteria (Must-Pass)

- [ ] 6 MVP tools work: `get_agent_prompt`, `list_agents`, `submit_commitment`, `submit_outcome`, `find_expert`, `get_agent_skills`
- [ ] Congruence score calculable for any BLOB-2

---

## Known Risks

| Risk | Mitigation |
|------|------------|
| MCP handler fixes cause regressions | Test each handler individually; run full test suite |
| WorkUnit conflicts with existing workflow types | Audit UOWStatus and Mission before design |
| L3 DB check fails on CI | Mark as integration tests; skip if DB unavailable |
| Rename scope creep beyond Phase 1 | Strict scope: docs + aliases only |

---

## Carry-Forward Tech Debt

From Sprint 106/107 retros (tracked, not sprint stories):
- ORM Base split-brain refactor
- conftest.py manual workarounds
- requirements-dev.txt audit
- sentinel_poller deployment
- Dynamic module loading in evaluation_handlers.py (from 108 code audit)

---

## Team Assignments

| Agent | Stories |
|-------|---------|
| devops_dev | 108-001 |
| sadc-lead | 108-002, 108-004 |
| cartographer | 108-003 |

---

*Sprint 108 kicked off. Blackrod is watching.*
