# Sprint 107 Kickoff: Foundation + Cartographer MVP

**Date:** 2026-02-05
**Theme:** "The System Sees Itself"
**Facilitator:** Blackrod
**Sprint Duration:** Standard (per empirical velocity measurement)

---

## Context

Sprint 107 is the first sprint under the **ratified 4-sprint roadmap** (107-110) produced by the 4-player debate (Claude Opus 4.5, Gemini 3.5 High, Grok, NotebookLLM). The roadmap was ratified on 2026-02-05.

**Prior Sprint:** Sprint 106 (Sentinel Activation) -- 18/18 points delivered. Sentinel polling, orphan detection, calibration monitoring, auto-escalation, and CLI dashboard all operational.

**Key Constraint:** 20 pts/sprint cap until empirical velocity is established.

---

## Sprint Goal

> Establish schema reality and basic verification. The system must see its own state truthfully before building on top of it.

---

## What We're Building

### 1. MCP Diagnostic Spike (3 pts) -- STORY-107-001
**Why:** The MCP server is "partially broken" (ratified status). Before Sprint 108 can fix handlers, we need a clear inventory of what works, what fails, and why.
**Output:** `107/mcp_diagnostic_report.md`

### 2. Education Engine Schema (5 pts) -- STORY-107-002
**Why:** The education domain needs real database backing. Migration 069 is written but not applied.
**Output:** `engines.engines` table with seeded hierarchy.

### 3. Cartographer MVP (5 pts) -- STORY-107-003
**Why:** Agents currently self-report success without verification. Cartographer provides the first integrity check.
**Output:** `validate_blob_integrity()` with L1 (file exists) + L2 (schema valid) checks.

### 4. Autoskill Approval Gate (3 pts) -- STORY-107-004
**Why:** P0 Kill Chain (all 4 debate players agreed). Autoskill can currently propose skill changes without oversight.
**Output:** Documented gate protocol with Symmetry Hunter review step.

### 5. Crystallizer Memory Table (2 pts) -- STORY-107-005
**Why:** Foundation for the Crystallizer Agent (Sprint 111). Repeated resolutions need storage.
**Output:** `sentinel.crystallizer_memory` migration applied.

### 6. Archive panepistimion (2 pts) -- STORY-107-006
**Why:** Agent pruning (ratified Q11). Responsibilities distributed across specialized councils.
**Output:** Agent moved to `_archived/`.

---

## Execution Order

```
Day 1: STORY-107-001 (MCP Spike) + STORY-107-006 (Archive) -- unblock dependencies
Day 2: STORY-107-002 (Education Schema) + STORY-107-005 (Crystallizer Table)
Day 3: STORY-107-003 (Cartographer MVP)
Day 4: STORY-107-004 (Autoskill Gate) + integration verification
Day 5: Exit criteria validation + review
```

---

## Exit Criteria (Must-Pass)

- [ ] MCP server starts (even if handlers fail)
- [ ] Cartographer rejects a BLOB-2 with missing artifact
- [ ] `sentinel.crystallizer_memory` table exists

---

## Known Risks

| Risk | Mitigation |
|------|------------|
| MCP server won't start at all | Time-boxed spike; escalate to 108 if deep |
| ORM split-brain from Sprint 106 | Use raw SQL where needed; don't refactor now |
| Cartographer scope creep to L3 | Strict L1-L2 only; L3 is Sprint 108 |

---

## Carry-Forward Tech Debt

From Sprint 106 retro (tracked, not sprint stories):
- ORM Base split-brain refactor
- conftest.py manual workarounds
- requirements-dev.txt audit
- sentinel_poller deployment

---

## Team Assignments

| Agent | Stories |
|-------|---------|
| devops_dev | 107-001 |
| database_dev | 107-002, 107-005 |
| sadc-lead | 107-003, 107-006 |
| symmetry-hunter | 107-004 |

---

*Sprint 107 kicked off. Blackrod is watching.*
