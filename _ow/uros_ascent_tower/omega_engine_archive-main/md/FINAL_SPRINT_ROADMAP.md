# Final Sprint Roadmap: Debate Consensus

**Date:** 2026-02-05
**Participants:** Claude Opus 4.5, Gemini 3.5 High, Grok (Jester), NotebookLLM
**Moderator:** ooutwire
**Status:** RATIFIED

---

## Executive Summary

After 4-player debate with Red Team cross-examination and 15 clarifying questions, the council has reached consensus on a **4-sprint roadmap** (107-110) with the following principles:

1. **107+ numbering** (continuation, not refounding)
2. **20 pts/sprint cap** until empirical velocity established
3. **Cartographer in Sprint 107** (moved earlier per Gemini/Grok)
4. **Graphiti deferred to Sprint 110+** (filesystem first per Gemini)
5. **Content production in Sprint 109** with MVP verification (compromise)
6. **BLOB → Commitment/Outcome rename** (unanimous)

---

## Ratified Decisions

### From ooutwire Answers (Questions 1-15)

| Decision | Ruling | Source |
|----------|--------|--------|
| Sprint numbering | **107+** | Q1 |
| Velocity cap | **20 pts/sprint** | Q2 |
| MCP status | **Partially broken** — diagnostic spike first | Q3 |
| Neo4j | **Docker local** (already configured) | Q4a |
| WordPress | **Existing integration** (publisher exists) | Q4b |
| Content timing | **MVP verification acceptable** | Q5 |
| Crystallizer threshold | **5 identical resolutions** | Q6 |
| EFF formula | **Utility (1-10), not Revenue** | Q7 |
| Magic Gap detection | **BLOB integrity first** | Q8 |
| Education MCP | **Orchestrator manages transitions** | Q9 |
| Physical artifacts | **L1-L3 verification** | Q10 |
| Agent pruning | **Archive panepistimion only** | Q11 |
| Event Spine | **Postgres only** | Q12 |
| Crystallizer state | **New table in sentinel schema** | Q13 |
| Enforcement model | **Tiered (AUTO/L4/L3)** | Q14 |
| Meta-Agent | **Separate from Monkey** | Q15 |

### From Debate Consensus

| Topic | Position | Agreed By |
|-------|----------|-----------|
| P0 Kill Chains | Calibration Poisoning + Autoskill Poison | All 4 players |
| MCP approach | Hybrid (fix existing + rebuild broken) | All 4 players |
| Memory Phase 1 | Filesystem (Confucius) first | All 4 players |
| BLOB naming | Rename to Commitment/Outcome | Opus, Gemini, NLLM (3/4) |

---

## Sprint Sequence

### Sprint 107: Foundation + Cartographer MVP

**Theme:** "The System Sees Itself"
**Points:** 20 (capped)
**Goal:** Schema reality + basic verification

| Story | Points | Description |
|-------|--------|-------------|
| 107-001 | 3 | **MCP Diagnostic Spike** — Start server, capture errors, document what's broken |
| 107-002 | 5 | **Education Engine Schema** — `education_engine` + sub-engines in DB |
| 107-003 | 5 | **Cartographer MVP** — `validate_blob_integrity()` with L1-L2 checks (file existence + schema) |
| 107-004 | 3 | **Autoskill Approval Gate** — Symmetry Hunter audit before skill commits |
| 107-005 | 2 | **Crystallizer Memory Table** — Migration 068 in sentinel schema |
| 107-006 | 2 | **Archive panepistimion** — Move to `_archived/`, update agent registry |

**Exit Criteria:**
- [ ] MCP server starts (even if handlers fail)
- [ ] Cartographer rejects a BLOB-2 with missing artifact
- [ ] `sentinel.crystallizer_memory` table exists

---

### Sprint 108: MCP Restoration + Orchestration

**Theme:** "The Tools Work"
**Points:** 20 (capped)
**Goal:** Working MCP tools + orchestration interfaces

| Story | Points | Description |
|-------|--------|-------------|
| 108-001 | 8 | **MCP Handler Triage** — Based on 107-001 findings, fix DB-dependent handlers |
| 108-002 | 5 | **WorkUnit Interfaces** — Define input/output contracts for Education Engine |
| 108-003 | 4 | **Congruence Check** — Cartographer L3 check (DB row verification) |
| 108-004 | 3 | **Commitment/Outcome Rename** — Update PROTOCOLS.md, MCP tools, schema |

**Exit Criteria:**
- [ ] 6 MVP tools work: `get_agent_prompt`, `list_agents`, `submit_commitment`, `submit_outcome`, `find_expert`, `get_agent_skills`
- [ ] Congruence score calculable for any BLOB-2

---

### Sprint 109: First Content

**Theme:** "Proof of Life"
**Points:** 20 (capped)
**Goal:** Lesson 003 produced under MVP verification

| Story | Points | Description |
|-------|--------|-------------|
| 109-001 | 8 | **Lesson 003 Production** — Quantum Bridge, manually orchestrated through Monkey→Jester→pedagogy |
| 109-002 | 5 | **Cartographer Full Integration** — Verify Lesson 003 against L1-L3 checks |
| 109-003 | 4 | **Pedagogy Validation** — pedagogy agent reviews learning objectives |
| 109-004 | 3 | **WordPress E2E Test** — Verify existing publisher code works |

**Exit Criteria:**
- [ ] `lessons/003/` exists with valid schema
- [ ] Cartographer Congruence ≥ 0.9 for Lesson 003 BLOB-2
- [ ] WordPress draft created (not published)

---

### Sprint 110: Memory + Distribution

**Theme:** "The System Remembers"
**Points:** 20 (capped)
**Goal:** Filesystem memories + Lesson 003 published

| Story | Points | Description |
|-------|--------|-------------|
| 110-001 | 5 | **Confucius Filesystem Memories** — Hindsight notes, calibration history |
| 110-002 | 5 | **Lesson 003 WordPress Publish** — Full pipeline: draft → review → publish |
| 110-003 | 5 | **Lesson 004 Started** — Conservation/Thermodynamics outline |
| 110-004 | 3 | **Sentinel Automated L3** — AUTO level enforcement for Brier > 0.30 |
| 110-005 | 2 | **EFF Manual Baseline** — Assign Utility (1-10) to all active agents |

**Exit Criteria:**
- [ ] Lesson 003 visible on WordPress
- [ ] `.anomalon/calibration/` has agent memory files
- [ ] Sentinel auto-logs warnings without human approval

---

## Deferred to Sprint 111+

| Item | Reason | Target Sprint |
|------|--------|---------------|
| Graphiti/Neo4j | Filesystem first; avoid complexity | 111 |
| Crystallizer Agent | Needs execution_logs data | 111 |
| EFF Automation | Needs 2 sprints of manual data | 112 |
| Event Spine Topology | Needs BLOB integrity working first | 112 |
| Lesson 004 Full | Depends on Lesson 003 success | 111 |

---

## Points Summary

| Sprint | Theme | Points | Cumulative |
|--------|-------|--------|------------|
| 107 | Foundation + Cartographer MVP | 20 | 20 |
| 108 | MCP + Orchestration | 20 | 40 |
| 109 | First Content | 20 | 60 |
| 110 | Memory + Distribution | 20 | 80 |

**Total: 80 points across 4 sprints** (vs. original 156 across 6)

---

## Key Changes from Original Proposals

| Original (Opus) | Final | Reason |
|-----------------|-------|--------|
| 26 pts/sprint | 20 pts/sprint | NLLM critique: no empirical basis |
| Cartographer MVP in 107, Full in 109 | MVP in 107, Full in 108-109 | Gemini: verification before content |
| Graphiti in 112 | Deferred to 111+ | Gemini: filesystem first |
| 6 sprints | 4 sprints | Tighter scope, measure velocity |
| Keep BLOB naming | Rename to Commitment/Outcome | 3/4 consensus |

---

## Open Items for Sprint 107 Kickoff

1. **MCP Diagnostic** — Run 30-min spike before sprint starts
2. **Migration 068** — Write `crystallizer_memory` table migration
3. **Congruence Formula** — Ratify: `1 - (delta / claims)` where delta = |LogClaims - PhysicalEvidence|

---

*Consensus document ratified by 4-player debate. Fine-tuning permitted per ooutwire directive: "We can fine tune the sprints as we get to them."*
