# Sprint 107 Backlog

**Sprint:** 107 -- Foundation + Cartographer MVP
**Date:** 2026-02-05
**Total Points:** 20 (capped)

---

## Story Summary

| ID | Story | Pts | Priority | Owner | Status |
|----|-------|-----|----------|-------|--------|
| 107-001 | MCP Diagnostic Spike | 3 | P0 | devops_dev | TODO |
| 107-002 | Education Engine Schema | 5 | P0 | database_dev | TODO |
| 107-003 | Cartographer MVP | 5 | P1 | sadc-lead | TODO |
| 107-004 | Autoskill Approval Gate | 3 | P1 | symmetry-hunter | TODO |
| 107-005 | Crystallizer Memory Table | 2 | P2 | database_dev | TODO |
| 107-006 | Archive panepistimion | 2 | P2 | sadc-lead | TODO |

---

## Dependency Graph

```
107-001 (MCP Spike)         -- no deps, start immediately
107-006 (Archive)           -- no deps, start immediately
107-002 (Education Schema)  -- depends on migration 068 applied first
107-005 (Crystallizer)      -- depends on 069 applied (for sequence)
107-003 (Cartographer MVP)  -- depends on BLOB protocol understanding
107-004 (Autoskill Gate)    -- no deps, can run in parallel
```

---

## Pre-Existing Artifacts

| Artifact | Path | State |
|----------|------|-------|
| Migration 068 | `alembic_sdlc/versions/8c7ed5fe7943_068_sentinel_fk_constraints.py` | Written, not applied |
| Migration 069 | `alembic_sdlc/versions/069_education_engine_infrastructure.py` | Written, not applied |
| MCP server | `mcp_servers/agents_mcp/server.py` | 266 lines, partially broken |
| Cartographer profile | `.anomalon/sprints/NN0/profiles/cartographer.md` | Profile only, no agent def |
| Panepistimion agent | `.claude/agents/panepistimion.md` | Active, to be archived |
| BLOB protocol | `.anomalon/sprints/NN0/canonical_documents/PROTOCOLS.md` | v1.0 documented |
| Sentinel schema | DB `sdlc` | Complete from Sprint 105/106 |

---

## New Artifacts to Produce

| Story | Artifact | Path |
|-------|----------|------|
| 107-001 | MCP diagnostic report | `.anomalon/sprints/107/mcp_diagnostic_report.md` |
| 107-002 | Applied migrations (DB state) | `engines.engines` table |
| 107-003 | Cartographer agent def | `.claude/agents/cartographer.md` |
| 107-003 | Integrity validator | TBD (likely `backend/` or `scripts/`) |
| 107-003 | Cartographer tests | `tests/test_cartographer.py` |
| 107-004 | Approval gate protocol | `.anomalon/sprints/NN0/canonical_documents/PROTOCOLS.md` (append) |
| 107-005 | Crystallizer migration | `alembic_sdlc/versions/070_crystallizer_memory.py` |
| 107-006 | Archived agent | `.claude/agents/_archived/panepistimion.md` |

---

## Points Breakdown by Category

| Category | Points | Stories |
|----------|--------|---------|
| Diagnostic / Spike | 3 | 107-001 |
| Infrastructure / Schema | 7 | 107-002, 107-005 |
| Verification / Quality | 5 | 107-003 |
| Security / Gate | 3 | 107-004 |
| Housekeeping | 2 | 107-006 |
| **Total** | **20** | |

---

*Backlog defined. Ready for execution.*
