# Sprint 108 Backlog

**Sprint:** 108 -- MCP Restoration + Orchestration
**Date:** TBD (after Sprint 107 completion)
**Total Points:** 20 (capped)

---

## Story Summary

| ID | Story | Pts | Priority | Owner | Status |
|----|-------|-----|----------|-------|--------|
| 108-001 | MCP Handler Triage | 8 | P0 | devops_dev | TODO |
| 108-002 | WorkUnit Interfaces | 5 | P0 | sadc-lead | TODO |
| 108-003 | Congruence L3 Check | 4 | P1 | cartographer | TODO |
| 108-004 | Commitment/Outcome Rename Phase 1 | 3 | P1 | sadc-lead | TODO |

---

## Dependency Graph

```
108-001 (MCP Triage)        -- depends on Sprint 107 MCP diagnostic report (complete)
108-002 (WorkUnit)          -- no deps on other 108 stories, depends on SYSTEM.md spec
108-003 (L3 Check)          -- depends on Sprint 107 Cartographer L1-L2 (complete)
                               depends on engines.engines table for test data (Sprint 107)
108-004 (Rename Phase 1)    -- depends on 108-001 (MCP tool routing must work first)
```

**Execution order:** 108-001 → 108-004 → 108-002 (parallel) → 108-003

---

## Pre-Existing Artifacts

| Artifact | Path | State |
|----------|------|-------|
| MCP Diagnostic Report | `.anomalon/sprints/108/mcp_diagnostic_report.md` | Complete (Sprint 107) |
| MCP server | `mcp_servers/agents_mcp/server.py` | 267 lines, 6 FAIL handlers identified |
| Tool definitions | `mcp_servers/agents_mcp/tool_definitions.py` | 68KB, ~81 tools |
| Handler modules | `mcp_servers/agents_mcp/handlers/` | 17 files |
| Cartographer MVP (L1-L2) | `scripts/cartographer_validate.py` | Complete, 7 tests |
| Cartographer agent def | `.claude/agents/cartographer.md` | Complete (Sprint 107) |
| PROTOCOLS.md | `.anomalon/canonical_documents/PROTOCOLS.md` | v1.0, BLOB naming |
| SYSTEM.md (WorkUnit spec) | `.anomalon/canonical_documents/SYSTEM.md` | Conceptual definition |
| Workflow value objects | `mcp_servers/agents_mcp/workflow/domain/value_objects.py` | Existing enums |
| Mission aggregate | `backend/domain/orchestration/aggregates/mission.py` | Existing (different concept) |

---

## New Artifacts to Produce

| Story | Artifact | Path |
|-------|----------|------|
| 108-001 | Fixed handler files (6) | `mcp_servers/agents_mcp/handlers/*.py` (in-place fixes) |
| 108-001 | Updated config | `mcp_servers/agents_mcp/config.py` |
| 108-001 | Secretary frontmatter | `.claude/agents/secretary_*.md` |
| 108-001 | MCP handler tests | `tests/test_mcp_handlers.py` |
| 108-002 | WorkUnit interfaces | `backend/domain/orchestration/value_objects/work_unit.py` |
| 108-002 | Interface tests | `tests/test_work_unit_interfaces.py` |
| 108-003 | L3 validation function | `scripts/cartographer_validate.py` (extend) |
| 108-003 | L3 tests | `tests/test_cartographer_validate.py` (extend) |
| 108-004 | Updated protocol docs | `.anomalon/canonical_documents/PROTOCOLS.md` |
| 108-004 | Tool aliases | `mcp_servers/agents_mcp/server.py` + `tool_definitions.py` |
| 108-004 | Updated CLAUDE.md | `CLAUDE.md` |
| 108-004 | Phase 2 scope inventory | `.anomalon/sprints/108/rename_phase2_inventory.md` |

---

## Points Breakdown by Category

| Category | Points | Stories |
|----------|--------|---------|
| Bug Fix / Triage | 8 | 108-001 |
| Architecture / Contracts | 5 | 108-002 |
| Verification / Quality | 4 | 108-003 |
| Naming / Protocol | 3 | 108-004 |
| **Total** | **20** | |

---

## Ratified Roadmap Alignment

| Roadmap Story | Sprint Plan Story | Delta |
|---------------|-------------------|-------|
| 108-001: MCP Handler Triage (8 pts) | STORY-108-001 (8 pts) | Aligned |
| 108-002: WorkUnit Interfaces (5 pts) | STORY-108-002 (5 pts) | Aligned |
| 108-003: Congruence Check (4 pts) | STORY-108-003 (4 pts) | Aligned |
| 108-004: Commitment/Outcome Rename (3 pts) | STORY-108-004 (3 pts) | Scoped to Phase 1 only |

**Note:** STORY-108-004 was scoped down to Phase 1 (docs + aliases) based on code audit finding 56 files / 703+ BLOB references. Full rename deferred to Sprint 110+.

---

*Backlog defined. Ready for execution.*
