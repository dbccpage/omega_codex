# Sprint 154-0 Kickoff

**Date:** 2026-02-13
**Type:** Cleanup Sprint
**Source:** Sprint 154 Retrospective Action Items
**Facilitator:** Blackrod (Orchestrator)

## Sprint Goal

Close technical debt from Sprint 154 by fixing the crystallizer scan import, adding a live Ollama integration test, and verifying PPT workflow compliance.

## Stories

| Story | Points | Owner | Priority |
|-------|--------|-------|----------|
| STORY-154-0-001: Verify PPT workflow compliance | 1 | scrum_master | P1 |
| STORY-154-0-002: Fix crystallizer_scan import | 4 | developers_dev | P2 |
| STORY-154-0-003: Live Ollama integration test | 3 | qa_dev | P2 |
| **Total** | **8** | | |

## Execution Plan

All three stories are independent and can execute in parallel.

**Recommended order:** 002 (crystallizer fix) -> 003 (integration test) -> 001 (PPT verification)

Code changes first (002, 003), then process verification (001).

## Pre-Flight Status

| Check | Status |
|-------|--------|
| Git branch | main (will create sprint-154-0 at execution) |
| Clean working tree | Verified |
| PostgreSQL | Not required (no DB stories) |
| Ollama | Required for STORY-003 integration test |
| Orphan audit | Clean (no orphaned sprints) |

## Risk Assessment

| Risk | Mitigation |
|------|------------|
| Ollama not available for integration test | Test uses `pytest.mark.skipif` to skip gracefully |
| Crystallizer DB dependency in wrapper | Wrapper delegates to existing `_run_crystallizer_scan_logic` which handles DB internally |
| PPT compliance is process, not code | Story reduced to 1pt verification; existing gates are sufficient |

## Definition of Done

- [ ] `run_crystallizer_scan` importable and callable
- [ ] Integration test exists and skips gracefully without Ollama
- [ ] Sprint 154-0 has kickoff.md, quality_gates.md, review.md (PPT compliance)
- [ ] All existing tests still pass
- [ ] Ruff lint clean
