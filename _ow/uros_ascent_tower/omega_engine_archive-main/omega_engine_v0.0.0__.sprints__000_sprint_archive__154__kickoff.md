# Sprint 154 Kickoff

**Date:** 2026-02-13
**Sprint Goal:** Wire CosmicTier-based model routing into the Diamond Press pipeline so each phase dispatches to the correct LLM provider.
**Theme:** CosmicTier Routing into Diamond Press
**Points Committed:** 18
**Stories:** 5

## Sprint Backlog

| Story | Points | Description |
|-------|--------|-------------|
| STORY-154-001 | 2 | PhaseReceipt telemetry dataclass |
| STORY-154-002 | 5 | Ollama routing in PipelineAgentInvoker |
| STORY-154-003 | 3 | phase_tier_map in DiamondPressConfig |
| STORY-154-004 | 5 | CosmicTier resolution in run_stress_test.py |
| STORY-154-005 | 3 | Comprehensive test suite |

## Dependency Chain

Phase 1 (parallel): 001 + 002
Phase 2 (after 001): 003
Phase 3 (after 002+003): 004
Phase 4 (after all): 005

## Files Modified

| File | Stories |
|------|---------|
| backend/engines/diamond_press.py | 001, 003 |
| backend/education/agent_invoker.py | 002 |
| scripts/run_stress_test.py | 004 |
| tests/test_diamond_press.py | 001, 003, 005 |
| tests/test_pipeline_agent_invoker.py | 002, 005 |
| tests/test_run_stress_test_tiers.py | 004, 005 (new) |
