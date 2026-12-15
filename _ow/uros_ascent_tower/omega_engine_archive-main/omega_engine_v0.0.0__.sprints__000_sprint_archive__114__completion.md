# Sprint 114 Completion

**Sprint:** 114 -- "Wire Pipeline"
**Date:** 2026-02-06
**Status:** COMPLETE
**Branch:** sprint-113 (shared with Sprint 113/115 -- process note)

---

## Summary

Sprint 114 wires the first 3 education pipeline phases (OUTLINE, EXPAND, COMPRESS) to real agent invocations via the new `PipelineAgentInvoker`. Also reconciles the github-mgr agent with the github skill to eliminate 340 lines of duplication.

## Stories Completed

| Story | Points | Status |
|-------|--------|--------|
| L1-001: Pipeline Agent Invoker | 8 | COMPLETE |
| L1-002: OUTLINE Phase (lesson_planner) | 3 | COMPLETE |
| L1-003: EXPAND Phase (Monkey) | 5 | COMPLETE |
| L1-004: COMPRESS Phase (Jester) | 3 | COMPLETE |
| GH-001: Reconcile github-mgr with github skill | 5 | COMPLETE |
| **Total** | **24** | **100%** |

## New Files Created

| File | Story | Lines | Purpose |
|------|-------|-------|---------|
| `backend/education/agent_invoker.py` | L1-001 | 311 | PipelineAgentInvoker -- MCP + Anthropic API integration |
| `backend/education/phases/outline.py` | L1-002 | 171 | OUTLINE phase: prepare, validate, parse, write |
| `backend/education/phases/expand.py` | L1-003 | 185 | EXPAND phase with confidence mapping |
| `backend/education/phases/compress.py` | L1-004 | 166 | COMPRESS phase with attack report validation |
| `tests/test_pipeline_agent_invoker.py` | L1-001 | 297 | 10 tests for invoker |
| `tests/test_phase_outline.py` | L1-002 | 137 | 10 tests for outline phase |
| `tests/test_phase_expand.py` | L1-003 | 171 | 12 tests for expand phase |
| `tests/test_phase_compress.py` | L1-004 | 180 | 15 tests for compress phase |

## Files Modified

| File | Story | Change |
|------|-------|--------|
| `.anomalon/agents/jester.md` | L1-004 (prereq) | Added COMPRESS pipeline section + output schema |
| `.anomalon/agents/github-mgr.md` | GH-001 | v9 (529 lines) -> v10 (189 lines), removed duplicated sections |
| `.claude/agents/github-mgr.md` | GH-001 | Synced with .anomalon/ copy |

## Test Results

```
47 passed in 1.55s
- test_pipeline_agent_invoker.py: 10/10
- test_phase_outline.py: 10/10
- test_phase_expand.py: 12/12
- test_phase_compress.py: 15/15
```

## Key Decisions

1. **Module-level anthropic import**: Moved from lazy import inside `_call_agent()` to module-level for testability via `unittest.mock.patch`
2. **Categorical confidence accepted**: Monkey agent uses `high|medium|low`, mapped to `0.8/0.5/0.2` in expand phase, stored as both `confidence` (categorical) and `confidence_numeric` (float)
3. **Jester dual-role context**: `phase_context: "education_pipeline_compress"` distinguishes pipeline use from organizational hubris detection
4. **github-mgr 64% reduction**: Sections 4/5/6/7/9 removed (340 lines of duplication with github skill v2.0.0), replaced with 22-line cross-reference table
