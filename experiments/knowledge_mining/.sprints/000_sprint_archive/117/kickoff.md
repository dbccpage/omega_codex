# Sprint 117 Kickoff

**Date:** 2026-02-06
**Sprint:** 117 -- "Sprint Lifecycle Pipeline -- DevelopmentEngine & Hardened Gates"
**Type:** Architecture / Engine Infrastructure
**Branch:** sprint-117
**Capacity:** 25 points

## Sprint Goal

Migrate sprint workflow control from Tier 3 (prompt-based/probabilistic) to Tier 2 (engine-based/deterministic). Create a DevelopmentEngine class that executes JSON workflow definitions, replace prompt-based "hard blocks" with Python code enforcement, operationalize Soviet Inspector via AST, and wire Event Spine for retrospectives.

## Backlog Source

`.anomalon/sprints/117/ooutwire_backlog.md` -- single objective from ooutwire:
- O1: Build Sprint Lifecycle Pipeline with DevelopmentEngine, hardened gates, AST inspector, and Event Spine

## Architecture Decision Records

- **ADR-117-001:** DevelopmentEngine composes WorkflowExecutor, does NOT extend Engine (base). The poll-based job-queue `Engine` base class is mismatched for workflow orchestration.
- **ADR-117-002:** New sub-packages `backend/engine_lib/gates/` and `backend/engine_lib/events/` for reusable gate checks and sprint event emission.

## Stories

| # | Story | Points | Owner | Batch |
|---|-------|--------|-------|-------|
| 001 | DevelopmentEngine Core | 8 | developers | Batch 1 |
| 002 | Hardened Gate System | 5 | developers | Batch 2 |
| 003 | AST-Based Soviet Inspector | 5 | developers | Batch 3 |
| 004 | Event Spine Wiring | 3 | developers | Batch 1 |
| 005 | Pipeline Manifest | 3 | developers | Batch 1 |
| 006 | sprint_devops_review Verification | 1 | developers | Batch 0 (PRE-COMPLETE) |

**Total:** 25 points across 4 execution batches.

## Execution Plan

- **Batch 0** (immediate): STORY-117-006 -- verification only, no code needed
- **Batch 1** (3 parallel subagents): Stories 001, 004, 005 -- independent core modules
- **Batch 2** (after 001): Story 002 -- integrates with DevelopmentEngine's gate registry
- **Batch 3** (after 002): Story 003 -- integrates with GateRegistry

## Definition of Done

- All tests pass (target: 42+ tests minimum)
- Ruff lint: 0 errors on all new files
- Regression tests: existing test suite passes
- All new modules importable standalone
- 13 new files created per file inventory

## Dependencies

- `backend/orchestration/workflow_executor.py` -- compose with for DevelopmentEngine
- `backend/sdlc/construction.py` -- state management patterns
- `backend/education/agent_invoker.py` -- agent invocation pattern
- `.anomalon/workflows/sprint_*.json` -- workflow JSON definitions

## Risks

- WorkflowExecutor interface may need adaptation for DevelopmentEngine composition
- AST-based test quality gate may flag existing tests requiring remediation
- Event Spine in-memory store is temporary; DB-backed store deferred to future sprint
