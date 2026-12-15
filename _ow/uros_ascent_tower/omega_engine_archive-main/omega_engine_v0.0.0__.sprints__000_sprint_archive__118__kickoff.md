# Sprint 118 Kickoff

**Date:** 2026-02-06
**Sprint:** 118 -- "DevelopmentEngine -- Tier 3 to Tier 2 Migration"
**Type:** Architecture / Engine Infrastructure
**Branch:** sprint-113 (shared branch)
**Capacity:** 23 points

## Sprint Goal

Build the DevelopmentEngine skeleton and hard gate infrastructure to migrate sprint workflow orchestration from Tier 3 (Agentic/Probabilistic -- LLM prompt text) to Tier 2 (Engine/Deterministic -- Python code). Prove the pattern by enforcing at least one hard gate via Python `Path.exists()` checks instead of SKILL.md text prompts.

## Backlog Source

`.anomalon/sprints/117/ooutwire_backlog.md` -- O1: DevelopmentEngine
Epic: `.anomalon/sprints/110/epic_education_system.md` (Layer 7: Orchestration Wiring)

## Architecture Decision Records

- **ADR-118-001:** DevelopmentEngine subclasses `Engine` (ADR-034-001 pattern), NOT `WorkflowExecutor`. Follows the unified engine architecture established in Sprint 103-105.
- **ADR-118-002:** Gate enforcement uses Python `Path.exists()` for file presence checks. Gates are pure functions returning `list[str]` violations, with `enforce_gate()` raising `GateViolation` exception.
- **ADR-118-003:** Workflow JSON files are loaded via typed `WorkflowDefinition` dataclass, converted to `PhaseConfig` for PhaseExecutor compatibility.

## Stories

| # | Story | Points | Owner | Status |
|---|-------|--------|-------|--------|
| 001 | Orchestration Schema Migration | 5 | developers | Complete |
| 002 | SprintPhase Enum and Hard Gate Functions | 5 | developers | Complete |
| 003 | DevelopmentEngine Skeleton | 5 | developers | Complete |
| 004 | Workflow JSON Loader and PhaseConfig Generator | 5 | developers | Complete |
| 005 | E2E Integration Test | 3 | developers | Complete |

**Total:** 23 points across 5 stories.

## Execution Plan

- **Parallel (Batch 1):** Stories 001, 002, 004 -- independent modules
- **Sequential (Batch 2, after 002+004):** Story 003 -- composes gates and workflow loader
- **Sequential (Batch 3, after 002+003):** Story 005 -- E2E proof of gate enforcement

## Definition of Done

- All 75 new tests pass (target: 44+ minimum, actual: 75)
- Ruff lint: 0 errors on all new files
- mypy: 0 errors on all new files
- Regression: existing test suite unaffected
- All 5 real workflow JSONs load without errors
- Migration downgrade drops tables in correct FK order
- Gate enforcement proof: `DevelopmentEngine.process()` blocks execution without approved `review.md`

## Dependencies

- `backend/engines/base.py` -- Engine base class (ADR-034-001)
- `backend/sdlc/shared/phase_executor.py` -- PhaseConfig, PhaseExecutor
- `backend/sdlc/shared/state_machine.py` -- LinearStateMachine
- `.anomalon/workflows/sprint_*.json` -- 5 workflow JSON definitions

## Risks

- Schema migration not wired to engine execution yet (deferred to Sprint 119)
- Agent invocation during phase execution not implemented (deferred)
- Event Spine integration not connected (deferred)

## New File Inventory (10 new, 1 modified)

| File | Story |
|------|-------|
| `alembic_orchestration/versions/a118001_add_workflow_runs_tables.py` | 001 |
| `backend/sdlc/development/__init__.py` | 002 |
| `backend/sdlc/development/gates.py` | 002 |
| `backend/sdlc/development/workflow_loader.py` | 004 |
| `backend/sdlc/development/engine.py` | 003 |
| `backend/engines/__init__.py` (modified) | 003 |
| `tests/test_orchestration_schema.py` | 001 |
| `tests/test_sprint_gates.py` | 002 |
| `tests/test_development_engine.py` | 003 |
| `tests/test_workflow_loader.py` | 004 |
| `tests/test_development_engine_e2e.py` | 005 |
