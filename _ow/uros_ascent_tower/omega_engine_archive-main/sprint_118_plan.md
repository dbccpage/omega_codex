# Sprint 118 Plan: DevelopmentEngine -- Tier 3 to Tier 2 Migration

## Sprint Goal

> Build the DevelopmentEngine skeleton and hard gate infrastructure to migrate sprint workflow orchestration from Tier 3 (Agentic/Probabilistic -- LLM prompt text) to Tier 2 (Engine/Deterministic -- Python code). Prove the pattern by enforcing at least one hard gate via Python `Path.exists()` checks instead of SKILL.md text prompts.

**Epic Source:** `.anomalon/sprints/110/epic_education_system.md` (Layer 7: Orchestration Wiring)
**Backlog Source:** `.anomalon/sprints/117/ooutwire_backlog.md` (O1: DevelopmentEngine)
**Points:** 23 (Standard capacity)

## Key Shift

| Feature | Current (Skill-Based) | Target (Engine-Based) |
|---------|----------------------|----------------------|
| Logic | In Markdown Prompt (Probabilistic) | In Python Engine Class (Deterministic) |
| State | Files on Disk (review.md) | Database Row (workflow_runs) |
| Gates | Agent "Please check" | Python exception `GateViolation` |

## Stories (5 stories, 23 points)

### STORY-118-001: Orchestration Schema Migration (5 pts)

New Alembic migration creating `engines.workflow_runs` and `engines.phase_runs` tables.

**Files:**
- `alembic_orchestration/versions/a118001_add_workflow_runs_tables.py`
- `tests/test_orchestration_schema.py` (8 tests)

**Key columns:**
- `workflow_runs`: id, sprint_id, workflow_type, current_phase, status, started_at, completed_at, metadata (jsonb)
- `phase_runs`: id, workflow_run_id (FK), phase_id, agent_code, status, duration_seconds, output_data (jsonb), error_message

---

### STORY-118-002: SprintPhase Enum and Hard Gate Functions (5 pts)

Extract the "HARD BLOCK" text checks from SKILL.md files into pure Python functions with `Path.exists()`.

**Files:**
- `backend/sdlc/development/__init__.py`
- `backend/sdlc/development/gates.py`
- `tests/test_sprint_gates.py` (20 tests)

**Delivers:**
- `SprintPhase` enum: PLANNING, REVIEW, EXECUTION, DEVOPS_REVIEW, RETROSPECTIVE, COMPLETE
- `GateViolation` exception with phase, gate_name, details
- `check_planning_gates()`, `check_review_gates()`, `check_execution_gates()`, `check_retrospective_gates()`
- `enforce_gate(phase, sprint_dir)` dispatcher

---

### STORY-118-003: DevelopmentEngine Skeleton (5 pts, depends on 002, 004)

DevelopmentEngine class following ADR-034-001 pattern (`backend/engines/base.Engine`).

**Files:**
- `backend/sdlc/development/engine.py`
- `backend/engines/__init__.py` (modified -- added export)
- `tests/test_development_engine.py` (14 tests)

**Delivers:**
- Subclass of `Engine` with `name = "development_engine"`
- `process(EngineInput) -> EngineOutput` entry point
- Composes `LinearStateMachine[SprintPhase]`
- `WORKFLOW_REGISTRY` mapping phases to JSON filenames
- `load_workflow_definition()` for loading `.anomalon/workflows/sprint_*.json`
- Gate enforcement via `enforce_gate()` from STORY-118-002
- Returns `EngineOutput.failure()` on gate violation (no exceptions through `process()`)

---

### STORY-118-004: Workflow JSON Loader and PhaseConfig Generator (5 pts)

Typed loader that parses workflow JSON files into `PhaseConfig` objects compatible with `PhaseExecutor`.

**Files:**
- `backend/sdlc/development/workflow_loader.py`
- `tests/test_workflow_loader.py` (17 tests)

**Delivers:**
- `WorkflowDefinition` and `WorkflowStep` dataclasses
- `load_workflow(workflow_type) -> WorkflowDefinition`
- `workflow_to_phase_configs(workflow) -> list[PhaseConfig]`
- `validate_workflow_definition(definition) -> list[str]`
- All 5 existing workflow JSONs load without errors

---

### STORY-118-005: E2E Integration Test (3 pts, depends on 002, 003)

Proves the DevelopmentEngine enforces a hard gate end-to-end.

**Files:**
- `tests/test_development_engine_e2e.py` (9 tests)

**Key tests:**
- Execution blocked without `review.md` -> `EngineOutput.success is False`, error contains "review.md"
- Execution passes with approved `review.md` -> `EngineOutput.success is True`
- Execution blocked with unapproved `review.md` -> still fails
- Planning always passes (no prerequisites)
- Retrospective blocked without `completion.md`
- Full lifecycle gate progression
- All tests use `tmp_path` -- no external dependencies

---

## Execution Order

```
Parallel:  STORY-118-001 (schema)  |  STORY-118-002 (gates)  |  STORY-118-004 (loader)
                                      |                         |
Sequential:                    STORY-118-003 (engine skeleton)
                                      |
Sequential:                    STORY-118-005 (E2E test)
```

## New File Tree

```
backend/sdlc/development/
    __init__.py                       # 002: public API
    engine.py                         # 003: DevelopmentEngine
    gates.py                          # 002: SprintPhase, GateViolation, check_* functions
    workflow_loader.py                # 004: WorkflowDefinition, load_workflow

alembic_orchestration/versions/
    a118001_add_workflow_runs_tables.py   # 001

tests/
    test_orchestration_schema.py      # 001 (8 tests)
    test_sprint_gates.py              # 002 (20 tests)
    test_development_engine.py        # 003 (14 tests)
    test_workflow_loader.py           # 004 (17 tests)
    test_development_engine_e2e.py    # 005 (9 tests)
```

## Deferred to Sprint 119

- Agent invocation during phase execution (PipelineAgentInvoker)
- DB persistence of runs during engine execution (schema created, not wired)
- Skill -> thin-client conversion
- Event Spine integration
- Soviet Inspector code enforcement (ast.parse)
- Parallel agent dispatch

## Verification

```bash
# All Sprint 118 tests pass
pytest tests/test_orchestration_schema.py tests/test_sprint_gates.py tests/test_development_engine.py tests/test_workflow_loader.py tests/test_development_engine_e2e.py -v

# Lint clean
ruff check backend/sdlc/development/ tests/test_orchestration_schema.py tests/test_sprint_gates.py tests/test_development_engine.py tests/test_workflow_loader.py tests/test_development_engine_e2e.py

# Type check clean
mypy backend/sdlc/development/ --ignore-missing-imports

# Gate enforcement proof
python -c "
import asyncio
from backend.sdlc.development.engine import DevelopmentEngine
from backend.engines.base import EngineInput
e = DevelopmentEngine()
r = asyncio.get_event_loop().run_until_complete(
    e.process(EngineInput.create({'sprint_id': 999, 'phase': 'execution'}))
)
assert r.success is False, 'Gate should block -- sprint 999 has no review.md'
print('PASS: Hard gate enforced by Python code')
"
```

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Ruff lint | 0 errors | PASS |
| mypy type check | 0 errors | PASS |
| pytest | All pass (75 new tests) | PASS |
| Downgrade tested | Migration downgrade verified | PASS |
