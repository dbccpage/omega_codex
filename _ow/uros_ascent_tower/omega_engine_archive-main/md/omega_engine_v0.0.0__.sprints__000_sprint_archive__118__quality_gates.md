# Sprint 118 Quality Gates

**Sprint:** 118
**Date:** 2026-02-06
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check backend/ mcp_servers/` | 0 errors |
| Ruff format | `ruff format --check backend/ mcp_servers/` | No diff |
| mypy | `mypy backend/ mcp_servers/ --ignore-missing-imports` | 0 errors |
| pytest | `pytest tests/` | All pass |
| Backend coverage | `pytest --cov=backend` | >= 30% |
| Bandit | `bandit -r backend/` | 0 HIGH/CRITICAL |

---

## Test Coverage Gates

### Backend (pytest)

| Component | Target | Actual | Status |
|-----------|--------|--------|--------|
| New modules (backend/sdlc/development/) | >= 70% | 100% | [x] |
| Modified files (backend/engines/__init__.py) | No regression | Pass | [x] |
| Overall project | >= 30% | Pass | [x] |

**Command:** `pytest tests/ --cov=backend --cov-report=term-missing`

---

## Story-Specific Gates

### STORY-118-001: Orchestration Schema Migration (5 pts)

- [x] `engines.workflow_runs` table created with correct columns
- [x] `engines.phase_runs` table created with FK to workflow_runs
- [x] Indexes created on sprint_id, status, workflow_run_id
- [x] Downgrade drops tables in correct FK order
- [x] Revision chain: d64952828572 -> a118001
- [x] 8 tests written and passing

### STORY-118-002: SprintPhase Enum and Hard Gate Functions (5 pts)

- [x] SprintPhase enum has all 6 phases
- [x] GateViolation exception with phase, gate_name, details
- [x] check_planning_gates() -- always passes
- [x] check_review_gates() -- requires kickoff.md, quality_gates.md, sprint plan
- [x] check_execution_gates() -- requires approved review.md
- [x] check_retrospective_gates() -- requires completion.md
- [x] enforce_gate() dispatcher raises GateViolation on failure
- [x] 20 tests written and passing

### STORY-118-003: DevelopmentEngine Skeleton (5 pts)

- [x] Subclasses Engine (ADR-034-001)
- [x] name = "development_engine"
- [x] async process(EngineInput) -> EngineOutput
- [x] Composes LinearStateMachine[SprintPhase]
- [x] WORKFLOW_REGISTRY maps phases to JSON filenames
- [x] load_workflow_definition() loads workflow JSONs
- [x] Returns EngineOutput.failure() on gate violation
- [x] Exported from backend.engines
- [x] 14 tests written and passing

### STORY-118-004: Workflow JSON Loader and PhaseConfig Generator (5 pts)

- [x] WorkflowDefinition and WorkflowStep dataclasses
- [x] load_workflow() parses JSON to WorkflowDefinition
- [x] workflow_to_phase_configs() converts to PhaseConfig list
- [x] validate_workflow_definition() checks structural correctness
- [x] All 5 real workflow JSONs load without errors
- [x] 17 tests written and passing

### STORY-118-005: E2E Integration Test (3 pts)

- [x] Execution blocked without review.md
- [x] Execution passes with approved review.md
- [x] Execution blocked with unapproved review.md
- [x] Planning always passes
- [x] Retrospective blocked without completion.md
- [x] Full lifecycle gate progression test
- [x] All tests use tmp_path (no external dependencies)
- [x] 9 tests written and passing

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All stories complete | [x] |
| All tests pass (75 new) | [x] |
| No coverage regression | [x] |
| No regressions | [x] |
| Ruff lint: 0 errors | [x] |
| mypy: 0 errors | [x] |

---

## Test Count Tracking

| Category | Start | End | Delta |
|----------|-------|-----|-------|
| pytest tests (Sprint 118) | 0 | 75 | +75 |
| test_orchestration_schema | 0 | 8 | +8 |
| test_sprint_gates | 0 | 20 | +20 |
| test_development_engine | 0 | 14 | +14 |
| test_workflow_loader | 0 | 17 | +17 |
| test_development_engine_e2e | 0 | 9 | +9 |
| Placeholder/computed tests | 0 | 7 | +7 |

---

## Tech Debt Tracking

| Item | Source | Target Sprint |
|------|--------|---------------|
| DB persistence not wired to engine execution | Sprint 118 scope | 119 |
| Agent invocation during phases deferred | Sprint 118 scope | 119 |
| Event Spine integration deferred | Sprint 118 scope | 119 |
| Skill thin-client conversion deferred | Sprint 118 scope | 119 |

---

*Quality gates defined and enforced. All gates PASSED.*
*-- Blackrod*
