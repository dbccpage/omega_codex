# Sprint 117 Quality Gates

**Sprint:** 117
**Date:** 2026-02-06
**Enforcer:** Blackrod

---

## Pre-Merge Gates

All PRs must pass before merge:

| Gate | Command | Threshold |
|------|---------|-----------|
| Ruff lint | `ruff check backend/engine_lib/gates/ backend/engine_lib/events/ backend/engine_lib/engines/development_engine.py backend/engine_lib/engines/pipeline_manifest.py` | 0 errors |
| Ruff format | `ruff format --check backend/engine_lib/gates/ backend/engine_lib/events/ backend/engine_lib/engines/development_engine.py backend/engine_lib/engines/pipeline_manifest.py` | No diff |
| pytest (sprint) | `pytest tests/test_development_engine.py tests/test_development_engine_gates.py tests/test_quality_gate_ast.py tests/test_sprint_events.py tests/test_pipeline_manifest.py -v` | 42+ pass |
| pytest (regression) | `pytest tests/ --ignore=tests/test_development_engine.py --ignore=tests/test_development_engine_gates.py --ignore=tests/test_quality_gate_ast.py --ignore=tests/test_sprint_events.py --ignore=tests/test_pipeline_manifest.py` | All pass |
| Soviet Inspector | `python scripts/test_quality_inspector.py` | 0 weak assertions |

---

## Test Coverage Gates

### Backend (pytest)

| Component | Target | Actual | Status |
|-----------|--------|--------|--------|
| New modules (engine_lib/gates, events, engines) | >= 70% | | [ ] |
| Modified files | No regression | | [ ] |
| Overall project | >= 30% | | [ ] |

**Command:** `pytest tests/ --cov=backend --cov-report=term-missing`

---

## Story-Specific Gates

### STORY-117-001: DevelopmentEngine Core Class

- [ ] `backend/engine_lib/engines/development_engine.py` exists and is importable
- [ ] `WORKFLOW_REGISTRY` maps all 5 phases
- [ ] `start_phase()` loads JSON and delegates to WorkflowExecutor
- [ ] `_check_gate()` delegates to injectable gate registry
- [ ] Minimum 12 tests in `tests/test_development_engine.py`
- [ ] Registered in `backend/engine_lib/engines/__init__.py`

### STORY-117-002: Hardened Gate System

- [ ] `backend/engine_lib/gates/__init__.py` exists
- [ ] `backend/engine_lib/gates/exceptions.py` defines SymmetryViolation
- [ ] `backend/engine_lib/gates/sprint_gates.py` implements 4 gate functions + GateRegistry
- [ ] All gates return `tuple[bool, str]`
- [ ] Minimum 10 tests in `tests/test_development_engine_gates.py`
- [ ] Subprocess mocked for git commands

### STORY-117-003: AST-Based Soviet Inspector

- [ ] `backend/engine_lib/gates/test_quality_gate.py` uses `ast.parse()`
- [ ] Detects: `assert True`, `assert count >= 0/1`, `assert 1 == 1`, `assert False`
- [ ] Integrates with GateRegistry as `enforce_quality_gate`
- [ ] Minimum 8 tests in `tests/test_quality_gate_ast.py`
- [ ] Tests cover both weak pattern detection and strong pattern non-detection

### STORY-117-004: Event Spine Wiring

- [ ] `backend/engine_lib/events/__init__.py` exists
- [ ] `backend/engine_lib/events/sprint_events.py` defines SprintEvent + InMemoryEventStore
- [ ] 5 event types: PHASE_START, PHASE_COMPLETE, GATE_PASSED, GATE_FAILED, STORY_DONE
- [ ] `calculate_velocity()` and `calculate_blocker_summary()` implemented
- [ ] Minimum 6 tests in `tests/test_sprint_events.py`

### STORY-117-005: Pipeline Manifest

- [ ] `backend/engine_lib/engines/pipeline_manifest.py` defines PipelinePhase + PipelineManifest
- [ ] `SPRINT_LIFECYCLE` constant with 5 phases in correct order
- [ ] `validate()` checks workflow JSON files exist on disk
- [ ] JSON-serializable
- [ ] Minimum 6 tests in `tests/test_pipeline_manifest.py`

### STORY-117-006: sprint_devops_review Verification

- [x] `.claude/skills/sprint-devops-review/SKILL.md` exists
- [x] `.anomalon/workflows/sprint_devops_review.json` exists
- [x] `.anomalon/prompts/workflows/sprint_devops_review.md` exists
- [x] Family registry membership confirmed
- [x] JSON handoff.to points to sprint_retrospective

---

## Sprint Exit Criteria

| Criterion | Status |
|-----------|--------|
| All 6 stories complete | [ ] |
| All 42+ sprint tests pass | [ ] |
| No coverage regression | [ ] |
| No regressions in existing tests | [ ] |
| Ruff lint: 0 errors | [ ] |
| completion.md written | [ ] |
| retrospective.md written | [ ] |

---

## Test Count Tracking

| Category | Start | End | Delta |
|----------|-------|-----|-------|
| pytest tests (sprint) | 0 | | |
| pytest tests (regression) | 58+ | | |
| Backend coverage % | | | |

---

## Tech Debt Tracking

| Item | Source | Target Sprint |
|------|--------|---------------|
| BLOB end-to-end runtime verification | Sprint 113-0 | Backlog |
| Skill compression execution | Sprint 116 | Backlog |
| CI review parser live validation | Sprint 116 | Backlog |

---

*Quality gates defined. Blackrod will enforce.*
*-- Blackrod*
