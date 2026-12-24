# Sprint 115 Plan: "Layer 1 Complete" -- Agent-Pipeline Integration (Layer 1, Part 2)

## Sprint Goal

> Complete Layer 1 by wiring the remaining 2 pipeline phases (VALIDATE, VERIFY), running the first E2E pipeline test, and implementing resume/recovery. This completes agent-pipeline integration and unblocks Layer 2 (Quality Gates).

## Context

- Sprint 114 delivers L1-001 through L1-004 (Pipeline Agent Invoker + OUTLINE/EXPAND/COMPRESS)
- Sprint 115 completes Layer 1 with L1-005 through L1-008 (14 pts)
- After Sprint 115, all 5 pipeline phases have real agent invocations
- Unblocks Layer 2 (Content Quality Gates -- Sprints 116+)

## Stories (4 stories, 14 points)

### L1-005: VALIDATE Phase (Pedagogy) -- 3 pts, P0

Wire `pedagogy` agent to VALIDATE phase. Input: compressed draft from Jester. Output: 5-dimension rubric validation with pass/fail gate.

- **Agent profile**: `.anomalon/agents/pedagogy.md` (311 lines)
  - Has 5-dimension rubric (Clarity 30%, Accuracy 25%, Prerequisites 20%, Engagement 15%, Atomicity 10%)
  - Has scoring rules (Pass >= 3.0 AND no dim < 2.0, Excellence >= 4.0)
  - Has BLOB2 outcome structure with dimension scores
  - **Prerequisite**: Added pipeline JSON output section to `pedagogy.md` (done during implementation)
- **New files**: `backend/education/phases/validate.py`, `tests/test_phase_validate.py`
- **Input**: `03_compressed.json`
- **Output**: `04_validated.json` with dimension scores, issues, pass/fail

### L1-006: VERIFY Phase (Cartographer) -- 5 pts, P0

Wire `cartographer` agent to VERIFY phase. Input: validated draft + claims list. Output: congruence report with claim verification.

- **Agent profile**: `.anomalon/agents/cartographer.md` (108 lines)
  - Has full JSON output schema (lines 37-69): congruence_score, verdict, claims_verified, semiotic_drift, topological_anomalies, gate_result
  - Has congruence formula: `1 - (|LogClaims - PhysicalEvidence| / max(LogClaims, 1))`
  - Pass threshold: congruence >= 0.8
  - No profile update needed -- already has pipeline schema
- **Reference code**: `scripts/cartographer_validate.py` (387 lines) for L1/L2/L3 validation pattern
- **New files**: `backend/education/phases/verify.py`, `tests/test_phase_verify.py`
- **Input**: `04_validated.json`
- **Output**: `05_verified.json`

### L1-007: Pipeline E2E Test -- 3 pts, P1

Full 5-phase pipeline test with mocked agent invocations. Validates phase chaining, output file generation, and Event Spine emissions.

- **Reference**: `tests/test_news_pipeline_integration.py` (551 lines) for E2E test patterns
- **Approach**: Mock `PipelineAgentInvoker` to return valid phase-specific JSON. Run `EducationPipelineExecutor.run_pipeline()`. Verify all 5 output files created, all phases completed, progress summary accurate.
- **New files**: `tests/test_pipeline_e2e.py`
- **Dependencies**: Requires all 5 phase modules from Sprints 114 + 115

### L1-008: Pipeline Resume & Recovery -- 3 pts, P1

Test and fix resume capability. `resume_pipeline()` already exists (pipeline.py:243-274) with state persistence.

- **Existing code**: `resume_pipeline()` loads state, restores state machine position, continues from last good phase
- **State persistence**: `PhaseExecutor.save_state()` / `load_state()` via JSON serialization
- **Approach**: Simulate failure at each phase, verify resume picks up correctly. Test state roundtrip.
- **New files**: `tests/test_pipeline_resume.py`

## Execution Order

```
SEQUENTIAL:
  L1-005 (VALIDATE/Pedagogy) -- new phase module
  L1-006 (VERIFY/Cartographer) -- new phase module
  L1-007 (E2E Test) -- requires all 5 phases wired
  L1-008 (Resume & Recovery) -- requires working E2E pipeline
```

## New Files (6)

| File | Story | Purpose |
|------|-------|---------|
| `backend/education/phases/__init__.py` | L1-005/006 | Package init |
| `backend/education/phases/validate.py` | L1-005 | VALIDATE phase input/output |
| `backend/education/phases/verify.py` | L1-006 | VERIFY phase input/output |
| `tests/test_phase_validate.py` | L1-005 | VALIDATE phase tests |
| `tests/test_phase_verify.py` | L1-006 | VERIFY phase tests |
| `tests/test_pipeline_e2e.py` | L1-007 | E2E pipeline test |
| `tests/test_pipeline_resume.py` | L1-008 | Resume/recovery tests |

## Modified Files (3)

| File | Story | Change |
|------|-------|--------|
| `.anomalon/agents/pedagogy.md` | L1-005 | Added pipeline JSON output section for `04_validated.json` |
| `backend/sdlc/shared/state_machine.py` | Bug fix | Renamed `event=event` to `trigger=event` in log call (structlog keyword collision) |
| `backend/sdlc/shared/phase_executor.py` | L1-008 | Added `json.JSONDecodeError` handling in `load_state()` for corrupted state files |

## Test Summary (52 total)

- L1-005: 14 tests (input prep, weighted scoring, pass/fail threshold, dimension floor, missing dimensions, output parsing, output write)
- L1-006: 16 tests (input prep, congruence formula, claims verification, pass/fail threshold, semiotic drift detection, missing claims, gate result recomputation, output write)
- L1-007: 12 tests (full pipeline happy path, output file chaining, callbacks/event spine, failure halts, progress accuracy, simulated output structure)
- L1-008: 10 tests (resume from each of 5 phases, state roundtrip, no-state fresh start, corrupted JSON handling, invalid phase handling, phase results retained)

## Verification

| Check | Command | Expected |
|-------|---------|----------|
| Ruff lint | `ruff check backend/education/phases/ tests/test_phase_validate.py tests/test_phase_verify.py tests/test_pipeline_e2e.py tests/test_pipeline_resume.py` | 0 errors |
| Sprint tests | `pytest tests/test_phase_validate.py tests/test_phase_verify.py tests/test_pipeline_e2e.py tests/test_pipeline_resume.py` | 52/52 passed |
| No regressions | `pytest tests/test_education_parser.py tests/test_education_importer.py` | 95/95 pass |
| No new migrations | -- | No DB changes |

## Risks

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Pedagogy profile needs pipeline JSON schema | RESOLVED | Added schema as L1-005 prerequisite during implementation |
| structlog `event` keyword collision | RESOLVED | Renamed kwarg to `trigger` in state_machine.py |
| Corrupted state file crash | RESOLVED | Added try/except in load_state() |
| Resume test may reveal state persistence bugs | LOW | Used tmp_path fixtures for isolation |
