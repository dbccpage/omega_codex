# Sprint 117 Plan

**Sprint:** 117
**Title:** Sprint Lifecycle Pipeline -- DevelopmentEngine & Hardened Gates
**Type:** Architecture / Engine Infrastructure
**Capacity:** 25 points (6 stories)
**Branch:** sprint-113 (shared branch)

## Sprint Goal

Migrate sprint workflow control from Tier 3 (prompt-based/probabilistic) to Tier 2 (engine-based/deterministic). Create a DevelopmentEngine class that executes JSON workflow definitions, replace prompt-based "hard blocks" with Python code enforcement, operationalize Soviet Inspector via AST, and wire Event Spine for retrospectives.

## Backlog Source

`.anomalon/sprints/117/ooutwire_backlog.md`

## Architecture Decision Records

**ADR-117-001: DevelopmentEngine composes WorkflowExecutor, does NOT extend Engine (base)**

The existing `Engine` base class (`backend/engine_lib/base/engine.py`) is a poll-based job-queue processor with `acquire_query()` / `process_job()` / `mark_success()` abstract methods and `FOR UPDATE SKIP LOCKED` semantics. This is designed for row-level job processing and is fundamentally mismatched for workflow orchestration.

DevelopmentEngine instead composes with `WorkflowExecutor` (`backend/orchestration/workflow_executor.py`) which already: loads JSON workflow definitions, executes steps sequentially/parallel, manages BLOB1/BLOB2 lifecycle, tracks step status (PENDING, RUNNING, COMPLETE, FAILED, SKIPPED).

**ADR-117-002: New sub-packages for gates and events**

Two new packages under `backend/engine_lib/`:
- `backend/engine_lib/gates/` -- Reusable gate checks (file existence, AST quality, branch validation)
- `backend/engine_lib/events/` -- Sprint event emission and query (Event Spine)

## Sprint Backlog

### STORY-117-001: DevelopmentEngine Core Class (8 pts, P0)

**As a** system architect
**I want** a DevelopmentEngine class that orchestrates sprint workflows via JSON definitions
**So that** sprint lifecycle control moves from prompt-based (Tier 3) to engine-based (Tier 2)

**New files:**
- `backend/engine_lib/engines/development_engine.py` -- Core engine class

**Modified files:**
- `backend/engine_lib/engines/__init__.py` -- Add DevelopmentEngine export

**Acceptance Criteria:**
- [ ] `WORKFLOW_REGISTRY` maps all 5 phases to JSON workflow files
- [ ] `start_phase(sprint_id, phase) -> WorkflowResult` loads JSON, runs pre-condition gates, delegates to WorkflowExecutor
- [ ] `_execute_step()` follows JSON step definitions deterministically (iterative with step lookup)
- [ ] `_check_gate()` delegates to injectable gate registry
- [ ] `_execute_parallel()` handles parallel_agents blocks from JSON
- [ ] Context dict carries sprint_id, sprint_dir Path, phase, accumulated outputs
- [ ] Event callback support (wired in STORY-117-004)
- [ ] Registered in `__init__.py` exports

**Test Requirements:**
- [ ] Test file: `tests/test_development_engine.py`
- [ ] Minimum 12 tests
- [ ] Assertion quality: exact phase counts, specific error messages, no `>= 1`

**Key reference files:**
- `backend/orchestration/workflow_executor.py` -- compose with
- `backend/sdlc/construction.py` -- state management patterns
- `backend/education/agent_invoker.py` -- agent invocation pattern

---

### STORY-117-002: Hardened Gate System (5 pts, P0)

**As a** system architect
**I want** Python-enforced pre-condition gates replacing prompt-based "hard blocks"
**So that** sprint workflow transitions are physically impossible without correct preconditions

**New files:**
- `backend/engine_lib/gates/__init__.py` -- Package init
- `backend/engine_lib/gates/exceptions.py` -- SymmetryViolation exception
- `backend/engine_lib/gates/sprint_gates.py` -- Gate functions + GateRegistry

**Acceptance Criteria:**
- [ ] Gate: `sprint_planning_review_approved` -- checks 4 planning docs exist + review.md contains APPROVED
- [ ] Gate: `execution_complete` -- checks completion.md exists
- [ ] Gate: `environment_clean` -- checks `git status --porcelain` returns empty
- [ ] Gate: `branch_match` -- checks branch matches `sprint-{N}`
- [ ] `SymmetryViolation` exception with gate_name and reason attributes
- [ ] All gates return `tuple[bool, str]` (passed, reason)
- [ ] `GateRegistry` class maps gate names to callable checks, injectable into DevelopmentEngine

**Test Requirements:**
- [ ] Test file: `tests/test_development_engine_gates.py`
- [ ] Minimum 10 tests
- [ ] Mock subprocess for git commands

---

### STORY-117-003: AST-Based Soviet Inspector (5 pts, P1)

**As a** quality enforcer
**I want** AST-based test quality analysis integrated into the engine gate system
**So that** weak assertions are detected deterministically and block story completion

**New files:**
- `backend/engine_lib/gates/test_quality_gate.py` -- AST-based inspector

**Acceptance Criteria:**
- [ ] Uses `ast.parse()` to detect: `assert True`, `assert count >= 0/1`, `assert 1 == 1`, `assert False`
- [ ] Uses `pytest --collect-only -q` to verify test existence and count
- [ ] `TestQualityGate.check_story_tests(test_paths) -> tuple[bool, list[str]]`
- [ ] Integrates with GateRegistry as `enforce_quality_gate`
- [ ] Returns structured violations list

**Test Requirements:**
- [ ] Test file: `tests/test_quality_gate_ast.py`
- [ ] Minimum 8 tests
- [ ] Test both detection (weak patterns) and non-detection (strong patterns)

---

### STORY-117-004: Event Spine Wiring for Retrospectives (3 pts, P1)

**As a** scrum master
**I want** automatic event emission from the DevelopmentEngine
**So that** retrospective metrics are generated from code, not agent self-reporting

**New files:**
- `backend/engine_lib/events/__init__.py` -- Package init
- `backend/engine_lib/events/sprint_events.py` -- SprintEvent, EventStore, emit/query

**Acceptance Criteria:**
- [ ] `SprintEvent` dataclass: event_type, sprint_id, phase, step_name, timestamp, metadata
- [ ] Event types: PHASE_START, PHASE_COMPLETE, GATE_PASSED, GATE_FAILED, STORY_DONE
- [ ] `InMemoryEventStore` with append/query interface (Protocol-based for future DB swap)
- [ ] `calculate_velocity(sprint_id) -> dict` from STORY_DONE events
- [ ] `calculate_blocker_summary(sprint_id) -> dict` from GATE_FAILED events
- [ ] DevelopmentEngine emits events at phase start/complete, gate pass/fail

**Test Requirements:**
- [ ] Test file: `tests/test_sprint_events.py`
- [ ] Minimum 6 tests

---

### STORY-117-005: Sprint Lifecycle Pipeline Registration (3 pts, P2)

**As a** system architect
**I want** the sprint lifecycle pipeline formally registered as a manifest
**So that** the system knows the canonical 5-phase sprint structure

**New files:**
- `backend/engine_lib/engines/pipeline_manifest.py` -- PipelineManifest + SPRINT_LIFECYCLE

**Acceptance Criteria:**
- [ ] `PipelinePhase` dataclass: phase_name, workflow_file, order, description, predecessors
- [ ] `PipelineManifest` class: name, phases, get_phase(), get_execution_order(), validate()
- [ ] `SPRINT_LIFECYCLE` constant: 5 phases (planning -> review -> execution -> devops_review -> retrospective)
- [ ] `validate()` checks all workflow JSON files exist on disk
- [ ] JSON-serializable for future DB registration

**Test Requirements:**
- [ ] Test file: `tests/test_pipeline_manifest.py`
- [ ] Minimum 6 tests

---

### STORY-117-006: sprint_devops_review Verification (1 pt, P2)

**Status:** PRE-COMPLETE (pre-existing implementation verified during planning)

**Verification:**
- [x] `.claude/skills/sprint-devops-review/SKILL.md` exists (447 lines, 6-phase workflow)
- [x] `.anomalon/workflows/sprint_devops_review.json` exists (valid JSON, 6 steps)
- [x] `.anomalon/prompts/workflows/sprint_devops_review.md` exists (280 lines)
- [x] Family registry membership confirmed (sprint-workflow family)
- [x] JSON handoff.to points to sprint_retrospective

No new code required.

---

## Execution Strategy

| Batch | Stories | Pattern | Dependencies |
|-------|---------|---------|--------------|
| Batch 0 | 006 | Verification (PRE-COMPLETE) | None |
| Batch 1 | 001, 004, 005 | 3 parallel subagents | None |
| Batch 2 | 002 | Sequential | Story 001 complete |
| Batch 3 | 003 | Sequential | Story 002 complete |

## New File Inventory (13 files)

| File | Story | Purpose |
|------|-------|---------|
| `backend/engine_lib/engines/development_engine.py` | 001 | Core DevelopmentEngine |
| `backend/engine_lib/gates/__init__.py` | 002 | Gates package |
| `backend/engine_lib/gates/exceptions.py` | 002 | SymmetryViolation |
| `backend/engine_lib/gates/sprint_gates.py` | 002 | Gate functions + registry |
| `backend/engine_lib/gates/test_quality_gate.py` | 003 | AST-based inspector |
| `backend/engine_lib/events/__init__.py` | 004 | Events package |
| `backend/engine_lib/events/sprint_events.py` | 004 | SprintEvent + EventStore |
| `backend/engine_lib/engines/pipeline_manifest.py` | 005 | Manifest + SPRINT_LIFECYCLE |
| `tests/test_development_engine.py` | 001 | 12+ tests |
| `tests/test_development_engine_gates.py` | 002 | 10+ tests |
| `tests/test_quality_gate_ast.py` | 003 | 8+ tests |
| `tests/test_sprint_events.py` | 004 | 6+ tests |
| `tests/test_pipeline_manifest.py` | 005 | 6+ tests |

**Total minimum tests:** 42+

## Quality Gates

See `quality_gates.md` for full gate definitions.

## Tech Debt from Prior Sprints

| Item | Source | Status |
|------|--------|--------|
| Run skill_compression_analysis.py on real skills | Sprint 116 AI-001 | Deferred to backlog |
| Execute first compression batch | Sprint 116 AI-002 | Deferred to backlog |
| Validate ci_review_parser.py on PR #122 | Sprint 116 AI-003 | Deferred to backlog |
| Skill naming convention enforcement | Sprint 116 AI-005 | Deferred to backlog |
| BLOB end-to-end runtime verification | Sprint 113-0 AI-001 | Deferred to backlog |
