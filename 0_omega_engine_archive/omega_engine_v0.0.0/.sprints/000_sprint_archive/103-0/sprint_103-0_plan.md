# Sprint 103-0 Plan: Architecture Cleanup & BLOB Migration

**Goal**: Complete cleanup from Sprint 103 with full test coverage and BLOB migration.  
**Status**: PLANNING  
**Points**: 15  
**Source**: Sprint 103 Retrospective

---

## Stories

### [STORY-103-0-001] Engine Method Unit Tests (5 pts)

**Description**: Add unit tests for new Engine methods from Sprint 103.

**Tasks**:

- [ ] Create `tests/test_engine_base.py` if not exists
- [ ] Test `Engine.run_once` (stub returns False)
- [ ] Test `Engine.run_forever` (starts and stops)
- [ ] Test `Engine.stop` (sets _running to False)
- [ ] Test `Engine.sign_result` (returns signature tuple)
- [ ] Verify ≥80% coverage on new code

**Acceptance Criteria**:

- 8+ tests for Engine methods
- All tests pass
- Coverage ≥80% on lines 275-310 of `backend/engines/base.py`

---

### [STORY-103-0-002] Orchestration Model Tests (3 pts)

**Description**: Add unit tests for orchestration models.

**Tasks**:

- [ ] Create `tests/test_orchestration_models.py`
- [ ] Test Mission creation and status transitions
- [ ] Test AgentReport with signature fields
- [ ] Test SentinelAudit with Brier score fields
- [ ] Test model relationships

**Acceptance Criteria**:

- 7+ tests for orchestration models
- All tests pass
- Models can be imported without error

---

### [STORY-103-0-003] BLOB System Migration (4 pts)

**Description**: Complete BLOB migration from database to filesystem.

**Tasks**:

- [ ] Verify templates in `.anomalon/blobs/templates/`
- [ ] Verify handler at `handlers/evaluation_handlers_fs.py`
- [ ] Add prediction_source field to BLOB schema
- [ ] Update MCP server to use file-based handler (with feature flag)
- [ ] Test end-to-end: BLOB1 → BLOB2 → Brier score

**Acceptance Criteria**:

- Templates exist and are valid JSON
- Handler writes to filesystem
- MCP can switch between DB and FS mode

---

### [STORY-103-0-004] Deterministic Prediction Generation (2 pts)

**Description**: Mitigate LLM prediction gaming by using Python-based predictions.

**Tasks**:

- [ ] Add `prediction_source` field to BLOB schema (values: "llm", "python", "template")
- [ ] Create prediction generator that uses historical data
- [ ] Document when to use LLM vs Python predictions

**Acceptance Criteria**:

- All BLOBs have prediction_source field
- Python predictions available for known task types

---

### [STORY-103-0-005] Execution Logging Enforcement (1 pt)

**Description**: Ensure all sprint work is logged to execution log.

**Tasks**:

- [ ] Verify execution log at `anomalon/1_execution_logs/`
- [ ] Add logging helper function
- [ ] Document logging protocol

**Acceptance Criteria**:

- All Sprint 103-0 work appears in execution log
- Log format consistent

---

## Dependencies

- **Prerequisite**: Sprint 103 (COMPLETE)
- **Blocks**: Sprints 067, 070, 075, 077, etc.

---

## Velocity & Capacity

| Metric | Value |
| :--- | :--- |
| **Total Points** | 15 |
| **Stories** | 5 |
| **Estimated Duration** | 2-3 hours |

---
> *"Cleanup before new features. Tests before code. Always."*
