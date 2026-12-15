# Sprint 103 Plan: Orchestration & Engine Unification

**Goal**: Unify the fragmented engine architecture and implement foundational risk mitigations.  
**Status**: PLANNING  
**Points**: 21

---

## Stories

### [STORY-103-001] Engine Base Unification (8 pts)

**Description**: Merge the two engine base classes into a single, unified standard.

**Tasks**:

- [x] Add `worker_id`, `poll_interval`, `_running` to `backend/engines/base.py` constructor.
- [x] Add `_jobs_processed`, `_jobs_succeeded`, `_jobs_failed` metrics.
- [x] Implement `run_once()` stub (returns False by default, override in subclasses).
- [x] Implement `run_forever()` background loop with asyncio.
- [x] Implement `stop()` method.
- [ ] Create `ENGINE_MIGRATION_GUIDE.md` documenting how to migrate `engine_lib` engines.

**Acceptance**:

- Single `BaseEngine` class supports both synchronous `process()` and background `run_forever()`.
- Existing engines in `backend/engines/` continue to work.

**Status**: IN PROGRESS (Code complete, docs pending)

---

### [STORY-103-002] Cryptographic Provenance (3 pts)

**Description**: Add cryptographic signature fields to `EngineOutput` for chain-of-custody.

**Tasks**:

- [x] Add `signature: str | None` field to `EngineOutput`.
- [x] Add `public_key: str | None` field to `EngineOutput`.
- [x] Implement `Engine.sign_result(result)` method.
- [x] Add docstring noting HSM requirement for production.

**Acceptance**:

- All `EngineOutput` instances can carry signature metadata.
- Mock signature uses SHA-256 hash of `{engine_name}:{result}`.

**Status**: COMPLETE

---

### [STORY-103-003] Brier Score Calibration Logging (2 pts)

**Description**: Enforce calibration tracking by logging Brier scores on BLOB-2 completion.

**Tasks**:

- [x] Update `submit_blob2` to log at INFO level.
- [x] Log format: `Calibration Check: Engine={name} Task={code} BrierScore={score} (P={p}, A={actual})`.

**Acceptance**:

- Every `submit_blob2` call produces a calibration log entry.

**Status**: COMPLETE

---

### [STORY-103-004] Orchestration Models (3 pts)

**Description**: Create SQLAlchemy models for swarm orchestration.

**Tasks**:

- [x] Create `backend/models/orchestration.py`.
- [x] Define `Mission` with `MissionStatus` enum (PENDING, QUARANTINE, ACTIVE, COMPLETE, FAILED, BLOCKED).
- [x] Define `AgentReport` with `ReportType` enum and signature fields.
- [x] Define `SentinelAudit` with Brier score and calibration fields.
- [x] Export from `backend/models/__init__.py`.

**Acceptance**:

- `from backend.models import Mission, AgentReport, SentinelAudit` works.

**Status**: COMPLETE

---

### [STORY-103-005] Agent Directive Updates (3 pts)

**Description**: Update Sentinel and Orchestrator agents with risk mitigation directives.

**Tasks**:

- [x] Add Directive 7 (INDEPENDENT DOMAIN) to `sentinel.md`.
- [x] Add Directive 8 (ROTATION POLICY) to `sentinel.md`.
- [x] Add Directive 7 (ASYNC GATING) to `orchestrator.md`.
- [x] Add Directive 8 (HARD CONTRACTS) to `orchestrator.md`.

**Acceptance**:

- Agent files include new directives.
- Synced to `.anomalon/agents/`.

**Status**: COMPLETE

---

### [STORY-103-006] Documentation & Audit Resolution (2 pts)

**Description**: Update architecture documents and create migration guide.

**Tasks**:

- [x] Update `COUNCIL_ORCHESTRATION_SYSTEM.md` with Risk & Mitigation link.
- [x] Create `COUNCIL_RISK_AND_MITIGATION.md`.
- [ ] Create `ENGINE_MIGRATION_GUIDE.md` for `engine_lib` migration path.
- [ ] Update roadmap document with Sprint 103 status.

**Acceptance**:

- All architecture documents reference each other.
- Migration path is documented.

**Status**: IN PROGRESS

---

## Velocity & Capacity

| Metric | Value |
| :--- | :--- |
| **Total Points** | 21 |
| **Completed** | 19 (90%) |
| **Remaining** | 2 (Docs) |

---

## Dependencies

- None (This sprint is a prerequisite for all feature sprints).

---

## Risk Notes

- **Time Pressure**: Feb 8 deadline for feature MVPs. This sprint is prioritized to prevent "building on shit."
- **Scope Discipline**: No feature work allowed in this sprint.

---
> *"First, tighten the screws. Then, build the rocket."*
