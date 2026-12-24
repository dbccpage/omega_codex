# Sprint 103 Quality Gates

**Sprint**: 103 - Orchestration & Engine Unification  
**Date**: 2026-02-04

---

## Quality Gate Matrix

| Gate | Criteria | Verification Method | Required |
| :--- | :--- | :--- | :--- |
| QG-1: Engine Unification | Single `BaseEngine` class in `backend/engines/base.py` | Code review | ✅ |
| QG-2: Signature Fields | `EngineOutput` includes `signature` and `public_key` | Unit test | ✅ |
| QG-3: Brier Logging | `submit_blob2` logs calibration metrics | Log inspection | ✅ |
| QG-4: Orchestration Models | Mission, AgentReport, SentinelAudit in model registry | Import test | ✅ |
| QG-5: STPM Deprecation | STPM models marked deprecated in `__init__.py` docstring | Code review | ✅ |
| QG-6: Sentinel Directives | Rotation and Independent Domain in `sentinel.md` | File review | ✅ |
| QG-7: Orchestrator Directives | Async Gating and Hard Contracts in `orchestrator.md` | File review | ✅ |
| QG-8: Migration Docs | `ENGINE_MIGRATION_GUIDE.md` created | File exists | ✅ |

---

## Acceptance Criteria

### STORY-103-001: Engine Base Unification

- [ ] `backend/engines/base.py` includes background worker pattern (`run_once`, `run_forever`, `stop`)
- [ ] Constructor accepts `worker_id` and `poll_interval`
- [ ] Metrics tracking (`_jobs_processed`, `_jobs_succeeded`, `_jobs_failed`)

### STORY-103-002: Cryptographic Provenance

- [ ] `EngineOutput` dataclass has `signature: str | None` and `public_key: str | None`
- [ ] `Engine.sign_result()` method implemented
- [ ] Docstring references US Regulatory/HSM for production

### STORY-103-003: Calibration Enforcement

- [ ] `submit_blob2` logs Engine name, Task code, Brier score, P, and Actual
- [ ] Log level is INFO

### STORY-103-004: Orchestration Models

- [ ] `backend/models/orchestration.py` created
- [ ] `Mission`, `MissionStatus`, `AgentReport`, `ReportType`, `SentinelAudit` defined
- [ ] All models use consolidated `Base` from `backend/models/base.py`
- [ ] Models exported from `backend/models/__init__.py`

### STORY-103-005: Agent Directive Updates

- [ ] `sentinel.md` has directives 7 (INDEPENDENT DOMAIN) and 8 (ROTATION POLICY)
- [ ] `orchestrator.md` has directives 7 (ASYNC GATING) and 8 (HARD CONTRACTS)

### STORY-103-006: Documentation

- [ ] `ENGINE_MIGRATION_GUIDE.md` explains how to migrate `engine_lib` engines to unified base
- [ ] Architecture audits updated with resolution status

---

## Definition of Done

- All quality gates pass.
- All stories have acceptance criteria met.
- No new feature code added.
- All changes synced to SDLC database via `sync_to_db.py`.

---
> *"Quality is not an act, it is a habit."* — Aristotle
