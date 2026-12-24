# Sprint 103: Orchestration Infrastructure

## Priority Matrix

| Priority | Item | Status |
|----------|------|--------|
| **P0** | Orchestrator service + execution state | Sprint 103 |
| **P0** | Pipelines table + pipeline_phases | Sprint 103 |
| **P1** | Engine registry + sub_engines | Sprint 104 |
| **P1** | Skill manifests + binding | Sprint 104 |
| **P1** | Agent council assignment | Sprint 104 |
| **P2** | Calibration schema | Sprint 105 |
| **P2** | Observability + SLOs | Sprint 105 |

---

## Sprint 103 Scope (P0 Only)

### 1. Create `orchestration` Database

```sql
CREATE DATABASE orchestration;
```

### 2. Schemas to Create

```
orchestration
├── orch (migrate from sdlc.orch)
│   ├── executions
│   ├── execution_steps
│   ├── execution_events
│   └── execution_state
├── engines (migrate from pipelines.engines)
│   └── engines
├── pipelines (NEW)
│   ├── pipelines
│   └── pipeline_phases
└── workflows (NEW)
    └── workflows
```

### 3. Execution Contract (Minimal)

```python
@dataclass
class ExecutionContract:
    execution_id: UUID        # Idempotency key
    pipeline_id: str          # Which pipeline
    phase: str                # Current phase
    input_schema: dict        # JSON schema
    output_schema: dict       # JSON schema
    error_codes: list[str]    # Known errors
    retry_policy: dict        # Backoff config
```

### 4. Tasks

- [ ] Create `orchestration` database
- [ ] Migrate `sdlc.orch.*` → `orchestration.orch.*`
- [ ] Migrate `pipelines.engines.*` → `orchestration.engines.*`
- [ ] Create `orchestration.pipelines` schema + tables
- [ ] Create `orchestration.workflows` schema
- [ ] Create `Orchestrator` service MVP (route, persist, retry)
- [ ] Drop `logos` database
- [ ] Drop `pipelines` database
- [ ] Update `backend/settings.py`

---

## Cleanup

| Database | Action |
|----------|--------|
| `logos` | DROP |
| `pipelines` | DROP (after migration) |
| `sdlc.orch` | MIGRATE → `orchestration.orch` |
