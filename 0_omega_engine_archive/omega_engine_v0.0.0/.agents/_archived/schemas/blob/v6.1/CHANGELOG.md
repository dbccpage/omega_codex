# BLOB Schema v6.1 Changelog

**Version:** 6.1
**Released:** Sprint 015
**Migration:** `038_schema_v61_evaluation_columns.py`
**Status:** CURRENT PRODUCTION

---

## Summary

v6.1 introduces the **Two-Row Invariant** and restores predictions with Brier scoring, balancing the observable-only philosophy of v5.1 with practical calibration needs.

---

## New Features

### Two-Row Invariant

Every agent run writes exactly 2 rows:
1. **BLOB1 (spawn)** - `phase: "start"` - predictions before work begins
2. **BLOB2 (despawn)** - `phase: "end"` - actuals after work completes

Linked by `start_client_request_id` UUID for idempotency and correlation.

### Mandatory Predictions

BLOB1 now requires:
- `predictions.p_success` - probability of success [0,1]
- `predictions.estimated_duration_minutes` - expected duration

These enable Brier score computation: `(p_success - actual)^2`

### Hilbert Basis

Epistemic states modeled with 4-dimensional basis:
```json
["success", "partial", "blocked", "failure"]
```

Complex amplitudes track uncertainty evolution. `collapsed_to` records final measured state.

### Lifetime Events

`lifetime_events` JSONB array captures real-time execution events:

| Event Type | Description |
|------------|-------------|
| `tool_call` | Tool invocation with name and params |
| `tool_error` | Failed tool call |
| `state_change` | Belief or status change |
| `belief_update` | Epistemic state update |
| `escalation` | Escalation to another agent |
| `delegation` | Work delegated to subagent |

### Telemetry

New `telemetry` section for MCP/API metrics:
- `mcp_calls` / `mcp_errors`
- `api_latency_ms_p50` / `api_latency_ms_p99`
- `cache_hits` / `cache_misses`

### Brier Score

Computed at BLOB2 submission and stored in database:
- Formula: `(p_success - actual)^2`
- Range: 0 (perfect) to 1 (worst)
- Used for agent calibration tracking

---

## Database Columns Added (Migration 038)

| Column | Type | Purpose |
|--------|------|---------|
| `phase` | VARCHAR | 'start' or 'end' |
| `agent_code` | VARCHAR | Agent identifier |
| `task_code` | VARCHAR | Task identifier |
| `sprint_id_int` | INTEGER | Sprint number for fast queries |
| `start_client_request_id` | UUID | BLOB1 idempotency (UNIQUE) |
| `end_client_request_id` | UUID | BLOB2 idempotency (UNIQUE) |
| `start_evaluation_id` | UUID | FK to START row |
| `start_hash` | VARCHAR | Tamper-evident hash |
| `brier_score` | NUMERIC | Computed score |
| `lifetime_events` | JSONB | Event array (GIN indexed) |
| `telemetry` | JSONB | MCP metrics |
| `schema_version` | VARCHAR | '6.1' default |

---

## Breaking Changes from v5.1

1. **Predictions restored** - `p_success` is now mandatory (was removed in v5.1)
2. **Duration required** - `estimated_duration_minutes` mandatory
3. **Two-row model** - Single-row submissions no longer valid
4. **UUID linking** - Must use `start_client_request_id` to link BLOB1/BLOB2

---

## Migration Path from v5.1

Existing v5.1 records remain valid but cannot be extended. New submissions must use v6.1 format:

```python
# Old v5.1 (single row, no predictions)
{"record_type": "RUN_END", "run_id": "run_abc123", ...}

# New v6.1 (two rows, with predictions)
# Row 1:
{"phase": "start", "start_client_request_id": "uuid1", "predictions": {...}}
# Row 2:
{"phase": "end", "end_client_request_id": "uuid2", "start_client_request_id": "uuid1", ...}
```

---

## Files

- `blob1_start.schema.json` - BLOB1 (spawn) JSON Schema
- `blob2_end.schema.json` - BLOB2 (despawn) JSON Schema
