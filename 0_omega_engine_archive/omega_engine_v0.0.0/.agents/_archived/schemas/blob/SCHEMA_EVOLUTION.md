# BLOB Schema Evolution

This document tracks the evolution of the BLOB (Binary Large OBject) evaluation schema used for agent calibration and epistemic tracking.

## Overview

BLOBs are the two-row evaluation records that capture agent predictions (BLOB1/spawn) and outcomes (BLOB2/despawn). They enable Brier score calibration and honest uncertainty tracking.

```
Two-Row Invariant:
  BLOB1 (spawn)  → predictions, HFD state, configuration
  BLOB2 (despawn) → actuals, observables, calibration metrics
```

---

## Version History

| Version | Date | Status | Key Changes |
|---------|------|--------|-------------|
| v6.2 | Sprint 021 | **CURRENT** | Explicit targets with settlement rules, keyed predictions, per-target Brier scores |
| v6.1 | Sprint 015 | Superseded | Two-Row Invariant, lifetime_events, telemetry, Hilbert basis |
| v5.1 | Sprint 011-B | Archived | Observable-only (removed self-reports as "bullshit") |
| v4.2 | Sprint 009 | Archived | Honest Uncertainty Protocol, skills tracking |

---

## v6.2 (Current Production)

**Migration:** `alembic_sdlc/versions/042_v62_blob_schema.py`

### Key Features

1. **Explicit Targets with Settlement Rules**
   - `targets` field defines what is being predicted
   - Each target has `type`, `statement`, and `settlement_rule`
   - Source of truth documented for each target

2. **Keyed Predictions**
   - `predictions` field keyed by target name
   - Each prediction has `p` probability [0,1]
   - Optional `confidence` per prediction

3. **Quantile Duration Estimates**
   - `duration_minutes: {p50, p90}` replaces single integer
   - Captures both expected and worst-case duration

4. **Explicit Outcomes**
   - `outcomes` field keyed by target name
   - Each outcome has `value`, `settled_by`, optional `evidence`
   - Links to BLOB1 targets for unambiguous Brier scoring

5. **Per-Target Brier Scores**
   - `brier_scores_json` JSONB column stores per-target scores
   - `brier_score` column stores aggregate (mean)
   - Enables fine-grained calibration analysis

### New Database Columns

| Column | Type | Purpose |
|--------|------|---------|
| `targets_json` | JSONB | Target definitions (BLOB1) |
| `outcomes_json` | JSONB | Actual outcomes (BLOB2) |
| `brier_scores_json` | JSONB | Per-target Brier scores |
| `duration_estimate_json` | JSONB | Structured {p50, p90} |
| `actual_duration_minutes` | INTEGER | Actual duration |

### Schema Files

- `v6.2/blob1_start.schema.json` - BLOB1 (spawn) schema
- `v6.2/blob2_end.schema.json` - BLOB2 (despawn) schema
- `v6.2/CHANGELOG.md` - Detailed version changelog

---

## v6.1 (Superseded)

**Migration:** `alembic_sdlc/versions/038_schema_v61_evaluation_columns.py`

### Key Features

1. **Two-Row Invariant**
   - Separate rows for START (phase='start') and END (phase='end')
   - `start_client_request_id` links BLOB1 to BLOB2
   - Idempotency via unique UUID keys

2. **Mandatory Predictions**
   - `p_success` [0,1] required at spawn
   - `estimated_duration_minutes` required at spawn

3. **Hilbert Basis**
   - Outcome states: `["success", "partial", "blocked", "failure"]`
   - Complex amplitudes for quantum-inspired epistemic modeling

4. **Lifetime Events**
   - `lifetime_events` JSONB array captures real-time events
   - Event types: tool_call, tool_error, state_change, belief_update, escalation, delegation

5. **Telemetry**
   - MCP call counts and errors
   - API latency percentiles (p50, p99)
   - Cache hit/miss tracking

6. **Brier Score**
   - Computed at BLOB2 submission: `(p_success - actual)^2`
   - Stored in database for calibration tracking

### Schema Files

- `v6.1/blob1_start.schema.json` - BLOB1 (spawn) schema
- `v6.1/blob2_end.schema.json` - BLOB2 (despawn) schema

---

## v5.1 (Archived)

**Philosophy:** "Treat LLMs as untrusted black boxes"

### Key Features

1. **Observable-Only**
   - Removed all self-reported metrics
   - Only configuration inputs and observable outputs

2. **Record Type Discriminator**
   - `record_type: "RUN_START" | "RUN_END"`
   - `run_id` pattern: `run_[a-f0-9]{8}`

3. **Removed Self-Reports**
   - No `p_success` (deemed "bullshit" - agents can't predict themselves)
   - No confidence scores
   - No cognitive state self-assessment

### Why Deprecated

The observable-only approach proved too restrictive. While self-reports are noisy, they provide valuable calibration signals when tracked over time. v6.1 restored predictions with Brier scoring to measure actual calibration.

---

## v4.2 (Archived)

**Philosophy:** "Honest Uncertainty Protocol"

### Key Features

1. **Envelope Metadata**
   - `trace_id`, `agent_code`, `sprint_code`, `task_code`
   - Consistent identification pattern

2. **Skills Tracking**
   - Skills invoked during task
   - Success/failure per skill

3. **Frankfurt Alignment**
   - Self-check questions for epistemic honesty
   - "Would you bet money on this prediction?"

### Why Deprecated

Superseded by v5.1's observable-only philosophy, then v6.1's balanced approach. Frankfurt checks retained in v6.1.

---

## Database Tables

### `agents.evaluations_sprints`

Primary evaluation storage with v6.1 columns:

| Column | Type | v6.1 |
|--------|------|------|
| `phase` | VARCHAR | 'start' or 'end' |
| `agent_code` | VARCHAR | Agent identifier |
| `task_code` | VARCHAR | Task identifier |
| `sprint_id_int` | INTEGER | Sprint number |
| `start_client_request_id` | UUID | BLOB1 idempotency key |
| `end_client_request_id` | UUID | BLOB2 idempotency key |
| `start_evaluation_id` | UUID | FK to START row |
| `start_hash` | VARCHAR | Tamper detection |
| `brier_score` | NUMERIC | Computed score |
| `lifetime_events` | JSONB | Event array |
| `telemetry` | JSONB | MCP metrics |
| `schema_version` | VARCHAR | '6.1' |

### `sprints.agent_calibration`

Aggregated Brier scores per agent over time.

---

## MCP Tools

### BLOB1 Submission

```python
mcp__agents__submit_evaluation_start(
    start_client_request_id="<uuid>",
    sprint_id=21,
    agent_code="blackrod",
    task_code="STORY-021-001",
    predictions={"p_success": 0.75, "estimated_duration_minutes": 60}
)
```

### BLOB2 Submission

```python
mcp__agents__submit_evaluation_end(
    end_client_request_id="<uuid>",
    start_client_request_id="<uuid-from-blob1>",
    agent_code="blackrod",
    actuals={"actual": 1, "actual_duration_minutes": 45},
    outcome={"status": "complete"}
)
```

---

## Resilience

`mcp_servers/agents_mcp/handlers/blob_resilience.py` provides:

- Local file persistence when DB unavailable
- Orphan BLOB detection and cleanup
- Retry with exponential backoff
- State file: `~/.claude/state/active_blobs.json`

---

## See Also

- [Blackrod Agent Prompt](../../agents/anomalon/curious_council/blackrod/agent.md) - v6.1 schema embedded
- [Agent Golden Template](../agent_golden_template/agent.md) - v6.1 metrics JSON structure
- [Sprint 021 Plan](../../../sprints/021/sprint_021_plan.md) - v6.2 implementation plan
