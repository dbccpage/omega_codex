# BLOB Schema v6.2 Design Document

**Version:** 6.2
**Status:** IMPLEMENTED
**Sprint:** 021
**Story:** STORY-021-001
**Priority:** P0 (CRITICAL)

> **Note:** This file documents the design rationale for v6.2.
> For the actual schemas, see `blob1_start.schema.json` and `blob2_end.schema.json`.
> For the changelog, see `CHANGELOG.md`.

---

## Overview

v6.2 will introduce explicit settlement rules and structured forecasting to improve Brier score reliability.

---

## Planned Changes

### 1. Questions with Settlement Rules

Define what is being predicted with explicit measurement criteria:

```json
{
  "questions": {
    "success_v1": {
      "type": "binary",
      "statement": "Task completes successfully by completion time",
      "settlement": {
        "rule_id": "success_v1",
        "rule_text": "outcome.status == 'complete' AND deliverables_accepted == true",
        "source_of_truth": ["workflow-engine"]
      }
    },
    "duration_active_minutes_v1": {
      "type": "numeric",
      "unit": "minutes",
      "statement": "Active work duration (not wall-clock)",
      "settlement": {
        "rule_id": "duration_active_minutes_v1",
        "source_of_truth": ["agent-timer"]
      }
    }
  }
}
```

### 2. Forecasts with Epistemic Status

Track prediction source and confidence:

```json
{
  "forecasts": {
    "success_v1": {
      "p": 0.85,
      "forecasted_at": "2026-01-11T10:00:00Z",
      "source": "agent:blackrod",
      "epistemic_status": "estimated"
    },
    "duration_active_minutes_v1": {
      "point": 45,
      "forecasted_at": "2026-01-11T10:00:00Z",
      "source": "agent:blackrod",
      "epistemic_status": "estimated"
    }
  }
}
```

### 3. Outcomes with Rule Mappings

Link observations to settlement rules:

```json
{
  "outcomes": {
    "success_v1": {
      "value": true,
      "observed_at": "2026-01-11T11:30:00Z",
      "source": "workflow-engine",
      "rule_id": "success_v1"
    },
    "duration_active_minutes_v1": {
      "value": 52,
      "observed_at": "2026-01-11T11:30:00Z",
      "source": "agent-timer"
    }
  }
}
```

### 4. Explicit Brier Components

Document scoring inputs for auditability:

```json
{
  "metrics": {
    "brier_success_v1": {
      "value": 0.0225,
      "inputs": {"p": 0.85, "outcome": 1},
      "computed_by": "analyzer:v6.2",
      "computed_at": "2026-01-11T11:30:00Z",
      "question_id": "success_v1",
      "scoring_rule": "brier"
    },
    "errors": {
      "duration_active_minutes_v1": {
        "predicted_point": 45,
        "actual": 52,
        "error": 7
      }
    }
  }
}
```

### 5. Raw Compatibility Layer

Backward compatibility with v6.1:

```json
{
  "raw_compat": {
    "predictions": {
      "p_success": 0.85,
      "estimated_duration_minutes": 45
    },
    "actuals": {
      "actual": 1,
      "actual_duration_minutes": 52
    }
  }
}
```

---

## Migration Plan

1. Create `alembic_sdlc/versions/042_v62_blob_schema.py`
2. Add new columns for v6.2 structure
3. Update MCP handlers in `evaluation_handlers.py`
4. Create schema files:
   - `blob1_start.schema.json`
   - `blob2_end.schema.json`
5. Update agent prompts to use v6.2 format

---

## Design Rationale

### Why Settlement Rules?

v6.1's `p_success` is ambiguous - what counts as "success"? Settlement rules make success criteria explicit and measurable, reducing scoring disputes.

### Why Epistemic Status?

Tracking whether a forecast is `estimated` vs `measured` vs `observed` helps distinguish agent predictions from external data.

### Why Raw Compatibility?

Existing tooling expects v6.1 fields. `raw_compat` provides a translation layer during transition.

---

## Files (To Be Created)

- `blob1_start.schema.json` - BLOB1 v6.2 schema
- `blob2_end.schema.json` - BLOB2 v6.2 schema
- `CHANGELOG.md` - Version changelog

---

## References

- [Sprint 021 Plan](../../../../sprints/021/sprint_021_plan.md) - STORY-021-001
- [v6.2 Examples](../../../../sprints/021/new_stories/) - Sprint planning examples
- [SCHEMA_EVOLUTION.md](../SCHEMA_EVOLUTION.md) - Version history
