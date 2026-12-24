# BLOB Schema v6.2 Changelog

**Version:** 6.2
**Released:** Sprint 021
**Migration:** `042_v62_blob_schema.py`
**Status:** CURRENT PRODUCTION

---

## Summary

v6.2 introduces **explicit targets with settlement rules** to eliminate Brier score ambiguity. Instead of a single `p_success` field, agents now define multiple targets, each with clear success criteria and settlement rules.

---

## New Features

### Explicit Targets

BLOB1 now requires a `targets` object defining what is being predicted:

```json
{
  "targets": {
    "success_v1": {
      "type": "boolean",
      "statement": "Story acceptance criteria fully met",
      "settlement_rule": "All AC checkboxes marked complete in sprint board"
    }
  }
}
```

**Target Types:**
- `boolean` - True/false outcome
- `numeric` - Number with threshold comparison
- `categorical` - One of predefined categories

### Keyed Predictions

Predictions are now keyed by target name:

```json
{
  "predictions": {
    "success_v1": {"p": 0.85, "confidence": 0.7},
    "duration_minutes": {"p50": 30, "p90": 60}
  }
}
```

### Quantile Duration Estimates

Duration estimates now use quantile format:

```json
{
  "duration_minutes": {
    "p50": 30,
    "p90": 60
  }
}
```

This replaces the single `estimated_duration_minutes` integer from v6.1.

### Explicit Outcomes

BLOB2 now uses an `outcomes` object keyed by target name:

```json
{
  "outcomes": {
    "success_v1": {
      "value": true,
      "settled_by": "manual review",
      "evidence": "PR #123 merged"
    }
  }
}
```

### Per-Target Brier Scores

Brier scores are computed per target and stored in `brier_scores_json`:

```json
{
  "brier_scores": {
    "success_v1": 0.0225
  },
  "brier_score": 0.0225  // Aggregate (mean)
}
```

---

## Database Columns Added (Migration 042)

| Column | Type | Purpose |
|--------|------|---------|
| `targets_json` | JSONB | Target definitions with settlement rules (BLOB1) |
| `outcomes_json` | JSONB | Actual outcomes keyed by target (BLOB2) |
| `brier_scores_json` | JSONB | Per-target Brier scores |
| `duration_estimate_json` | JSONB | Structured {p50, p90} estimates |
| `actual_duration_minutes` | INTEGER | Actual duration for comparison |

GIN indexes created for efficient JSONB queries.

---

## Breaking Changes from v6.1

1. **targets field required** - BLOB1 must include `targets` object (auto-generated from v6.1 format for backwards compatibility)
2. **outcomes field required** - BLOB2 must include `outcomes` object (auto-generated from v6.1 `actuals` for backwards compatibility)
3. **Duration format** - `estimated_duration_minutes` replaced by `predictions.duration_minutes.{p50, p90}`

---

## Backwards Compatibility

v6.2 handlers automatically convert v6.1 payloads:

### v6.1 Input (still accepted):
```json
{
  "predictions": {
    "p_success": 0.85,
    "estimated_duration_minutes": 45
  }
}
```

### Auto-converted to v6.2:
```json
{
  "targets": {
    "success_v1": {
      "type": "boolean",
      "statement": "Task completes successfully",
      "settlement_rule": "Manual assessment or CI pipeline"
    }
  },
  "predictions": {
    "success_v1": {"p": 0.85},
    "duration_minutes": {"p50": 45, "p90": 67}
  }
}
```

---

## Design Rationale

### Why Settlement Rules?

v6.1's `p_success` was ambiguous - what counts as "success"? Different agents could interpret success differently, making Brier scores meaningless for calibration tracking.

v6.2 settlement rules make success criteria explicit and measurable:
- "All AC checkboxes marked complete"
- "CI pipeline passes"
- "Code review approved"

### Why Quantile Duration?

Single-point estimates hide uncertainty. The `{p50, p90}` format captures both expected case and worst case, enabling better sprint planning.

### Why Per-Target Brier Scores?

When a story has multiple success criteria, a single aggregate score hides which predictions were accurate. Per-target scores enable fine-grained calibration analysis.

---

## Files

- `blob1_start.schema.json` - BLOB1 v6.2 schema (spawn)
- `blob2_end.schema.json` - BLOB2 v6.2 schema (despawn)
- `CHANGELOG.md` - This file

---

## References

- [Sprint 021 Plan](../../../../sprints/021/sprint_021_plan.md) - STORY-021-001
- [SCHEMA_EVOLUTION.md](../SCHEMA_EVOLUTION.md) - Full version history
- [v6.1 CHANGELOG](../v6.1/CHANGELOG.md) - Previous version
