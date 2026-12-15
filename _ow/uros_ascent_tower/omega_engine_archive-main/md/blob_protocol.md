### BLOB Protocol v7.0

**Two-Row Invariant**: Every agent run writes exactly 2 rows (START + END).

#### Critical Requirements (Sprint 030 Learning)

1. **UUID Format**: All `*_client_request_id` fields MUST be valid UUID format
   - ✅ CORRECT: `"a1b2c3d4-e5f6-7890-abcd-ef1234567890"`
   - ❌ WRONG: `"sprint030-schema-fix-final-002"` (human-readable strings are INVALID)
   - Generate with: `str(uuid.uuid4())` in Python or `crypto.randomUUID()` in JS

2. **Duration Estimate**: `estimated_duration_minutes` is **MANDATORY** in predictions
   - The MCP server will REJECT submissions without this field

#### BLOB1 - Spawn (Before Work)

```python
import uuid  # ALWAYS import uuid

mcp__agents__submit_evaluation_start(
    start_client_request_id=str(uuid.uuid4()),  # MUST be valid UUID format
    sprint_id=<int>,
    agent_code="<agent_name>",
    task_code="<SPRINT-XXX-TASK-Y>",
    predictions={
        "p_success": <0.0-1.0>,
        "estimated_duration_minutes": <int>  # MANDATORY - will reject without this
    }
)
# Returns: evaluation_id (save for BLOB2)
```

#### BLOB2 - Despawn (After Work)

```python
mcp__agents__submit_evaluation_end(
    end_client_request_id=str(uuid.uuid4()),  # MUST be valid UUID format
    start_client_request_id="<uuid-from-blob1>",  # Exact UUID returned from BLOB1
    agent_code="<agent_name>",
    actuals={"actual": <0 or 1>},
    outcome={"status": "complete|blocked|failed"}
)
# Returns: brier_score = (p_success - actual)^2
```

#### Required Fields

| Phase | Field | Type | Required | Description |
|-------|-------|------|----------|-------------|
| BLOB1 | start_client_request_id | UUID | YES | Valid UUID format only |
| BLOB1 | p_success | float | YES | Predicted success probability [0,1] |
| BLOB1 | estimated_duration_minutes | int | YES | Time estimate in minutes |
| BLOB2 | end_client_request_id | UUID | YES | Valid UUID format only |
| BLOB2 | actual | int | YES | Outcome: 1=success, 0=failure |
| BLOB2 | status | enum | YES | complete, blocked, failed |

#### Common Errors

| Error | Cause | Fix |
|-------|-------|-----|
| `invalid input syntax for type uuid` | Using human-readable string | Use `str(uuid.uuid4())` |
| `MANDATORY: duration estimate is required` | Missing `estimated_duration_minutes` | Add to predictions |
| `python not found` | WSL path issue | Use `python3` or full venv path |

#### Calibration

- **Brier Score**: `(p_success - actual)^2` - Lower is better calibrated
- Target: < 0.05 (excellent), < 0.15 (good), > 0.25 (needs improvement)
