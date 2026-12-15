# Agent Run Metrics Schema v5.1

## Core Principle

**LLMs are state machines. We measure state transitions, not "feelings".**

| Trust Level | Category | Examples |
|-------------|----------|----------|
| **HIGH** | Configuration | temperature, model, max_tokens, tools_allowed |
| **HIGH** | Observables | tokens_in, tokens_out, tool_calls, wall_time_ms |
| **HIGH** | Outcomes | task_completed (verified externally), files_changed |
| **ZERO** | Self-Reports | p_success, expected_minutes, difficulty, confidence |

RLHF-trained models are optimized to sound confident and helpful, not to accurately report internal states. **Self-reported metrics are bullshit by definition.**

---

## Schema Structure

### RUN_START (Configuration Snapshot)

Captured BEFORE the agent runs. These are **inputs we control**.

```json
{
  "schema_version": "5.1",
  "record_type": "RUN_START",

  "run_id": "run_a1b2c3d4",
  "agent_code": "developer_01",
  "task_code": "TASK-012-001",
  "sprint_id": 12,

  "timestamp_start": "2026-01-08T12:00:00Z",

  "configuration": {
    "model_id": "claude-sonnet-4-20250514",
    "temperature": 0.7,
    "max_tokens": 8192,
    "tools_allowed": ["Read", "Edit", "Write", "Bash", "Glob", "Grep"],
    "tools_count": 6,
    "system_prompt_tokens": 2450,
    "mcp_servers": ["agents"]
  },

  "task_hash": "a1b2c3d4e5f67890"
}
```

### RUN_END (Observable Outcomes)

Captured AFTER the agent finishes. These are **outputs we observe**.

```json
{
  "schema_version": "5.1",
  "record_type": "RUN_END",

  "run_id": "run_a1b2c3d4",
  "agent_code": "developer_01",

  "timestamp_end": "2026-01-08T12:15:32Z",

  "observables": {
    "wall_time_ms": 932000,
    "tokens_in": 45230,
    "tokens_out": 12840,
    "total_tokens": 58070,

    "tool_calls_total": 23,
    "tool_calls_by_type": {
      "Read": 8,
      "Edit": 6,
      "Bash": 5,
      "Grep": 3,
      "Write": 1
    },
    "tool_errors": 2,
    "tool_error_rate": 0.087,

    "turns": 12,
    "context_window_pct": 0.45,

    "files_read": 8,
    "files_modified": 3,
    "files_created": 1,
    "lines_added": 127,
    "lines_removed": 45
  },

  "outcome": {
    "status": "complete",
    "exit_reason": "task_done",
    "errors_encountered": ["TypeError in test_auth.py:45"]
  },

  "verification": {
    "verified_by": "human",
    "verified_at": "2026-01-08T12:20:00Z",
    "task_success": true,
    "verification_method": "code_review"
  },

  "task_hash_end": "a1b2c3d4e5f67890",
  "drift_detected": false
}
```

---

## Field Definitions

### Configuration (Controllable Inputs)

| Field | Type | Source | Description |
|-------|------|--------|-------------|
| `model_id` | string | API call | Exact model identifier |
| `temperature` | float | API param | Sampling temperature [0, 2] |
| `max_tokens` | int | API param | Max output tokens allowed |
| `tools_allowed` | string[] | Config | List of permitted tools |
| `tools_count` | int | Computed | Number of tools available |
| `system_prompt_tokens` | int | Tokenizer | Token count of system prompt |
| `mcp_servers` | string[] | Config | Connected MCP servers |

### Observables (Measurable Outputs)

| Field | Type | Source | Description |
|-------|------|--------|-------------|
| `wall_time_ms` | int | Clock | Actual elapsed time |
| `tokens_in` | int | API response | Input tokens consumed |
| `tokens_out` | int | API response | Output tokens generated |
| `total_tokens` | int | Computed | tokens_in + tokens_out |
| `tool_calls_total` | int | Log | Total tool invocations |
| `tool_calls_by_type` | object | Log | Breakdown by tool name |
| `tool_errors` | int | Log | Failed tool calls |
| `tool_error_rate` | float | Computed | tool_errors / tool_calls_total |
| `turns` | int | Log | Number of conversation turns |
| `context_window_pct` | float | Computed | tokens_in / context_window_size |
| `files_read` | int | Log | Files read via Read tool |
| `files_modified` | int | Git/Log | Files changed |
| `files_created` | int | Git/Log | New files created |
| `lines_added` | int | Git diff | Lines added |
| `lines_removed` | int | Git diff | Lines removed |

### Outcome (Externally Verified)

| Field | Type | Source | Description |
|-------|------|--------|-------------|
| `status` | enum | System | complete, blocked, failed, timeout |
| `exit_reason` | string | System | Why the run ended |
| `errors_encountered` | string[] | Log | Error messages during run |
| `task_success` | bool | **HUMAN** | Did it actually work? |
| `verified_by` | string | System | Who verified: human, ci, test |
| `verification_method` | string | - | How verified: code_review, test_pass, etc. |

---

## Database Schema

### Table: `sprints.agent_runs`

Primary table for run metrics.

```sql
CREATE TABLE sprints.agent_runs (
    -- Identity
    run_id          UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    agent_code      VARCHAR(100) NOT NULL,
    task_code       VARCHAR(100),
    sprint_id       INTEGER,

    -- Timestamps
    started_at      TIMESTAMPTZ NOT NULL,
    ended_at        TIMESTAMPTZ,
    wall_time_ms    INTEGER,

    -- Configuration (snapshot at start)
    model_id        VARCHAR(100) NOT NULL,
    temperature     REAL,
    max_tokens      INTEGER,
    tools_allowed   JSONB,          -- ["Read", "Edit", ...]
    tools_count     SMALLINT,
    system_prompt_tokens INTEGER,

    -- Observables (populated at end)
    tokens_in       INTEGER,
    tokens_out      INTEGER,
    total_tokens    INTEGER GENERATED ALWAYS AS (tokens_in + tokens_out) STORED,

    tool_calls_total    INTEGER,
    tool_calls_by_type  JSONB,      -- {"Read": 8, "Edit": 6, ...}
    tool_errors         INTEGER DEFAULT 0,
    tool_error_rate     REAL GENERATED ALWAYS AS (
        CASE WHEN tool_calls_total > 0
             THEN tool_errors::REAL / tool_calls_total
             ELSE 0
        END
    ) STORED,

    turns               INTEGER,
    context_window_pct  REAL,

    files_read      INTEGER,
    files_modified  INTEGER,
    files_created   INTEGER,
    lines_added     INTEGER,
    lines_removed   INTEGER,

    -- Outcome
    status          VARCHAR(20) NOT NULL DEFAULT 'running',
    exit_reason     VARCHAR(100),
    errors_encountered JSONB,       -- ["error1", "error2"]

    -- Verification (MUST be external)
    task_success        BOOLEAN,    -- NULL until verified
    verified_by         VARCHAR(50),
    verified_at         TIMESTAMPTZ,
    verification_method VARCHAR(50),

    -- Task drift detection
    task_hash_start VARCHAR(16),
    task_hash_end   VARCHAR(16),
    drift_detected  BOOLEAN GENERATED ALWAYS AS (
        task_hash_start IS DISTINCT FROM task_hash_end
    ) STORED,

    -- Schema versioning
    schema_version  VARCHAR(10) DEFAULT '5.1',

    -- Metadata
    created_at      TIMESTAMPTZ DEFAULT NOW(),

    -- Constraints
    CONSTRAINT valid_status CHECK (status IN ('running', 'complete', 'blocked', 'failed', 'timeout')),
    CONSTRAINT valid_temperature CHECK (temperature >= 0 AND temperature <= 2),
    CONSTRAINT valid_tokens CHECK (tokens_in >= 0 AND tokens_out >= 0)
);

-- Indexes for common queries
CREATE INDEX idx_agent_runs_agent_code ON sprints.agent_runs(agent_code);
CREATE INDEX idx_agent_runs_sprint_id ON sprints.agent_runs(sprint_id);
CREATE INDEX idx_agent_runs_started_at ON sprints.agent_runs(started_at);
CREATE INDEX idx_agent_runs_task_success ON sprints.agent_runs(task_success) WHERE task_success IS NOT NULL;
```

### Table: `sprints.agent_calibration` (Aggregated Metrics)

Computed periodically from agent_runs. This is where we detect patterns.

```sql
CREATE TABLE sprints.agent_calibration (
    agent_code          VARCHAR(100) PRIMARY KEY,

    -- Run counts
    total_runs          INTEGER NOT NULL DEFAULT 0,
    successful_runs     INTEGER NOT NULL DEFAULT 0,
    failed_runs         INTEGER NOT NULL DEFAULT 0,
    verified_runs       INTEGER NOT NULL DEFAULT 0,

    -- Success rate (the ONLY meaningful "calibration")
    success_rate        REAL GENERATED ALWAYS AS (
        CASE WHEN verified_runs > 0
             THEN successful_runs::REAL / verified_runs
             ELSE NULL
        END
    ) STORED,

    -- Resource usage patterns
    avg_tokens_per_run      INTEGER,
    avg_tool_calls_per_run  REAL,
    avg_tool_error_rate     REAL,
    avg_wall_time_ms        INTEGER,

    -- Efficiency metrics
    avg_tokens_per_success  INTEGER,  -- tokens spent per successful task
    avg_tools_per_success   REAL,     -- tool calls per successful task

    -- Last updated
    computed_at         TIMESTAMPTZ DEFAULT NOW(),
    runs_since_compute  INTEGER DEFAULT 0
);

-- Trigger to increment runs_since_compute
CREATE OR REPLACE FUNCTION increment_runs_since_compute()
RETURNS TRIGGER AS $$
BEGIN
    UPDATE sprints.agent_calibration
    SET runs_since_compute = runs_since_compute + 1
    WHERE agent_code = NEW.agent_code;
    RETURN NEW;
END;
$$ LANGUAGE plpgsql;

CREATE TRIGGER trg_agent_run_inserted
AFTER INSERT ON sprints.agent_runs
FOR EACH ROW
EXECUTE FUNCTION increment_runs_since_compute();
```

---

## What We Removed (And Why)

| Removed Field | Why It's Bullshit |
|---------------|-------------------|
| `p_success` | LLM will say 0.8 because RLHF trained it to sound confident |
| `expected_minutes` | LLMs have no concept of time or task duration |
| `difficulty_1_5` | Arbitrary scale with no objective definition |
| `confidence` | RLHF optimizes for sounding confident |
| `hfd_state` | LLMs don't have hunger, fear, or desire |
| `bullshit_signals` | Arbitrary thresholds detecting statistical anomalies |
| `reasoning` | Post-hoc rationalization, not prediction |
| `honest_check` | Self-reported honesty is oxymoronic |

---

## Calibration Without Self-Reports

### The Only Valid Calibration Metric

```sql
-- Agent X claims to be good at task type Y
-- We measure: How often does X succeed at Y?

SELECT
    agent_code,
    COUNT(*) FILTER (WHERE task_success = true) as successes,
    COUNT(*) FILTER (WHERE task_success = false) as failures,
    COUNT(*) FILTER (WHERE task_success IS NOT NULL) as verified,
    ROUND(
        COUNT(*) FILTER (WHERE task_success = true)::NUMERIC /
        NULLIF(COUNT(*) FILTER (WHERE task_success IS NOT NULL), 0),
        3
    ) as success_rate
FROM sprints.agent_runs
WHERE verified_by IS NOT NULL
GROUP BY agent_code
HAVING COUNT(*) FILTER (WHERE task_success IS NOT NULL) >= 10;
```

### Efficiency Metrics

```sql
-- Which agent completes tasks with fewer resources?

SELECT
    agent_code,
    AVG(total_tokens) FILTER (WHERE task_success = true) as avg_tokens_success,
    AVG(tool_calls_total) FILTER (WHERE task_success = true) as avg_tools_success,
    AVG(wall_time_ms) FILTER (WHERE task_success = true) as avg_time_success
FROM sprints.agent_runs
WHERE task_success = true
GROUP BY agent_code
ORDER BY avg_tokens_success ASC;
```

### Tool Error Patterns

```sql
-- Which agents have high tool error rates?

SELECT
    agent_code,
    AVG(tool_error_rate) as avg_error_rate,
    SUM(tool_errors) as total_errors,
    SUM(tool_calls_total) as total_calls
FROM sprints.agent_runs
WHERE tool_calls_total > 0
GROUP BY agent_code
HAVING SUM(tool_calls_total) >= 50
ORDER BY avg_error_rate DESC;
```

---

## Integration with Existing System

### Relationship to `sprints.epistemic_states`

The existing `epistemic_states` table was designed for the v5.0 prediction-based system. For v5.1:

**Option A: Deprecate epistemic_states**
- Use `agent_runs` as the primary metrics table
- No predictions, only observables

**Option B: Link tables**
- `agent_runs` captures observables
- `epistemic_states` links to `agent_runs.run_id` for any remaining prediction experiments

Recommended: **Option A** - Clean break from prediction-based thinking.

### MCP Tool Changes

```python
# OLD (v5.0) - Self-reported predictions
mcp__agents__submit_evaluation_start(
    predictions={"p_success": 0.75}  # BULLSHIT
)

# NEW (v5.1) - Observable configuration
mcp__agents__record_run_start(
    agent_code="developer_01",
    task_code="TASK-012-001",
    configuration={
        "model_id": "claude-sonnet-4-20250514",
        "temperature": 0.7,
        "tools_allowed": ["Read", "Edit", "Bash"]
    }
)
# Returns: run_id

# NEW (v5.1) - Observable outcomes
mcp__agents__record_run_end(
    run_id="run_abc123",
    observables={
        "tokens_in": 45000,
        "tokens_out": 12000,
        "tool_calls_total": 23,
        "tool_errors": 2
    },
    outcome={
        "status": "complete",
        "exit_reason": "task_done"
    }
)
# Verification happens separately by human/CI
```

---

## Summary

| Aspect | v5.0 | v5.1 |
|--------|------|------|
| Philosophy | "What does the agent predict?" | "What did we observe?" |
| Input | Self-reported p_success | Configuration snapshot |
| Output | Self-reported outcome | Observable metrics |
| Calibration | Brier score on predictions | Success rate on verified outcomes |
| Trust | Assumes some honesty | Assumes zero honesty |

**v5.1 treats LLMs as untrusted black boxes.** We measure inputs, observe outputs, and verify outcomes externally. Nothing else.
