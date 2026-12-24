# Sprint 105: Sentinel Program (Blackrod)

**Source:** Architecture Roadmap + COUNCIL_ORCHESTRATION_SYSTEM.md
**Date:** 2026-02-04
**Status:** PLANNING
**Type:** Infrastructure Sprint

---

## Sprint Goal

> Define and implement the Sentinel Program — the distributed verification layer that exists above orchestration and monitors all system activity.

---

## Sprint Backlog

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-105-001: Sentinel architecture design | 5 | P0 | sadc-lead | Architecture |
| STORY-105-002: Sentinel database schema | 5 | P0 | sadc-lead | Database |
| STORY-105-003: Blackrod agent definition | 3 | P0 | def-lead | Agents |
| STORY-105-004: BLOB-1 spawn tracking | 5 | P1 | sadc-lead | Calibration |
| STORY-105-005: BLOB-2 despawn tracking | 5 | P1 | sadc-lead | Calibration |
| STORY-105-006: Execution log schema | 3 | P1 | sadc-lead | Monitoring |
| STORY-105-007: Alert types & escalation | 5 | P2 | def-lead | Protocols |
| STORY-105-008: Enforcement actions | 3 | P2 | def-lead | Protocols |

**Total Points:** 34

---

## Stories

### STORY-105-001: Sentinel Architecture Design

**As a** system architect
**I want** a documented sentinel architecture
**So that** the monitoring layer is clearly defined above orchestration

#### Acceptance Criteria

- [ ] Document sentinel position above orchestration
- [ ] Define sentinel → component relationships
- [ ] Create SENTINEL.md in `.anomalon/`
- [ ] Include architecture diagram (ASCII)
- [ ] Define sentinel vs orchestrator responsibilities

#### Technical Notes

```
              ┌─────────────────────────────────┐
              │       BLACKROD SENTINEL         │
              │   (Above Everything)            │
              └──────────────┬──────────────────┘
                             │ observes
       ┌─────────────────────┼─────────────────────┐
       ▼                     ▼                     ▼
┌─────────────┐       ┌─────────────┐       ┌─────────────┐
│ Orchestrator│       │  Pipelines  │       │   Agents    │
└──────┬──────┘       └─────────────┘       └─────────────┘
       │
       ▼ routes
┌─────────────┐
│   Engines   │
└─────────────┘
```

Sentinel responsibilities:

- Semantic audit (intent, not just tokens)
- Behavioral analytics (agent drift detection)
- Cross-agent anomaly detection
- Calibration enforcement (BLOB tracking)
- Orphan agent detection

Orchestrator responsibilities:

- WorkUnit routing
- Pipeline phase management
- Engine invocation
- Retry logic

#### Test Requirements

- [ ] Test type: Document review
- [ ] Validation: SENTINEL.md exists with complete architecture

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-002: Sentinel Database Schema

**As a** database administrator
**I want** sentinel tables in the database
**So that** sentinel observations are persisted

#### Acceptance Criteria

- [ ] Create `sentinel` schema in `sdlc` database
- [ ] Create `sentinel.observations` table
- [ ] Create `sentinel.alerts` table
- [ ] Create `sentinel.enforcements` table
- [ ] Add FK constraints where applicable

#### Technical Notes

```sql
-- Sentinel schema
CREATE SCHEMA IF NOT EXISTS sentinel;

-- Observations (raw events)
CREATE TABLE sentinel.observations (
    observation_id SERIAL PRIMARY KEY,
    observed_at TIMESTAMP DEFAULT NOW(),
    observation_type VARCHAR(50) NOT NULL,  -- 'spawn', 'despawn', 'invoke', 'complete', 'error'
    subject_type VARCHAR(50) NOT NULL,       -- 'agent', 'engine', 'pipeline', 'sprint'
    subject_id VARCHAR(200) NOT NULL,
    details JSONB,
    severity VARCHAR(20) DEFAULT 'INFO'      -- 'INFO', 'WARNING', 'ALERT', 'CRITICAL'
);

-- Alerts (triggered conditions)
CREATE TABLE sentinel.alerts (
    alert_id SERIAL PRIMARY KEY,
    raised_at TIMESTAMP DEFAULT NOW(),
    alert_type VARCHAR(100) NOT NULL,        -- from SentinelAlert enum
    subject_id VARCHAR(200) NOT NULL,
    message TEXT,
    resolved_at TIMESTAMP,
    resolved_by VARCHAR(100)
);

-- Enforcements (actions taken)
CREATE TABLE sentinel.enforcements (
    enforcement_id SERIAL PRIMARY KEY,
    enforced_at TIMESTAMP DEFAULT NOW(),
    alert_id INT REFERENCES sentinel.alerts(alert_id),
    enforcement_type VARCHAR(100) NOT NULL,  -- from SentinelEnforcement enum
    target_id VARCHAR(200) NOT NULL,
    details JSONB
);
```

#### Test Requirements

- [ ] Test type: SQL verification
- [ ] Validation: All 3 tables exist with correct columns

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-003: Blackrod Agent Definition

**As a** governance lead
**I want** Blackrod defined as the chief sentinel agent
**So that** there is a named authority for sentinel operations

#### Acceptance Criteria

- [ ] Create blackrod agent definition in `.anomalon/agents/`
- [ ] Create blackrod skill manifest
- [ ] Insert blackrod to `sdlc.agents.agents` table
- [ ] Link to Thanatos council (DEF)
- [ ] Define escalation path: Blackrod → Curious Council

#### Technical Notes

Agent definition:

```yaml
name: blackrod
full_name: Blackrod Sentinel
role: Chief Sentinel
council: DEF
level: L2
skills:
  - sentinel-observation
  - alert-triage
  - enforcement-dispatch
  - calibration-review
escalates_to: curious-council
reports_from:
  - phylax-noc
  - akrites-jsoc
  - ares-red
  - aspis-blue
```

Blackrod responsibilities:

- Final escalation point for all alerts
- Authority to halt sprint execution
- Authority to quarantine agents
- Reviews calibration reports

#### Test Requirements

- [ ] Test type: SQL + file verification
- [ ] Validation: Agent exists in DB and manifest exists

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-105-004: BLOB-1 Spawn Tracking

**As a** sentinel operator
**I want** BLOB-1 records for every agent spawn
**So that** predictions can be tracked for calibration

#### Acceptance Criteria

- [ ] Create `sentinel.blobs` table (type = 'BLOB-1' or 'BLOB-2')
- [ ] Define BLOB-1 schema (predictions)
- [ ] Create BLOB-1 file format for disk storage
- [ ] Document spawn protocol

#### Technical Notes

BLOB-1 schema:

```json
{
  "blob_type": "BLOB-1",
  "blob_id": "uuid",
  "timestamp": "ISO8601",
  "agent_name": "string",
  "spawned_by": "string (parent agent)",
  "task_code": "string (sprint_task_id)",
  "predictions": {
    "p_success": 0.0-1.0,
    "expected_duration_minutes": int,
    "expected_sub_agents": ["agent_names"],
    "expected_skills": ["skill_names"]
  },
  "context": {
    "sprint": "string",
    "phase": "string"
  }
}
```

Database table:

```sql
CREATE TABLE sentinel.blobs (
    blob_id UUID PRIMARY KEY DEFAULT gen_random_uuid(),
    blob_type VARCHAR(10) NOT NULL CHECK (blob_type IN ('BLOB-1', 'BLOB-2')),
    created_at TIMESTAMP DEFAULT NOW(),
    agent_name VARCHAR(100) NOT NULL,
    spawned_by VARCHAR(100),
    task_code VARCHAR(200),
    data JSONB NOT NULL
);
```

#### Test Requirements

- [ ] Test type: Schema + insert test
- [ ] Validation: Can insert BLOB-1 record

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-005: BLOB-2 Despawn Tracking

**As a** sentinel operator
**I want** BLOB-2 records for every agent despawn
**So that** actuals can be compared to predictions

#### Acceptance Criteria

- [ ] Define BLOB-2 schema (actuals)
- [ ] Link BLOB-2 to corresponding BLOB-1
- [ ] Calculate Brier score on despawn
- [ ] Create despawn protocol

#### Technical Notes

BLOB-2 schema:

```json
{
  "blob_type": "BLOB-2",
  "blob_id": "uuid",
  "blob_1_id": "uuid (link to spawn)",
  "timestamp": "ISO8601",
  "agent_name": "string",
  "task_code": "string",
  "actuals": {
    "success": true/false,
    "actual_duration_minutes": int,
    "sub_agents_spawned": ["agent_names"],
    "skills_invoked": ["skill_names"],
    "retries": int,
    "errors": ["error_messages"]
  },
  "brier_score": 0.0-1.0,
  "calibration_note": "string"
}
```

Brier score calculation:

```python
# For binary success prediction
brier = (prediction - actual)^2
# Lower is better (0.0 = perfect calibration)
```

#### Test Requirements

- [ ] Test type: Schema + calculation test
- [ ] Validation: Brier score calculates correctly

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-006: Execution Log Schema

**As a** auditor
**I want** structured execution logs
**So that** all agent actions are traceable

#### Acceptance Criteria

- [ ] Create `sentinel.execution_logs` table
- [ ] Define log entry format
- [ ] Create file-based log format for disk storage
- [ ] Document logging protocol

#### Technical Notes

Log format:

```
{timestamp} | {action} | {agent} | {key}={value} | ...
```

Actions:

- SPAWN
- DESPAWN
- INVOKE (skill start)
- COMPLETE (skill end)
- ERROR
- RETRY

Database table:

```sql
CREATE TABLE sentinel.execution_logs (
    log_id SERIAL PRIMARY KEY,
    logged_at TIMESTAMP DEFAULT NOW(),
    action VARCHAR(20) NOT NULL,
    agent_name VARCHAR(100) NOT NULL,
    skill_name VARCHAR(100),
    status VARCHAR(20),
    details JSONB,
    sprint_id VARCHAR(50),
    pipeline_id VARCHAR(50)
);
```

#### Test Requirements

- [ ] Test type: Insert test
- [ ] Validation: Can insert and query logs

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-105-007: Alert Types & Escalation

**As a** operations team member
**I want** defined alert types and escalation paths
**So that** issues are handled systematically

#### Acceptance Criteria

- [ ] Define SentinelAlert enum types
- [ ] Document escalation matrix
- [ ] Create alert protocol document
- [ ] Define severity levels

#### Technical Notes

SentinelAlert types:

```python
class SentinelAlert(Enum):
    # Agent-level
    AGENT_DRIFT = "agent_drift"           # Agent behavior changed significantly
    AGENT_ORPHAN = "agent_orphan"         # Spawned but never despawned
    AGENT_LOOP = "agent_loop"             # Agent stuck in retry loop
    
    # Calibration-level
    CALIBRATION_POOR = "calibration_poor" # Brier score above threshold
    PREDICTION_MISS = "prediction_miss"   # Large variance from prediction
    
    # System-level
    PIPELINE_STALL = "pipeline_stall"     # Pipeline phase stuck
    ENGINE_FAIL = "engine_fail"           # Engine invocation failed
    SPRINT_OVERRUN = "sprint_overrun"     # Sprint exceeded time budget
    
    # Security-level
    BOUNDARY_BREACH = "boundary_breach"   # Agent accessed forbidden resource
    METRIC_GAMING = "metric_gaming"       # Suspected metric manipulation
```

Escalation matrix:

| Alert Type | Severity | First Response | Escalate To |
|------------|----------|----------------|-------------|
| AGENT_DRIFT | WARNING | Phylax (NOC) | Blackrod |
| AGENT_ORPHAN | ALERT | Phylax (NOC) | Blackrod |
| BOUNDARY_BREACH | CRITICAL | Akrites (JSOC) | Blackrod → Curious |
| METRIC_GAMING | CRITICAL | Aletheia | Blackrod → Curious |

#### Test Requirements

- [ ] Test type: Document review
- [ ] Validation: All alert types have escalation path

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-105-008: Enforcement Actions

**As a** sentinel operator
**I want** defined enforcement actions
**So that** issues can be remediated systematically

#### Acceptance Criteria

- [ ] Define SentinelEnforcement enum types
- [ ] Document enforcement protocol
- [ ] Define authorization levels
- [ ] Create enforcement audit trail

#### Technical Notes

SentinelEnforcement types:

```python
class SentinelEnforcement(Enum):
    # Soft actions (automatic)
    LOG_WARNING = "log_warning"           # Record observation
    NOTIFY_AGENT = "notify_agent"         # Send message to agent
    QUARANTINE_OUTPUT = "quarantine_output" # Hold output for review
    
    # Medium actions (Phylax approval)
    PAUSE_AGENT = "pause_agent"           # Temporarily pause agent
    RETRY_FORCE = "retry_force"           # Force retry with new parameters
    REROUTE_TASK = "reroute_task"         # Send task to different agent
    
    # Hard actions (Blackrod approval)
    TERMINATE_AGENT = "terminate_agent"   # Kill agent execution
    HALT_PIPELINE = "halt_pipeline"       # Stop pipeline execution
    HALT_SPRINT = "halt_sprint"           # Stop entire sprint
    
    # Escalation actions (Curious Council approval)
    BLACKLIST_AGENT = "blacklist_agent"   # Permanently disable agent
    REVOKE_SKILL = "revoke_skill"         # Remove skill from agent
    SYSTEM_LOCKDOWN = "system_lockdown"   # Emergency stop all
```

Authorization levels:

| Level | Approver | Actions |
|-------|----------|---------|
| AUTO | System | LOG_WARNING, NOTIFY_AGENT |
| L4 | Phylax | QUARANTINE, PAUSE, RETRY, REROUTE |
| L3 | Blackrod | TERMINATE, HALT_PIPELINE, HALT_SPRINT |
| L1 | Curious | BLACKLIST, REVOKE, LOCKDOWN |

#### Test Requirements

- [ ] Test type: Document review
- [ ] Validation: All enforcements have authorization level

#### Estimate

- Points: 3
- Complexity: Low

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| SENTINEL.md exists | Yes | Pending |
| Sentinel schema tables | 5 tables | Pending |
| Blackrod agent | In DB + manifest | Pending |
| Alert types | 10+ defined | Pending |
| Enforcement types | 10+ defined | Pending |

---

## Out of Scope

- NOC (Phylax) full implementation (placeholder only)
- Akrites (JSOC) full implementation (placeholder only)
- Calibration dashboards
- Real-time alerting UI
- Automated enforcement execution

---

*Sprint 105 plan created 2026-02-04*
