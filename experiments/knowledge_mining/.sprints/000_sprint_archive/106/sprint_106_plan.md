# Sprint 106: Sentinel Activation

**Start Date:** 2026-02-04
**Status:** COMPLETE
**Type:** Feature + Carryover

---

## Sprint Goal

> Activate the Sentinel Program with automated triggers and complete deferred infrastructure from Sprint 105-0.

---

## Carryover from Sprint 105-0

| ID | Item | Points | Priority | Original Story |
|----|------|--------|----------|----------------|
| CARRY-001 | Automated alert triggers (polling job) | 3 | P1 | STORY-105-0-002 |
| CARRY-002 | Sentinel FK constraints (needs UNIQUE) | 2 | P2 | STORY-105-0-006 |
| CARRY-003 | Alert trigger integration tests | 2 | P1 | New (from retro) |

---

## Sprint Backlog

### Carryover Stories (7 pts)

| Story | Points | Priority | Owner | Source |
|-------|--------|----------|-------|--------|
| STORY-106-001 | 3 | P1 | devops_dev | CARRY-001: Alert polling job |
| STORY-106-002 | 2 | P2 | database_dev | CARRY-002: Sentinel FK constraints (DONE) |
| STORY-106-003 | 2 | P1 | qa_dev | CARRY-003: Alert trigger tests |

### New Stories (TBD)

| Story | Points | Priority | Owner | Description |
|-------|--------|----------|-------|-------------|
| STORY-106-004 | 5 | P1 | sadc-lead | Sentinel dashboard (basic) |
| STORY-106-005 | 3 | P2 | devops_dev | BLOB orphan detection |
| STORY-106-006 | 3 | P2 | def-lead | Blackrod auto-escalation |

**Total Points:** 18

---

## Stories

### STORY-106-001: Alert Polling Job

**Carryover from:** STORY-105-0-002

**As a** sentinel operator
**I want** automated alert triggers running as a background job
**So that** alerts are raised without manual intervention

#### Acceptance Criteria

- [ ] Polling job runs every 5 minutes
- [ ] Detects AGENT_ORPHAN: BLOB-1 without BLOB-2 after 2x expected_duration
- [ ] Detects CALIBRATION_POOR: rolling Brier > 0.40
- [ ] Raises alerts via `sentinel_raise_alert` handler
- [ ] Logs execution to `sentinel.execution_logs`
- [ ] Can be started/stopped via CLI

#### Technical Notes

```python
# Option 1: Scheduled task (simple)
# scripts/sentinel_trigger_job.py
# Run via: python scripts/sentinel_trigger_job.py --daemon

# Option 2: Celery beat (production)
# Add to celery_app configuration
```

#### Estimate

- Points: 3
- Complexity: Medium

---

### STORY-106-002: Sentinel FK Constraints

**Carryover from:** STORY-105-0-006

**As a** DBA
**I want** FK constraints from sentinel to agents schema
**So that** referential integrity is maintained

#### Acceptance Criteria

- [ ] Add UNIQUE constraint to `agents.agents.agent_name`
- [ ] Add FK from `sentinel.blobs.agent_name` to `agents.agents.agent_name`
- [ ] Migration 068_sentinel_fk_constraints.py
- [ ] Handle existing data (no orphans)

#### Technical Notes

```sql
-- Step 1: Verify no duplicates
SELECT agent_name, COUNT(*) FROM agents.agents GROUP BY agent_name HAVING COUNT(*) > 1;

-- Step 2: Add unique constraint
ALTER TABLE agents.agents ADD CONSTRAINT agents_agent_name_unique UNIQUE (agent_name);

-- Step 3: Add FK
ALTER TABLE sentinel.blobs ADD CONSTRAINT fk_blobs_agent 
    FOREIGN KEY (agent_name) REFERENCES agents.agents(agent_name);
```

#### Estimate

- Points: 2
- Complexity: Low

---

### STORY-106-003: Alert Trigger Tests

**Carryover from:** Sprint 105-0 retro

**As a** QA engineer
**I want** integration tests for alert triggers
**So that** trigger logic is validated in CI

#### Acceptance Criteria

- [ ] Test AGENT_ORPHAN trigger logic
- [ ] Test CALIBRATION_POOR trigger logic
- [ ] Mock database for unit tests
- [ ] Integration test with real DB (optional)
- [ ] Add to pytest suite

#### Technical Notes

```python
# tests/test_sentinel_triggers.py

def test_orphan_detection():
    # Insert BLOB-1 without BLOB-2
    # Run trigger check
    # Assert alert raised

def test_calibration_poor_detection():
    # Insert BLOB-2 records with high Brier scores
    # Run trigger check
    # Assert alert raised
```

#### Estimate

- Points: 2
- Complexity: Low

---

### STORY-106-004: Sentinel Dashboard (Basic)

**As a** system operator
**I want** a basic dashboard for Sentinel status
**So that** I can see alerts and calibration at a glance

#### Acceptance Criteria

- [ ] Dashboard shows open alerts count by severity
- [ ] Dashboard shows recent observations (last 24h)
- [ ] Dashboard shows agents with poor calibration
- [ ] CLI-based (terminal UI) or simple HTML
- [ ] Can refresh on demand

#### Technical Notes

Start with CLI dashboard using `rich` library:

```python
# scripts/sentinel_dashboard.py
# Uses rich.table and rich.live for auto-refresh
```

#### Estimate

- Points: 5
- Complexity: Medium

---

### STORY-106-005: BLOB Orphan Detection

**As a** sentinel operator
**I want** automatic detection of orphaned BLOBs
**So that** agents with incomplete BLOB pairs are flagged

#### Acceptance Criteria

- [ ] Query for BLOB-1 records older than 2x expected_duration
- [ ] Check if corresponding BLOB-2 exists
- [ ] Raise AGENT_ORPHAN alert if missing
- [ ] Include in polling job (STORY-106-001)

#### Technical Notes

```sql
SELECT b1.blob_id, b1.agent_name, b1.task_code, b1.created_at
FROM sentinel.blobs b1
WHERE b1.blob_type = 'BLOB-1'
  AND b1.created_at < NOW() - INTERVAL '2 hours'
  AND NOT EXISTS (
    SELECT 1 FROM sentinel.blobs b2 
    WHERE b2.blob_type = 'BLOB-2' AND b2.blob_1_id = b1.blob_id
  );
```

#### Estimate

- Points: 3
- Complexity: Low

---

### STORY-106-006: Blackrod Auto-Escalation

**As a** Blackrod sentinel
**I want** automatic escalation rules
**So that** unresolved alerts escalate correctly

#### Acceptance Criteria

- [ ] ALERT unresolved > 4 hours → escalate to L3
- [ ] CRITICAL unresolved > 1 hour → escalate to Curious
- [ ] Log escalation in `sentinel.execution_logs`
- [ ] Notify via alert update (add escalation note)

#### Technical Notes

Add to polling job or separate escalation job.

#### Estimate

- Points: 3
- Complexity: Medium

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Alert polling job | Running | Pending |
| ORPHAN trigger | Functional | Pending |
| CALIBRATION trigger | Functional | Pending |
| FK constraints | Applied | ✅ Complete |
| Trigger tests | In pytest | Pending |

---

## Dependencies

| Dependency | Status | Notes |
|------------|--------|-------|
| Sentinel schema | ✅ Complete | Sprint 105 |
| Sentinel MCP tools | ✅ Complete | Sprint 105-0 |
| Phylax/Akrites agents | ✅ Complete | Sprint 105-0 |
| DATABASE.md | ✅ Complete | Sprint 105-0 |

---

## Risk Assessment

| Risk | Impact | Likelihood | Mitigation |
|------|--------|------------|------------|
| Polling job resource usage | Medium | Low | Start with 5-min interval |
| FK constraint breaks existing data | Low | Low | Check for orphans first |
| Dashboard scope creep | Medium | Medium | Keep CLI-only for MVP |

---

*The watchers wake. Sentinel activates.*

---

## Approval

| Role | Status |
|------|--------|
| Scrum Master | Pending |
| Blackrod | Pending |
| SADC Lead | Pending |
