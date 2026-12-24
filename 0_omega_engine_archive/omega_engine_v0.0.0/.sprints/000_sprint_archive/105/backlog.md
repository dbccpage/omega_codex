# Sprint 105: Backlog

## Epic 1: Sentinel Architecture

### Story 1.1: Architecture Design

**Points:** 5
**Assignee:** sadc-lead

Document sentinel position above orchestration.

**Tasks:**

- [ ] Create SENTINEL.md in `.anomalon/`
- [ ] Define sentinel → component relationships
- [ ] Include ASCII architecture diagram
- [ ] Define sentinel vs orchestrator responsibilities

**Acceptance:**

- [ ] SENTINEL.md exists with complete spec
- [ ] Diagram shows sentinel above orchestration

---

### Story 1.2: Database Schema

**Points:** 5
**Assignee:** sadc-lead

Create sentinel tables in sdlc database.

**Tasks:**

- [ ] Create `sentinel` schema
- [ ] Create `sentinel.observations` table
- [ ] Create `sentinel.alerts` table
- [ ] Create `sentinel.enforcements` table
- [ ] Create `sentinel.blobs` table
- [ ] Create `sentinel.execution_logs` table

**Acceptance:**

- [ ] 5 tables exist with correct columns
- [ ] FK constraints in place

---

## Epic 2: Blackrod Agent

### Story 2.1: Agent Definition

**Points:** 3
**Assignee:** def-lead

Define Blackrod as chief sentinel.

**Tasks:**

- [ ] Create agent definition file
- [ ] Create skill manifest
- [ ] Insert to database
- [ ] Link to Thanatos (DEF)

**Acceptance:**

- [ ] Agent in DB
- [ ] Manifest exists

---

## Epic 3: BLOB Tracking

### Story 3.1: BLOB-1 Spawn

**Points:** 5
**Assignee:** sadc-lead

Implement spawn prediction tracking.

**Tasks:**

- [ ] Define BLOB-1 JSON schema
- [ ] Create file format for disk
- [ ] Document spawn protocol
- [ ] Insert test BLOB-1

**Acceptance:**

- [ ] Can insert BLOB-1 to DB
- [ ] File format documented

---

### Story 3.2: BLOB-2 Despawn

**Points:** 5
**Assignee:** sadc-lead

Implement despawn actual tracking.

**Tasks:**

- [ ] Define BLOB-2 JSON schema
- [ ] Link to BLOB-1
- [ ] Implement Brier score calculation
- [ ] Document despawn protocol

**Acceptance:**

- [ ] BLOB-2 linked to BLOB-1
- [ ] Brier score calculates correctly

---

### Story 3.3: Execution Logs

**Points:** 3
**Assignee:** sadc-lead

Create structured execution logs.

**Tasks:**

- [ ] Define log entry format
- [ ] Create file-based log format
- [ ] Document logging protocol

**Acceptance:**

- [ ] Can insert and query logs

---

## Epic 4: Protocols

### Story 4.1: Alert Types

**Points:** 5
**Assignee:** def-lead

Define alert types and escalation.

**Tasks:**

- [ ] Define SentinelAlert enum
- [ ] Document escalation matrix
- [ ] Define severity levels
- [ ] Create alert protocol doc

**Acceptance:**

- [ ] 10+ alert types defined
- [ ] All have escalation path

---

### Story 4.2: Enforcement Actions

**Points:** 3
**Assignee:** def-lead

Define enforcement action types.

**Tasks:**

- [ ] Define SentinelEnforcement enum
- [ ] Document authorization levels
- [ ] Create enforcement audit trail spec

**Acceptance:**

- [ ] 10+ enforcement types
- [ ] All have authorization level

---

## Summary

| Epic | Points |
|------|--------|
| Sentinel Architecture | 10 |
| Blackrod Agent | 3 |
| BLOB Tracking | 13 |
| Protocols | 8 |
| **Total** | **34** |
