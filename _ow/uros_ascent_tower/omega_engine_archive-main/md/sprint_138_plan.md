# Sprint 138 Plan

**Goal:** Deploy the minimum viable Sovereign Sentinel (Event Spine): invariant schema, admit-with-hold trigger, stub verification worker, and capability escrow so privileged MCP tools are gated on verification status.

**Type:** Feature (Sovereign Sentinel Phase 0)
**Capacity:** 18 points
**Branch:** sprint-138 (create from main before execution)

---

## Context

- **Source:** `.anomalon/sprints/138/backlog.md` and `additional_feedback.md`.
- **Current state:** Event Spine dual-writes to `sentinel.observations` (PostgreSQL) and `events.jsonl` (filesystem). No verification pipeline or capability gating.
- **Target state:** New table `events.event_spine` with verification columns; trigger sets `tentative` and notifies worker; stub worker sets `verified`; MCP FileSystem/Network tools check status before execution.

---

## Architecture Decisions

| Decision | Choice | Rationale |
|----------|--------|------------|
| Table location | `events.event_spine` (new schema + table) | Backlog specifies "events.event_spine"; keeps sentinel.observations for existing telemetry. |
| Trigger | BEFORE INSERT, set `verification_status = 'tentative'`, `pg_notify('verification_queue', payload)` | Non-blocking; worker can be added later. |
| Worker | Python listener on `verification_queue`; stub sets status to `verified` | End-to-end flow without Ripser/GUDHI/CEGAR in this sprint. |
| Capability gate | Check `verification_status = 'verified'` for current transition/context before FileSystem/Network | Fail-closed per backlog. |

---

## Stories

### [STORY-138-001] Deploy invariant schema for events.event_spine

**As a** platform engineer  
**I want** an Alembic migration that creates schema `events` and table `event_spine` with Sovereign Sentinel columns  
**So that** we can run admit-with-hold and verification workflow on a dedicated table.

#### Acceptance Criteria

- [ ] Migration creates schema `events` if not exists.
- [ ] Table `events.event_spine` has: `id` (PK), `transition_id` (UUID, nullable for now), `payload` (JSONB), `verification_status` (TEXT CHECK IN ('tentative','verified','quarantine') DEFAULT 'tentative'), `verification_token` (UUID), `invertible_fingerprint` (BYTEA), `cegar_refinement_count` (INTEGER DEFAULT 0), `spectral_signature` (JSONB), `spectral_consensus_score` (NUMERIC), `verification_heat_cost` (NUMERIC DEFAULT 0), `created_at` (TIMESTAMPTZ DEFAULT now()).
- [ ] Downgrade drops table and schema cleanly.
- [ ] Migration runs successfully on PostgreSQL 18.

#### Test Requirements

- [ ] Test type: integration (migration up/down)
- [ ] Test file: `tests/test_event_spine_schema.py` or existing alembic test pattern
- [ ] Coverage target: migration script exercised in test env
- [ ] **Assertion quality criteria:**
  - [ ] After upgrade, table and columns exist; after downgrade, table/schema removed.
  - [ ] No tautological assertions.

#### Technical Notes

- Use DB context/URL factory per [DB-URI] and [DB-ISOLATION]. No raw SQL in application layer.
- Align with `.claude/skills/alembic-migration/SKILL.md` for safe upgrade/downgrade.

#### Estimate

- Points: 5
- Complexity: Medium

---

### [STORY-138-002] Admit-with-hold trigger on events.event_spine

**As a** platform engineer  
**I want** a BEFORE INSERT trigger that sets `verification_status = 'tentative'` and notifies `verification_queue`  
**So that** a background worker can verify events asynchronously.

#### Acceptance Criteria

- [ ] Function `events.admit_with_hold()` (or equivalent) sets NEW.verification_status := 'tentative' and performs `pg_notify('verification_queue', payload)` with event identifier.
- [ ] Trigger attached to `events.event_spine` BEFORE INSERT.
- [ ] Trigger created in same or follow-up migration; downgrade removes trigger and function.

#### Test Requirements

- [ ] Test type: integration
- [ ] Test file: `tests/test_event_spine_trigger.py` or migration test
- [ ] **Assertion quality criteria:**
  - [ ] Insert results in tentative status and a notify (or verified path if worker runs in test).
  - [ ] Downgrade leaves table insertable without trigger.

#### Technical Notes

- Notify payload can be event id or JSON; worker stub will consume it. Keep minimal for Day 0.

#### Estimate

- Points: 2
- Complexity: Low

---

### [STORY-138-003] Sidecar verification worker stub

**As a** platform engineer  
**I want** a Python process that LISTENs to `verification_queue` and updates rows to `verified`  
**So that** the end-to-end flow (insert → trigger → notify → worker → verified) works before TDA/CEGAR are implemented.

#### Acceptance Criteria

- [ ] Python script or module that connects to PostgreSQL, executes LISTEN verification_queue.
- [ ] On notify, fetches event id from payload and runs UPDATE events.event_spine SET verification_status = 'verified' WHERE id = %s (or equivalent).
- [ ] No Ripser/GUDHI/CEGAR logic; stub only. Placeholder functions for future TDA/consensus/CEGAR are acceptable.
- [ ] Config via env or injected settings (no hardcoded credentials).

#### Test Requirements

- [ ] Test type: unit + integration
- [ ] Test file: `tests/test_verification_worker.py`
- [ ] **Assertion quality criteria:**
  - [ ] Worker processes a notify and updates status (integration with test DB or mock).
  - [ ] Connection/config built from env/injection.

#### Technical Notes

- Can live under `backend/` or `anomalon_kernel/`; prefer backend for sidecar. Use structlog, no print().

#### Estimate

- Points: 5
- Complexity: Medium

---

### [STORY-138-004] Capability escrow: gate FileSystem and Network tools

**As a** security owner  
**I want** FileSystem and Network MCP tools to check `verification_status == 'verified'` for the current transition/context before executing  
**So that** unverified events cannot trigger privileged actions.

#### Acceptance Criteria

- [ ] Before executing FileSystem (or equivalent) tool, code checks verification status for the relevant transition/event context.
- [ ] Before executing Network (or equivalent) tool, same check.
- [ ] If status is not `verified`, tool execution is aborted with a clear error (fail-closed).
- [ ] Check uses DB/connection from infrastructure layer (no raw SQL in domain).

#### Test Requirements

- [ ] Test type: unit (mocked DB) + integration if possible
- [ ] Test file: `tests/test_capability_gate.py` or extend existing MCP handler tests
- [ ] **Assertion quality criteria:**
  - [ ] When status is tentative/quarantine, tool returns error and does not perform action.
  - [ ] When status is verified, tool proceeds (or mock allows).
  - [ ] No tautological assertions.

#### Technical Notes

- Identify exact MCP tool entry points (e.g. in `anomalon_kernel/agents_mcp/` or server layer). Current event spine uses `get_event_spine()`; capability check may need transition_id from request context.

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-138-005] Wire event spine writes to events.event_spine

**As a** platform engineer  
**I want** event spine inserts to flow into `events.event_spine` so that trigger and worker can run  
**So that** end-to-end verification pipeline is exercised.

#### Acceptance Criteria

- [ ] When EventSpine (or designated path) emits an event that should be verified, insert targets `events.event_spine` with required columns (e.g. payload, transition_id if available).
- [ ] Existing dual-write to `sentinel.observations` and JSONL may remain; new path or extended write adds events.event_spine.
- [ ] No regression: existing tests for EventSpine still pass.

#### Test Requirements

- [ ] Test type: unit + integration
- [ ] Test file: `tests/test_event_spine.py` (extend) and/or new test for event_spine -> events.event_spine
- [ ] **Assertion quality criteria:**
  - [ ] Insert into events.event_spine occurs when emission is configured for verification path.
  - [ ] Existing EventSpine behavior preserved where unchanged.

#### Technical Notes

- May require transition_id in SpineEvent or context; document how transition_id is obtained (e.g. from workflow context).

#### Estimate

- Points: 3
- Complexity: Medium

---

## Timeline

| Milestone | Target |
|-----------|--------|
| Schema + trigger (001, 002) | Day 1–2 |
| Worker stub (003) | Day 2–3 |
| Capability gate (004) | Day 3–4 |
| Wire writes (005) | Day 4–5 |

---

## Out of Scope (Sprint 138)

- Ripser/GUDHI multi-filtration (placeholder only).
- CEGAR refinement loop (placeholder only).
- Thermodynamic Governor (placeholder only).
- Partitioned schema / microservices from additional_feedback (future sprint).

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| 138-001 | `alembic/versions/` exists; no existing events.event_spine migration | To verify | New migration |
| 138-002 | No trigger on events.event_spine | To verify | New migration |
| 138-003 | No verification_queue listener in repo | To verify | New worker |
| 138-004 | MCP tool handlers in anomalon_kernel/agents_mcp | EXISTS | Add gate logic |
| 138-005 | event_spine.py writes to sentinel.observations only | EXISTS | Add events.event_spine path |

---

## Dependencies

- PostgreSQL 18 (per CLAUDE.md).
- Alembic (per project).
- Python 3.11+.
