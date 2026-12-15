# Sprint 138 Kickoff

**Date:** 2026-02-10  
**Goal:** Deploy the minimum viable Sovereign Sentinel (Event Spine): invariant schema, admit-with-hold trigger, stub verification worker, and capability escrow for privileged MCP tools.

---

## What We're Building

- **Sovereign Sentinel Phase 0:** A verification pipeline around the Event Spine so that high-privilege MCP tools (FileSystem, Network) only run when the current event/transition is in `verified` state.
- **Flow:** Insert → `events.event_spine` → trigger sets `tentative` + pg_notify → sidecar worker (stub) sets `verified` → MCP tools check status before execution (fail-closed).

## Key Deliverables

1. **Schema:** `events` schema + `event_spine` table with verification columns (Alembic migration).
2. **Trigger:** `admit_with_hold` BEFORE INSERT on `events.event_spine`.
3. **Worker:** Python listener on `verification_queue` that updates rows to `verified` (stub; no TDA/CEGAR yet).
4. **Capability gate:** FileSystem and Network tools abort if verification status ≠ verified.
5. **Wiring:** Event spine writes into `events.event_spine` so the pipeline is end-to-end.

## Team Assignments

- Schema/trigger: backend + Alembic (STORY-138-001, 138-002).
- Worker: backend sidecar (STORY-138-003).
- Capability gate: anomalon_kernel/agents_mcp (STORY-138-004).
- Wiring: event_spine + tests (STORY-138-005).

## Definition of Done

- [ ] All acceptance criteria for STORY-138-001 through 138-005 met.
- [ ] Ruff and mypy clean on touched files.
- [ ] New/updated tests pass; no regression in existing EventSpine tests.
- [ ] Quality gates in `quality_gates.md` passed.
- [ ] No print(); structured logging only.

## Branch

- Create `sprint-138` from `main` for execution (per one-branch-per-sprint rule).
