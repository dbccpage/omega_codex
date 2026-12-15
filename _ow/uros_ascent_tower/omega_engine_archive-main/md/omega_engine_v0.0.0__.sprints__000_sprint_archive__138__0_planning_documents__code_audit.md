# Sprint 138 Code Audit

**Date:** 2026-02-10  
**Scope:** Sovereign Sentinel (Event Spine) initial implementation.

## Current State

| Component | Location | Finding |
|-----------|----------|---------|
| EventSpine class | `anomalon_kernel/agents_mcp/event_spine.py` | Dual-write to sentinel.observations + JSONL. No events.event_spine. |
| DB write | Same file, `_write_db()` | Inserts into sentinel.observations only. |
| Alembic | `alembic/versions/` (repo root) | 001_baseline, 002_add_last_seen_date. No events schema. |
| MCP tool entry | `anomalon_kernel/agents_mcp/handlers/`, server tool routing | FileSystem/Network tools need identification for capability gate. |
| Tests | `tests/test_event_spine.py` | SpineEvent, JSONL, dual-write; no events.event_spine or verification. |

## Implications

- **STORY-138-001/002:** New migration(s) under `alembic/versions/`; no existing events.event_spine to alter.
- **STORY-138-003:** New worker module; no existing verification_queue listener.
- **STORY-138-004:** Add gate in MCP layer; need to resolve where transition_id/context comes from (workflow or request).
- **STORY-138-005:** Extend EventSpine or add code path to insert into events.event_spine; preserve existing sentinel.observations behavior or document intentional change.

## Reuse

- `event_spine.py` pattern (fire-and-forget, dual-write) can be extended for events.event_spine insert.
- Existing tests in `test_event_spine.py` and handler tests that mock `get_event_spine()` are reference for new tests.
