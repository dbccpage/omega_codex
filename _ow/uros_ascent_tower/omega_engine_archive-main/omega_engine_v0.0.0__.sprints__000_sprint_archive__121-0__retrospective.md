# Sprint 121-0 Retrospective: "Debt Collection"

## Sprint Summary

| Metric | Value |
|--------|-------|
| Sprint ID | 121-0 |
| Type | Cleanup |
| Capacity | 13 points (5 stories) |
| Delivered | 13 points (5 stories) |
| Branch | `sprint-121-0` |

## Story Delivery

| Story | Points | Status | Tests |
|-------|--------|--------|-------|
| STORY-121-0-001: BLOB Enforcement Gate | 2 | Done | 8 |
| STORY-121-0-002: Wire EventStore into DevelopmentEngine | 3 | Done | 4 new (29 total) |
| STORY-121-0-003: PostgreSQL EventStore | 5 | Done | 17 |
| STORY-121-0-004: Fix local_ci failures | 2 | Done | 0 new (fixes to existing) |
| STORY-121-0-005: Sprint Prerequisite Script | 1 | Done | 10 |
| **Total** | **13** | **5/5** | **39 new tests** |

## Blackrod Audit Resolution

| Audit ID | Severity | Resolution |
|----------|----------|------------|
| C-001 | CRITICAL | STORY-001: Non-blocking enforcement gate warns when no BLOB commitments detected |
| C-002 | CRITICAL | STORY-002: DevelopmentEngine emits PHASE_START/GATE_PASSED/GATE_FAILED/PHASE_COMPLETE events |
| C-003 | CRITICAL | STORY-003: PgEventStore implements EventStoreProtocol with agents.sprint_events table |
| W-006 | WARNING | STORY-004: Fixed conftest FK ordering, asyncio.run(), diamond_press test assertions |
| W-003 | WARNING | STORY-005: check_sprint_prereqs.py verifies branch, main freshness, clean tree |

## What Went Well

1. **Investigation before coding**: Pre-planning investigation of C-001/C-002/C-003 revealed the real gaps (process enforcement, missing wiring, missing implementation) rather than what the audit summaries suggested.
2. **EventStoreProtocol pattern**: The existing Protocol + InMemoryEventStore made wiring PgEventStore straightforward -- `isinstance(PgEventStore(...), EventStoreProtocol)` passes.
3. **Test isolation**: All 39 new tests use either `tmp_path` or mocked sessions -- zero live DB dependency for new tests.

## What Went Poorly

1. **Mixed stash caused rework**: Sprint-121 and sprint-121-0 work got mixed in a single stash. Popping the stash then selectively restoring non-121-0 files accidentally wiped the 121-0 changes. Required re-applying fixes across sessions.
2. **Cross-sprint commit contamination**: The initial commit on sprint-121-0 included sprint-121/122 engine files (TaskRouter, LocalInference, ContentPressAdapter) that don't belong. This caused import errors when those files were not present. Fixed by editing `__init__.py` to only import existing engines.
3. **EventType enum value mismatch**: PgEventStore test mocks used uppercase `"PHASE_START"` but the actual enum values are lowercase `"phase_start"`. Caught during verification, fixed in this sprint.

## Action Items

| Action | Owner | Target Sprint |
|--------|-------|---------------|
| Enforce one-branch-per-sprint discipline; never mix sprint work in stashes | Process | 122+ |
| Run `check_sprint_prereqs.py` at sprint start as standard practice | Process | 122+ |

## Quality Gate Results

| Gate | Result |
|------|--------|
| Ruff lint | PASS (0 errors on all sprint-121-0 files) |
| pytest | PASS (64 sprint tests, 0 failures) |
| Test count | PASS (39 new tests, target was >= 20) |
| EventStore Protocol | PASS (`isinstance(PgEventStore(...), EventStoreProtocol)` returns True) |
| Migration | Created (121_001_add_sprint_events_table.py) |
