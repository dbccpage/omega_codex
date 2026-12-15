# Sprint 123 Kickoff: "Clean Slate"

**Date:** 2026-02-07
**Branch:** `sprint-123`
**Points:** 22 (O1: 14, O2: 8)

## Sprint Goal

Resolve all HIGH-priority carry-over debt from Sprints 121, 122, and 122-0: fix broken tests, commit orphaned code, guard numpy imports, register missing engines, and add subagent post-merge lint automation.

## Objectives

- **O1: Code Hygiene (14 pts)** -- Fix tests, commit orphaned files, register engines, numpy guards, resolve uow.py
- **O2: Process Enforcement (8 pts)** -- Post-merge lint step, PPT ceremony compliance proof

## Team

- **Executor:** Claude Code (Opus 4)
- **Reviewer:** ooutwire

## Risks

1. Orphaned files may have drifted from test expectations
2. numpy guard pattern must not break existing tests
3. Task router heuristic thresholds need careful alignment with tests

## Definition of Done

- All 12 failing tests green
- Orphaned engine files committed and registered
- numpy imports guarded in 5 engine files
- post-merge lint subcommand in local_ci.py with 4+ tests
- Full PPT ceremony artifacts present
- `python scripts/local_ci.py` green
