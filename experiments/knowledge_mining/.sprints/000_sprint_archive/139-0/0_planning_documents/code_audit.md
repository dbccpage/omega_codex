# Sprint 139-0 Code Audit

**Sprint:** 139-0 (Cleanup)  
**Date:** 2026-02-11  
**Purpose:** Pre-sprint discovery for lint/mypy/pip-audit scope.

## Scope

139-0 fixes repo-wide ruff, mypy, and adds pip-audit baseline. No new modules; only edits to files that currently fail.

## Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| STORY-139-0-001 | ruff check . / local_ci lint | 84 errors (63 fixable) | Fix all; verify ruff check . |
| STORY-139-0-002 | mypy (project config) | 26 errors in 15 files | Fix each file; stubs/ignore where justified |
| STORY-139-0-003 | pip-audit | Not run in prior env | Add to CI or runbook; run and triage |

Affected areas: Ruff repo-wide; Mypy 15 files (Sprint 139: strict_float_canonicalizer.py msgpack import-untyped); pip-audit no existing step. No pre-complete stories; remediation only.
