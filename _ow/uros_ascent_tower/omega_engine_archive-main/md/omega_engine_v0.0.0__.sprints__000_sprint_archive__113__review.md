# Sprint 113 Review: "Layer 0 Complete"

**Date:** 2026-02-06
**Reviewer:** Blackrod (code-review)
**Status:** APPROVED WITH FIXES (5 findings, 3 critical, 1 important, 1 minor)

---

## Review Context

- **Files reviewed:** `sprint_113_plan.md`, `kickoff.md`, `quality_gates.md`
- **Cross-referenced:** Epic Education System (75 stories), Sprint 110 plan, migration 070, `cartographer_validate.py`, `server.py` tool registration patterns, `handlers/__init__.py`, skill directory structure
- **Purpose:** 4 remaining L0 stories (16 pts) to close Layer 0

---

## Review Findings

### Critical (must fix before execution)

**1. Crystallizer ON CONFLICT will fail -- pattern_hash is not UNIQUE**

`sprint_113_plan.md:106` -- L0-006 design says:
> INSERT with `ON CONFLICT (pattern_hash)` to UPDATE occurrence_count + last_seen

But migration 070 creates `pattern_hash` as a regular column with a **non-unique index**:
```python
sa.Column("pattern_hash", sa.String(64), nullable=False)
op.create_index("ix_crystallizer_memory_pattern_hash", ...)  # NOT unique=True
```

PostgreSQL `ON CONFLICT (column)` requires a UNIQUE constraint or unique index. This will fail at runtime.

**Fix:** Add a new migration (071) to drop the existing index and recreate it as unique:
```python
op.drop_index("ix_crystallizer_memory_pattern_hash", ...)
op.create_index("ix_crystallizer_memory_pattern_hash", ..., unique=True)
```

Update plan: "No new migrations" is incorrect -- L0-006 requires a migration for the unique index. Update Schema Note and quality gates accordingly.

---

**2. Cartographer import path will fail -- `scripts/` is not a Python package**

`sprint_113_plan.md:58` -- L0-002 design says:
> Reuse existing `validate_blob_integrity()` from `scripts/cartographer_validate.py` -- import, don't rewrite

But `scripts/__init__.py` does not exist. No MCP handler imports from `scripts/`. Direct import will fail.

**Fix options (choose one):**
- **A (recommended):** Copy the core validation functions (`validate_l1`, `validate_l2`, `validate_l3`, `validate_blob_integrity`, `CongruenceResult`, `CongruenceFailure`) into `mcp_servers/agents_mcp/handlers/cartographer_handlers.py`. The script at `scripts/cartographer_validate.py` becomes a CLI wrapper that imports from the handler. This follows the pattern where business logic lives in `mcp_servers/` and scripts are thin CLI wrappers.
- **B:** Create `scripts/__init__.py` and use `sys.path` manipulation. Fragile, not recommended.

Update plan to reflect the chosen approach. If option A, update the "Modified Files" section to include `scripts/cartographer_validate.py` as it becomes a thin CLI wrapper.

---

**3. File count header mismatch**

`sprint_113_plan.md:264` -- Says "New Files (8)" but the table lists 10 files.

**Fix:** Change header to `### New Files (10)`.

---

### Important (should fix)

**4. Crystallizer module vs handler separation unclear**

`sprint_113_plan.md:93-100` -- The plan creates `crystallizer.py` as a standalone module but lists `handlers/__init__.py` as importing crystallizer handlers. The existing pattern in this codebase is:

- **Utility modules** (like `event_spine.py`, `calibration_store.py`): imported directly in `server.py`
- **Handler modules** (like `agent_handlers.py`, `sentinel_handlers.py`): contain `handle_*()` functions, imported via `handlers/__init__.py`

The plan mixes these. `crystallizer.py` contains business logic (scan, detect, crystallize). MCP tool handlers should be separate.

**Fix:** Create both:
- `mcp_servers/agents_mcp/crystallizer.py` -- Business logic (Crystallizer class)
- `mcp_servers/agents_mcp/handlers/crystallizer_handlers.py` -- `handle_run_crystallizer_scan()`, `handle_get_crystallized_constants()` that call into the Crystallizer class

Update `handlers/__init__.py` to import from `crystallizer_handlers.py`, not from `crystallizer.py` directly. This matches the event_spine.py + sentinel_handlers.py pattern.

New file count becomes 11 (add `crystallizer_handlers.py`).

---

### Minor (suggestion)

**5. SKILL.md naming inconsistency should be documented in L0-008**

Both `.anomalon/skills/` and `.claude/skills/` have 4 skills using lowercase `skill.md` (cartographer, database-config, education-engine, commands-reference) while ~100 use uppercase `SKILL.md`. The parity report should detect and report this naming inconsistency as a category.

**Suggestion:** Add an acceptance criterion to L0-008:
> Report detects skill file naming inconsistency (SKILL.md vs skill.md)

---

## Sprint Goal/Scope Alignment Check

| Criteria | Status |
|----------|--------|
| Sprint goal uses measurable language | PASS -- "Complete all remaining Layer 0 stories" (4 specific) |
| Aggregate story scope matches goal | PASS -- 4 stories = 4 remaining L0 stories |
| Items outside story scope noted | PASS -- no out-of-scope claims |
| Quality gates achievable by stories | PASS (after fixes) |
| Points within capacity | PASS -- 16 pts (cap: 20) |

---

## Test Quality Gate (Soviet Inspector)

| Story | Test Requirements Section | Test File Path | Assertion Quality | Verdict |
|-------|--------------------------|----------------|-------------------|---------|
| L0-002 | Present | `tests/test_cartographer_mcp.py` | Exact scores, SQL injection, Event Spine mock | PASS |
| L0-006 | Present | `tests/test_crystallizer.py` | Exact counts, boundary (4 vs 5), hash determinism, upsert | PASS |
| L0-005 | Present | `tests/test_eff_baseline.py` | Range validation (1-10), missing agents, malformed YAML | PASS |
| L0-008 | Present | `tests/test_skills_parity.py` | Exact category counts, diverged detection, JSON structure | PASS |

All 4 stories have proper test requirements with specific assertion quality criteria. No tautological assertions planned.

---

## Pre-Sprint Discovery Checklist Validation

The discovery checklist correctly identifies:
- L0-002: existing `cartographer_validate.py` (387 lines, 32 tests) -- wrap, don't rewrite
- L0-006: existing `crystallizer_memory` table (migration 070) -- but needs unique index fix
- L0-005: no existing code -- new implementation
- L0-008: existing `validate_manifests.py` (153 lines) -- reuse logic

---

## Summary

| Severity | Count | Items |
|----------|-------|-------|
| Critical | 3 | ON CONFLICT unique index, import path, file count |
| Important | 1 | Handler/utility separation |
| Suggestion | 1 | Naming inconsistency in L0-008 |

**Verdict:** APPROVED WITH FIXES -- Apply critical and important fixes to `sprint_113_plan.md` before execution.

---

*Review complete.*
*-- Blackrod*
