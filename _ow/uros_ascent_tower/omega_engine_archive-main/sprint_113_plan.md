# Sprint 113: "Layer 0 Complete" -- Remaining Verification & Conscience Stories

**Start Date:** 2026-02-06
**Theme:** Complete Layer 0 (Cartographer Congruence, EFF Baseline, Crystallizer, Skills Parity)
**Status:** PLANNING
**Type:** Infrastructure + Backend (Medium-Risk)
**Points:** 16 (cap: 20)

---

## Sprint Goal

> Complete all remaining Layer 0 stories: wire Cartographer congruence into MCP tools, establish EFF manual baselines for all agents, implement the Crystallizer pattern-detection agent, and build the skills parity report.

**Context:** Sprint 110 delivered 4 of 8 Layer 0 stories (Event Spine, Sentinel Threshold, Calibration Store, Dashboard CLI). Sprint 113 delivers the remaining 4 stories to close out Layer 0 entirely, unblocking Layer 1 (Agent-Pipeline Integration) which depends on L0-002 (Cartographer) and Layer 10 which depends on L0-005 (EFF).

---

## Carryover / Prior Work

Sprint 110 delivered L0-001 (Event Spine), L0-003 (Sentinel Threshold), L0-004 (Calibration Store), L0-007 (Dashboard CLI) -- 20 points, all verified. Sprint 111 consolidated the GitHub skill. Sprint 112 wired Agent Teams Integration. The crystallizer_memory table exists (migration 070). The `cartographer_validate.py` script implements L1/L2/L3 congruence validation. The `validate_manifests.py` script validates skill manifests.

---

## Sprint Backlog

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| L0-002 | 5 | P0 | **Cartographer Congruence MCP Tool** -- Wire `cartographer_validate.py` into MCP as `validate_blob_congruence` tool |
| L0-006 | 5 | P0 | **Crystallizer v1** -- Pattern scanner for `sentinel.execution_logs`, writes to `crystallizer_memory` |
| L0-005 | 3 | P1 | **EFF Manual Baseline** -- Utility scores (1-10) for all agents, YAML + summary file, validation script |
| L0-008 | 3 | P1 | **Skills Parity Report** -- Compare `.anomalon/skills/` vs `.claude/skills/`, detect drift, produce report |

**Total: 16 points**

---

## Stories

### L0-002: Cartographer Congruence MCP Tool (5 pts, P0)

Wire the existing `cartographer_validate.py` congruence logic into an MCP tool so agents can invoke congruence validation programmatically. The validation script already implements L1 (file existence), L2 (schema validity), and L3 (DB row verification) with SQL injection protection via allowlist. This story wraps it as an MCP tool and adds Event Spine integration.

**As a** pipeline agent
**I want** to invoke congruence validation via MCP
**So that** BLOB-2 claims can be verified programmatically during pipeline execution

**New Files:**
- `mcp_servers/agents_mcp/handlers/cartographer_handlers.py` -- `handle_validate_blob_congruence()` handler wrapping `validate_blob_integrity()`
- `tests/test_cartographer_mcp.py` -- 8 unit tests

**Modified Files:**
- `mcp_servers/agents_mcp/handlers/__init__.py` -- Import + `__all__` entry for cartographer handler
- `mcp_servers/agents_mcp/server.py` -- Register `validate_blob_congruence` in TOOL_HANDLERS
- `mcp_servers/agents_mcp/tool_definitions.py` -- Tool schema definition for `validate_blob_congruence`

**Key Design Decisions:**
- Move core validation logic (`CongruenceResult`, `CongruenceFailure`, `validate_l1`, `validate_l2`, `validate_l3`, `validate_blob_integrity`) from `scripts/cartographer_validate.py` into `mcp_servers/agents_mcp/handlers/cartographer_handlers.py`. The script becomes a thin CLI wrapper importing from the handler. This is necessary because `scripts/` is not a Python package (`__init__.py` does not exist) and no MCP code imports from `scripts/`.
- Tool accepts `blob_data` dict with `outputs_produced` and optional `db_claims`
- Returns congruence score, pass/fail (threshold 0.8), and failure details
- Emits Event Spine events: `congruence_check` with score in details
- DB connection: use existing `get_db_connection()` pattern from sentinel handlers (sync, in executor)

**Acceptance Criteria:**
- [ ] `validate_blob_congruence` tool registered in MCP server
- [ ] Tool accepts `blob_data` with `outputs_produced` (list[str]) and optional `db_claims` (list[dict])
- [ ] Returns `{score: float, passed: bool, l1: {checks, pass}, l2: {checks, pass}, l3: {checks, pass}, failures: [...]}`
- [ ] Threshold: score >= 0.8 is PASS
- [ ] Event Spine event emitted with congruence score
- [ ] SQL injection protection preserved (ALLOWED_TABLES from cartographer_validate.py)
- [ ] 8 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_cartographer_mcp.py`
- [ ] Coverage target: 90%+ of handler code
- [ ] **Assertion quality criteria:**
  - [ ] Exact congruence scores tested (not approximate)
  - [ ] L1/L2/L3 breakdown verified in response
  - [ ] SQL injection rejection tested
  - [ ] Event Spine emission verified (mocked)

---

### L0-006: Crystallizer v1 (5 pts, P0)

Agent that scans `sentinel.execution_logs` for repeated resolution patterns. When topic X resolves to decision Y more than 5 times, writes to `sentinel.crystallizer_memory` (table already exists from migration 070) and proposes a constant. Runs as a scheduled MCP tool invocation.

**As a** system operator
**I want** repeated resolution patterns automatically detected and crystallized
**So that** the system learns from its own decisions and reduces redundant deliberation

**New Files:**
- `mcp_servers/agents_mcp/crystallizer.py` -- `Crystallizer` class: `scan_execution_logs()`, `detect_patterns()`, `crystallize_pattern()`, `get_crystallized_constants()` (business logic, same layer as `event_spine.py`)
- `mcp_servers/agents_mcp/handlers/crystallizer_handlers.py` -- `handle_run_crystallizer_scan()`, `handle_get_crystallized_constants()` (MCP tool handlers that call Crystallizer class)
- `alembic_sdlc/versions/071_crystallizer_unique_hash.py` -- Migration: drop + recreate `ix_crystallizer_memory_pattern_hash` as UNIQUE
- `tests/test_crystallizer.py` -- 10 unit tests

**Modified Files:**
- `mcp_servers/agents_mcp/handlers/__init__.py` -- Import from `crystallizer_handlers.py` + `__all__` entries
- `mcp_servers/agents_mcp/server.py` -- Register `run_crystallizer_scan` and `get_crystallized_constants` in TOOL_HANDLERS
- `mcp_servers/agents_mcp/tool_definitions.py` -- 2 tool schema definitions

**Key Design Decisions:**
- Pattern detection: SHA-256 hash of normalized resolution text (lowercase, stripped whitespace)
- Scan window: last 7 days of `sentinel.execution_logs`
- Crystallization threshold: occurrence_count >= 5 (matches migration comment)
- **Migration required:** The existing `ix_crystallizer_memory_pattern_hash` index is non-unique. PostgreSQL `ON CONFLICT` requires a UNIQUE constraint. Add migration 071 to drop and recreate as unique index.
- New pattern: INSERT with `ON CONFLICT (pattern_hash)` to UPDATE occurrence_count + last_seen
- Crystallized: SET `crystallized_at = NOW()` when count reaches 5
- DB access: sync psycopg in `run_in_executor()` (same pattern as Event Spine)
- Event Spine: emit `crystallizer_scan` event on each run, `pattern_crystallized` when new constant created

**Acceptance Criteria:**
- [ ] `run_crystallizer_scan` MCP tool scans execution_logs for repeated patterns
- [ ] Patterns hashed via SHA-256 of normalized resolution text
- [ ] `ON CONFLICT` upsert: increment count + update last_seen
- [ ] `crystallized_at` set when count >= 5
- [ ] `get_crystallized_constants` returns all crystallized patterns
- [ ] Event Spine events emitted for scan and crystallization
- [ ] 7-day scan window (configurable)
- [ ] 10 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_crystallizer.py`
- [ ] Coverage target: 90%+ of crystallizer code
- [ ] **Assertion quality criteria:**
  - [ ] Exact occurrence counts tested
  - [ ] Crystallization threshold (5) boundary tested (4 = not crystallized, 5 = crystallized)
  - [ ] Pattern hash determinism verified
  - [ ] Upsert behavior tested (same pattern increments, different pattern creates new)
  - [ ] No tautological assertions

---

### L0-005: EFF Manual Baseline (3 pts, P1)

Create a utility scoring file for all agents with a 1-10 utility score. The EFF (Education Fitness Function) manual baseline provides a human-assigned starting point for agent effectiveness. Stored as YAML with a summary manifest and a validation script.

**As a** system operator
**I want** baseline utility scores for all agents
**So that** EFF calculations have a starting point and underperforming agents can be identified

**New Files:**
- `.anomalon/eff/baseline.yaml` -- Per-agent utility scores (1-10) with categories: utility, reliability, cost_efficiency
- `.anomalon/eff/README.md` -- EFF baseline documentation
- `scripts/validate_eff_baseline.py` -- Validates baseline.yaml: schema check, score ranges, all agents present
- `tests/test_eff_baseline.py` -- 6 unit tests

**Key Design Decisions:**
- YAML format (not markdown) for machine-readability
- Three scoring dimensions: utility (1-10), reliability (1-10), cost_efficiency (1-10)
- Composite score: weighted average (utility: 0.5, reliability: 0.3, cost_efficiency: 0.2)
- Initial scores: conservative defaults (5-7 range) -- will be calibrated from BLOB data
- Agent list: query from DB or enumerate from `.anomalon/agents/` directory
- Validation: all agents in `.anomalon/agents/` must have an entry in baseline.yaml

**Acceptance Criteria:**
- [ ] `.anomalon/eff/baseline.yaml` contains entries for all agents in `.anomalon/agents/`
- [ ] Each entry has: agent_code, utility (1-10), reliability (1-10), cost_efficiency (1-10)
- [ ] Composite score formula documented
- [ ] `validate_eff_baseline.py` validates schema, ranges, and agent coverage
- [ ] Validation script exits 0 on valid, 1 on invalid
- [ ] 6 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_eff_baseline.py`
- [ ] Coverage target: 90%+ of validation script
- [ ] **Assertion quality criteria:**
  - [ ] Exact score range validation (1-10 inclusive, reject 0 and 11)
  - [ ] Missing agent detection tested
  - [ ] Malformed YAML handling tested
  - [ ] Composite score calculation verified with known inputs
  - [ ] No tautological assertions

---

### L0-008: Skills Parity Report (3 pts, P1)

Script to compare `.anomalon/skills/` (canonical MCP skills) vs `.claude/skills/` (Claude Code slash-command skills), detect drift, validate manifests, and produce a parity report. Builds on existing `validate_manifests.py`.

**As a** system maintainer
**I want** a parity report showing drift between skill stores
**So that** I can identify missing, orphaned, or divergent skills across the two directories

**New Files:**
- `scripts/skills_parity_report.py` -- Main script: directory comparison, drift detection, report generation
- `tests/test_skills_parity.py` -- 8 unit tests

**Key Design Decisions:**
- Compare by skill name (directory name): present in both, anomalon-only, claude-only
- For skills present in both: check if SKILL.md content differs (hash comparison)
- Manifest validation: reuse `validate_manifests.py` logic (import, don't rewrite)
- Output: markdown report to stdout (default) or `--output report.md`
- `--json` flag for machine-readable output
- Categories: matched (identical), diverged (both exist but differ), anomalon-only, claude-only

**Acceptance Criteria:**
- [ ] Script compares `.anomalon/skills/` vs `.claude/skills/` directories
- [ ] Report categories: matched, diverged, anomalon-only, claude-only
- [ ] Diverged skills show file hash difference
- [ ] Manifest validation integrated (reuses validate_manifests.py)
- [ ] `--json` flag produces machine-readable output
- [ ] `--output PATH` writes report to file
- [ ] Exit code: 0 if no drift, 1 if drift detected
- [ ] 8 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_skills_parity.py`
- [ ] Coverage target: 90%+ of report script
- [ ] **Assertion quality criteria:**
  - [ ] Exact category counts tested (not >= 1)
  - [ ] Diverged skill detection tested with known-different content
  - [ ] Empty directory handling tested
  - [ ] JSON output structure validated
  - [ ] No tautological assertions

---

## Execution Order

```
PARALLEL BATCH 1 (no dependencies):
  L0-005 (EFF Baseline) -- standalone YAML + validation
  L0-008 (Skills Parity Report) -- standalone script

BATCH 2 (depends on L0-001 Event Spine from Sprint 110):
  L0-002 (Cartographer Congruence MCP) -- wraps existing script + Event Spine
  L0-006 (Crystallizer v1) -- scans execution_logs + Event Spine
```

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| L0-002 | `scripts/cartographer_validate.py` exists | EXISTS (387 lines) | Wrap as MCP tool, don't rewrite |
| L0-002 | `tests/test_cartographer_validate.py` exists | EXISTS (334 lines, 32 tests) | New tests for MCP handler only |
| L0-006 | `sentinel.crystallizer_memory` table | EXISTS (migration 070) | No migration needed |
| L0-006 | Crystallizer agent definition | NOT FOUND | Not needed -- Crystallizer is a tool, not a pipeline agent |
| L0-005 | `.anomalon/eff/` directory | NOT FOUND | Create during execution |
| L0-005 | Any EFF-related code | NOT FOUND | New implementation |
| L0-008 | `scripts/validate_manifests.py` | EXISTS (153 lines) | Reuse manifest validation logic |
| L0-008 | `scripts/find_missing_skills.py` | EXISTS | Reference for comparison patterns |
| L0-008 | Parity report script | NOT FOUND | New implementation |

---

## Risk Assessment

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Cartographer import path issues (scripts/ → mcp_servers/) | Medium | Use relative import or add scripts/ to sys.path; test import in CI |
| Crystallizer pattern detection too noisy | Medium | Normalize resolution text aggressively; require minimum text length |
| EFF baseline scores subjective | Low | Start with conservative defaults (5-7); recalibrate from BLOB data |
| Skills directory structures differ between stores | Low | Compare by directory name, not internal structure |
| Crystallizer DB connection in executor thread | Low | Same pattern proven in Event Spine (L0-001) |

---

## File Summary

### New Files (12)

| File | Story | Purpose |
|------|-------|---------|
| `mcp_servers/agents_mcp/handlers/cartographer_handlers.py` | L0-002 | MCP handler wrapping congruence validation |
| `mcp_servers/agents_mcp/crystallizer.py` | L0-006 | Pattern scanner + crystallization logic |
| `mcp_servers/agents_mcp/handlers/crystallizer_handlers.py` | L0-006 | MCP tool handlers for crystallizer |
| `alembic_sdlc/versions/071_crystallizer_unique_hash.py` | L0-006 | Migration: make pattern_hash index UNIQUE for ON CONFLICT |
| `.anomalon/eff/baseline.yaml` | L0-005 | Per-agent utility scores |
| `.anomalon/eff/README.md` | L0-005 | EFF baseline documentation |
| `scripts/validate_eff_baseline.py` | L0-005 | Baseline validation script |
| `scripts/skills_parity_report.py` | L0-008 | Parity comparison script |
| `tests/test_cartographer_mcp.py` | L0-002 | Cartographer MCP handler tests (8) |
| `tests/test_crystallizer.py` | L0-006 | Crystallizer unit tests (10) |
| `tests/test_eff_baseline.py` | L0-005 | EFF baseline tests (6) |
| `tests/test_skills_parity.py` | L0-008 | Skills parity tests (8) |

### Modified Files (4)

| File | Story | Change |
|------|-------|--------|
| `mcp_servers/agents_mcp/handlers/__init__.py` | L0-002, L0-006 | Import + __all__ entries for new handlers |
| `mcp_servers/agents_mcp/server.py` | L0-002, L0-006 | Register 3 tools in TOOL_HANDLERS |
| `mcp_servers/agents_mcp/tool_definitions.py` | L0-002, L0-006 | 3 Tool schema definitions |
| `scripts/cartographer_validate.py` | L0-002 | Refactor to thin CLI wrapper importing from cartographer_handlers.py |

### Runtime Directories (created automatically, gitignored)

- `.anomalon/eff/` -- EFF baseline data (committed, not gitignored)

---

## Schema Note

- `sentinel.crystallizer_memory` table already exists (migration 070)
- **1 new migration required:** `071_crystallizer_unique_hash.py` -- drop non-unique index `ix_crystallizer_memory_pattern_hash` and recreate as UNIQUE (required for `ON CONFLICT` upsert in L0-006)
- Observation types for Event Spine: `congruence_check`, `crystallizer_scan`, `pattern_crystallized` -- all valid in sentinel schema

---

## Verification Plan

| Check | Command | Expected |
|-------|---------|----------|
| Ruff lint | `ruff check mcp_servers/ scripts/ tests/` | 0 errors |
| pytest (sprint) | `pytest tests/test_cartographer_mcp.py tests/test_crystallizer.py tests/test_eff_baseline.py tests/test_skills_parity.py -k "not integration"` | 32/32 passed |
| Total new tests | -- | 32 |
| Migration | `py -3.12 -m alembic -c alembic_sdlc.ini upgrade head` | 071 applied |
| EFF validation | `python scripts/validate_eff_baseline.py` | Exit 0 |
| Skills parity | `python scripts/skills_parity_report.py --json` | Valid JSON output |
