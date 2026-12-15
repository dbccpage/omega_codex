--- yaml
title: sprint_152_code_audit
file_name: code_audit.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152/0_planning_documents/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152 Code Audit — Pre-Sprint Discovery

**Date:** 2026-02-13
**Sprint:** 152
**Auditor:** Claude Code (Agent Mode)

---

## Engine Inventory

### Top-Level Engines (anomalon_kernel/engines/)

| File | Status | Has Tests | Has Homotopy Test |
|------|--------|-----------|-------------------|
| omega_assignment.py | Mature | Yes (test_omega_assignment.py) | **NO** |
| crystallization_watchdog.py | Goo | Yes (test_crystallization_watchdog.py) | **NO** |
| touch_counter.py | Unknown | Yes (test_touch_counter.py) | **NO** |

### Codegen Engines (anomalon_kernel/engines/codegen/)

| File | Status | Has Tests | Has Homotopy Test | Monkey Exempt |
|------|--------|-----------|-------------------|--------------|
| code_generator.py | Unknown | Yes | **NO** | YES |
| safety_gate.py | Unknown | Yes | **NO** | YES |
| ast_templates.py | Unknown | Yes | **NO** | YES |

### Inference Engines (anomalon_kernel/engines/inference/)

| File | Status | Has Tests | Has Homotopy Test |
|------|--------|-----------|-------------------|
| bayesian.py | Unknown | Yes (test_bayesian.py) | **NO** |
| adapter.py | Unknown | Yes (test_adapter.py) | **NO** |

### Gateway Engines (anomalon_kernel/engines/gateway/)

| File | Status | Has Tests | Has Homotopy Test |
|------|--------|-----------|-------------------|
| woland_gateway.py | Unknown | Yes (test_woland_gateway.py in inference/) | **NO** |

### Education Engines (anomalon_kernel/engines/education/)

| File | Status | Has Tests | Has Homotopy Test |
|------|--------|-----------|-------------------|
| lesson_factory.py | Unknown | Unknown | **NO** |
| lesson_compiler.py | Unknown | Unknown | **NO** |
| lesson_pipeline.py | Unknown | Unknown | **NO** |

**Note:** Education engines are complex pipeline components. Homotopy perturbation tests for education engines may be deferred to Sprint 153 if scope exceeds capacity.

---

## Testing Infrastructure State

| Component | Exists | Location |
|-----------|--------|----------|
| anomalon_kernel/testing/ | **NO** | To be created (STORY-152-001) |
| HardenedTensorMock | **NO** | To be created in bedrock_mocks.py |
| test_diamond_standards.md (spec) | YES | anomalon_kernel/.rules/ |
| sovereign_inversion.py (latches) | YES | anomalon_kernel/.security/ |

---

## CI Coverage State

| Metric | Current | Target |
|--------|---------|--------|
| Coverage source (GH Actions) | backend, mcp_servers | + anomalon_kernel |
| Coverage source (local CI) | backend, anomalon_kernel | same |
| Threshold | 30% line | 80% branch |
| Branch coverage | Not enforced | Enforced |

---

## Sovereign Inversion Latch State

| Latch | Function | Current Status |
|-------|----------|----------------|
| Jester (Anti-Mockery) | verify_anti_mockery() | Implemented; no HardenedTensorMock exists yet |
| Monkey (Chaos Invariant) | verify_chaos_invariant() | Implemented; no homotopy tests exist yet |
| Cartographer (Map-Territory) | verify_map_territory_parity() | Implemented; parity mostly met |

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|----------------|--------|--------|
| STORY-152-001 | `Test-Path anomalon_kernel/testing/bedrock_mocks.py` | NOT FOUND | Estimate as planned (5 pts) |
| STORY-152-002 | `rg test_homotopy_perturbation tests/engines/*.py` | 0 matches | Estimate as planned (5 pts) |
| STORY-152-003 | `rg test_homotopy_perturbation tests/engines/codegen/` | 0 matches | Estimate as planned (3 pts) |
| STORY-152-004 | `rg test_homotopy_perturbation tests/engines/inference/` | 0 matches | Estimate as planned (5 pts) |
| STORY-152-005 | `rg cov-fail-under .github/workflows/ci.yml` | 30 (line only) | Estimate as planned (3 pts) |
| STORY-152-006 | `Test-Path anomalon_kernel/engines/chaos_report.py` | NOT FOUND | Estimate as planned (5 pts) |

**Conclusion:** No pre-existing work found. All stories are fresh implementation. Total: 26 points.
