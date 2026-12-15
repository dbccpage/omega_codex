--- yaml
title: sprint_152_quality_gates
file_name: quality_gates.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152/
status: Goo
invariance_level: Tier 14
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152 Quality Gates

**Sprint:** 152
**SAGA:** SAGA-005 Phase 3 (Diamond Hardening)
**Enforcer:** Blackrod

---

## Gate 1: Jester's Latch (Anti-Mockery)

**Function:** `verify_anti_mockery()` in `sovereign_inversion.py`
**Threshold:** 0 violations
**Scope:** All test files under `tests/engines/` touching Tier 0-5

| Check | Criteria | Pass/Fail |
|-------|----------|-----------|
| No `unittest.mock.Mock` in Tier 0-5 tests | Grep for `from unittest.mock import` | PENDING |
| No `MagicMock` in Tier 0-5 tests | Grep for `MagicMock` | PENDING |
| HardenedTensorMock used instead | Import from `anomalon_kernel.testing.bedrock_mocks` | PENDING |

**Enforcement:** HARD gate — blocks merge if violated.

---

## Gate 2: Monkey's Latch (Chaos Invariant)

**Function:** `verify_chaos_invariant()` in `sovereign_inversion.py`
**Threshold:** Every engine test file has at least one `test_homotopy_perturbation_*` function
**Scope:** All test files in `tests/engines/`

| Engine Module | Test File | Homotopy Test Required |
|--------------|-----------|----------------------|
| omega_assignment.py | test_omega_assignment.py | `test_homotopy_perturbation_omega_assignment` |
| crystallization_watchdog.py | test_crystallization_watchdog.py | `test_homotopy_perturbation_crystallization_watchdog` |
| touch_counter.py | test_touch_counter.py | `test_homotopy_perturbation_touch_counter` |
| codegen/code_generator.py | codegen/test_code_generator.py | `test_homotopy_perturbation_code_generator` |
| codegen/safety_gate.py | codegen/test_safety_gate.py | `test_homotopy_perturbation_safety_gate` |
| codegen/ast_templates.py | codegen/test_ast_templates.py | `test_homotopy_perturbation_ast_templates` |
| inference/bayesian.py | inference/test_bayesian.py | `test_homotopy_perturbation_bayesian` |
| inference/adapter.py | inference/test_adapter.py | `test_homotopy_perturbation_adapter` |
| gateway/woland_gateway.py | inference/test_woland_gateway.py | `test_homotopy_perturbation_woland_gateway` |

**Current Exemptions (to be removed by Sprint 152):**
- `test_ast_templates.py` — exempted, will be un-exempted by STORY-152-003
- `test_code_generator.py` — exempted, will be un-exempted by STORY-152-003
- `test_safety_gate.py` — exempted, will be un-exempted by STORY-152-003
- `test_e2e_crystallization.py` — exempted (E2E test, not engine unit test)

**Enforcement:** HARD gate — blocks merge if violated.

---

## Gate 3: Cartographer's Latch (Map-Territory Parity)

**Function:** `verify_map_territory_parity()` in `sovereign_inversion.py`
**Threshold:** Every source file in `anomalon_kernel/engines/` has a test counterpart
**Scope:** All `.py` files in `anomalon_kernel/engines/` (excluding `__init__.py`)

**Enforcement:** HARD gate — blocks merge if violated.

---

## Gate 4: Branch Coverage (Cartographer's Extension)

**Threshold:** >= 80% branch coverage on `anomalon_kernel/`
**Tools:** pytest-cov with `--cov-branch`
**Scope:** `anomalon_kernel/` package

| CI System | Command | Current | Target |
|-----------|---------|---------|--------|
| GitHub Actions | `--cov=anomalon_kernel --cov-branch --cov-fail-under=80` | 30% line, no branch | 80% branch |
| Local CI | `--cov=anomalon_kernel --cov-branch --cov-fail-under=80` | 30% line | 80% branch |

**Enforcement:** HARD gate — CI fails if coverage drops below 80%.

---

## Gate 5: Chaos Invariant Report

**Threshold:** All engines scored; no UNSTABLE engines
**Scope:** All engine modules in `anomalon_kernel/engines/`

| Classification | Score Range | Action |
|---------------|------------|--------|
| STABLE | >= 0.9 | Pass |
| MARGINAL | 0.7 - 0.9 | Warning (accept for Sprint 152) |
| UNSTABLE | < 0.7 | FAIL — engine must be stabilized |

**Enforcement:** SOFT gate for Sprint 152 (informational). Becomes HARD in Sprint 153.

---

## Gate 6: Standard Quality

| Check | Threshold | Tool |
|-------|-----------|------|
| Ruff lint | 0 errors | `ruff check anomalon_kernel/` |
| Mypy type check | 0 errors | `mypy anomalon_kernel/` |
| All tests pass | 100% | `pytest` |
| No bare excepts | 0 violations | ruff (BLE001 exemptions documented) |
| No print() in production | 0 violations | ruff (T201) |

**Enforcement:** HARD gate — blocks merge.

---

## Verification Sequence

```
1. ruff check anomalon_kernel/ tests/            # Lint
2. mypy anomalon_kernel/                          # Type check
3. pytest tests/ --cov=anomalon_kernel --cov-branch --cov-fail-under=80  # Tests + coverage
4. python -m anomalon_kernel.engines.chaos_report # Chaos Invariant Report
5. python anomalon_kernel/.security/sovereign_inversion.py  # All 3 latches
```

All 5 steps must pass for sprint completion.
