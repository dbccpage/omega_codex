--- yaml
title: sprint_152_plan
file_name: sprint_152_plan.md
file_location: ~/anomalon/anomalon_kernel/.sprints/152/
status: Goo
invariance_level: Tier 15
logic_system: Subobject Classifier (Omega)
substrate: Markdown
schema_version: S=142
---

# Sprint 152 Plan — Hardened Testing (Diamond Press)

**Sprint Goal:** Implement the test infrastructure that enforces Diamond Hardening: HardenedTensorMock for Tier 0-5, Homotopy Perturbation Tests for all engine implementations, 80% branch coverage in CI, and per-engine Chaos Invariant stability report.

**SAGA:** SAGA-005 Phase 3 (Diamond Hardening)
**Capacity:** 26 points
**Branch:** sprint-152
**Crystallization Target:** 0.80+

---

## Pre-Planning Gates

### CrystallizationWatchdog Scan

- **Result:** CrystallizationWatchdog requires DB connection for EventSpine scan. No candidates found offline.
- **Action:** No crystallization stories to add.

### OmegaAssigner Truth Check

| Lambda ID | Omega Value | Confidence | Notes |
|-----------|------------|------------|-------|
| Lambda_161 | UNKNOWN | 0.0 | First-time work (Sprint Planning) |
| Lambda_046 | UNKNOWN | 0.0 | First-time work (Sprint Execution) |
| Lambda_129 | UNKNOWN | 0.0 | First-time work (Sprint Review) |
| Lambda_170 | UNKNOWN | 0.0 | First-time work (Sprint Retrospective) |

- **Result:** All Lambda IDs return UNKNOWN — expected for first-time work. No stories BLOCKED.

---

## Stories

### [STORY-152-001] Create HardenedTensorMock Test Double

**As a** kernel test author
**I want** a HardenedTensorMock that replaces unittest.mock for Tier 0-5 tests
**So that** Jester's Latch passes and bedrock-tier tests use domain-aware mocks instead of generic stubs

#### Acceptance Criteria
- [ ] `anomalon_kernel/testing/__init__.py` created
- [ ] `anomalon_kernel/testing/bedrock_mocks.py` created with `HardenedTensorMock` class
- [ ] HardenedTensorMock supports `shape`, `pit_ms` (perturbation injection time) parameters
- [ ] HardenedTensorMock implements `perturb(delta)` for homotopy perturbation injection
- [ ] HardenedTensorMock implements `snapshot()` returning frozen state for assertion
- [ ] HardenedTensorMock is frozen (immutable after construction, mutations return new instances)
- [ ] Jester's Latch in sovereign_inversion.py recognizes HardenedTensorMock as acceptable

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/kernel/testing/test_bedrock_mocks.py
- [ ] Coverage target: 95%+
- [ ] **Assertion quality criteria:**
  - [ ] Shape and pit_ms validated on construction
  - [ ] Perturbation returns new instance (immutability tested)
  - [ ] Snapshot captures exact state (equality assertion)
  - [ ] No tautological assertions

#### Technical Notes
- Follow `test_diamond_standards.md` specification
- Must work without any database or external dependencies
- Used by all subsequent homotopy perturbation tests
- Frozen dataclass or Pydantic `frozen=True` model

#### Estimate
- Points: 5
- Complexity: Medium

---

### [STORY-152-002] Homotopy Perturbation Tests for Top-Level Engines

**As a** quality enforcer
**I want** homotopy perturbation tests for omega_assignment, crystallization_watchdog, and touch_counter
**So that** Monkey's Latch passes for all top-level engine tests

#### Acceptance Criteria
- [ ] `test_homotopy_perturbation_omega_assignment` function in `tests/engines/test_omega_assignment.py`
- [ ] `test_homotopy_perturbation_crystallization_watchdog` function in `tests/engines/test_crystallization_watchdog.py`
- [ ] `test_homotopy_perturbation_touch_counter` function in `tests/engines/test_touch_counter.py`
- [ ] Each test uses HardenedTensorMock (not unittest.mock) for Tier 0-5 inputs
- [ ] Each test injects a small perturbation (delta) and verifies output stability
- [ ] Each test captures a Chaos Invariant score (perturbation_delta / output_delta)

#### Test Requirements
- [ ] Test type: unit/integration
- [ ] Test file: tests/engines/test_omega_assignment.py, test_crystallization_watchdog.py, test_touch_counter.py
- [ ] Coverage target: 80%+ branch
- [ ] **Assertion quality criteria:**
  - [ ] Exact stability scores compared (not `>= 0`)
  - [ ] Perturbation direction verified (positive delta -> predictable output shift)
  - [ ] Edge cases: zero perturbation, max perturbation, negative perturbation

#### Technical Notes
- Monkey's Latch checks for `test_homotopy_perturbation_` prefix specifically
- Use `HardenedTensorMock.perturb(delta)` to inject perturbations
- Record chaos invariant scores for the final report

#### Estimate
- Points: 5
- Complexity: High

---

### [STORY-152-003] Homotopy Perturbation Tests for Codegen Engines

**As a** quality enforcer
**I want** homotopy perturbation tests for code_generator, safety_gate, and ast_templates
**So that** Monkey's Latch passes for codegen engine tests

#### Acceptance Criteria
- [ ] `test_homotopy_perturbation_code_generator` in tests/engines/codegen/test_code_generator.py
- [ ] `test_homotopy_perturbation_safety_gate` in tests/engines/codegen/test_safety_gate.py
- [ ] `test_homotopy_perturbation_ast_templates` in tests/engines/codegen/test_ast_templates.py
- [ ] Each test uses HardenedTensorMock for domain-value inputs
- [ ] Each test captures Chaos Invariant score

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/engines/codegen/test_code_generator.py, test_safety_gate.py, test_ast_templates.py
- [ ] Coverage target: 80%+ branch
- [ ] **Assertion quality criteria:**
  - [ ] AST validity tested post-perturbation
  - [ ] Safety gate rejects invalid perturbations (negative test)
  - [ ] No `assert True` or tautological assertions

#### Technical Notes
- Codegen engines currently have Monkey exemptions in sovereign_inversion.py
- Sprint 152 removes those exemptions by adding the tests
- test_ast_templates, test_code_generator, test_safety_gate all currently exist but lack homotopy tests

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-152-004] Homotopy Perturbation Tests for Inference + Gateway Engines

**As a** quality enforcer
**I want** homotopy perturbation tests for bayesian, adapter, and woland_gateway
**So that** all engine sub-packages satisfy Monkey's Latch

#### Acceptance Criteria
- [ ] `test_homotopy_perturbation_bayesian` in tests/engines/inference/test_bayesian.py
- [ ] `test_homotopy_perturbation_adapter` in tests/engines/inference/test_adapter.py
- [ ] `test_homotopy_perturbation_woland_gateway` in tests/engines/inference/test_woland_gateway.py (or tests/engines/gateway/)
- [ ] Each test uses HardenedTensorMock for numeric inputs
- [ ] Each test captures Chaos Invariant score
- [ ] Bayesian perturbation test validates posterior stability under prior drift

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/engines/inference/test_bayesian.py, test_adapter.py, test_woland_gateway.py
- [ ] Coverage target: 80%+ branch
- [ ] **Assertion quality criteria:**
  - [ ] Bayesian posterior shift bounded (delta_prior -> bounded delta_posterior)
  - [ ] Gateway perturbation tested on route selection
  - [ ] Adapter perturbation tested on format conversion

#### Technical Notes
- Bayesian engine is the most numerically sensitive — perturbation bounds matter
- Woland gateway tests may need route-level perturbation (not just numeric)

#### Estimate
- Points: 5
- Complexity: High

---

### [STORY-152-005] Enforce 80% Branch Coverage in CI (Cartographer's Latch)

**As a** CI gatekeeper
**I want** 80% branch coverage enforced for anomalon_kernel in both local CI and GitHub Actions
**So that** Cartographer's Latch blocks merges that drop below the threshold

#### Acceptance Criteria
- [ ] `pyproject.toml` [tool.coverage.run] `source` includes `anomalon_kernel`
- [ ] `pyproject.toml` [tool.coverage.report] adds `fail_under = 80`
- [ ] `.github/workflows/ci.yml` test job uses `--cov=anomalon_kernel --cov-branch --cov-fail-under=80`
- [ ] `scripts/local_ci.py` test job uses matching coverage parameters
- [ ] Coverage report includes branch coverage (not just line)
- [ ] Cartographer's Latch in sovereign_inversion.py reads coverage XML for verification

#### Test Requirements
- [ ] Test type: integration
- [ ] Test file: tests/security/test_sovereign_inversion_latches.py
- [ ] Coverage target: verify latch enforcement works
- [ ] **Assertion quality criteria:**
  - [ ] Exact threshold value tested (80, not "some number")
  - [ ] Below-threshold correctly blocked
  - [ ] Above-threshold correctly passed

#### Technical Notes
- Current CI: `--cov-fail-under=30` (line only, no branch, no anomalon_kernel in GH Actions)
- Current local_ci: `--cov-fail-under=30` (includes anomalon_kernel but no branch)
- May need to add `--cov-branch` flag and increase threshold incrementally
- If current coverage is below 80%, this story adds the infrastructure; STORY-152-002/003/004 add the tests to meet it

#### Estimate
- Points: 3
- Complexity: Medium

---

### [STORY-152-006] Chaos Invariant Report Generator

**As a** system observer
**I want** a Chaos Invariant report that aggregates per-engine perturbation stability scores
**So that** we have a single artifact documenting which engines are stable under perturbation

#### Acceptance Criteria
- [ ] `anomalon_kernel/engines/chaos_report.py` created with `ChaosInvariantReport` class
- [ ] Report reads perturbation test results from pytest markers or fixture output
- [ ] Report produces Markdown table: Engine | Perturbation Delta | Output Delta | Stability Score | Status
- [ ] Report saved to `anomalon_kernel/.sprints/152/chaos_invariant_report.md`
- [ ] Status classification: STABLE (score >= 0.9), MARGINAL (0.7-0.9), UNSTABLE (< 0.7)
- [ ] Script entry point: `python -m anomalon_kernel.engines.chaos_report`

#### Test Requirements
- [ ] Test type: unit
- [ ] Test file: tests/engines/test_chaos_report.py
- [ ] Coverage target: 90%+
- [ ] **Assertion quality criteria:**
  - [ ] Report Markdown structure validated (headers, table format)
  - [ ] Score classification boundaries tested exactly (0.69 -> UNSTABLE, 0.70 -> MARGINAL, 0.90 -> STABLE)
  - [ ] Empty input produces valid empty report (not crash)

#### Technical Notes
- Each homotopy perturbation test (STORY-002/003/004) records its chaos invariant score
- This story collects and formats those scores
- ChaosInvariantReport is a pure domain object (no IO in constructor)
- IO only in `save()` method and module `__main__`

#### Estimate
- Points: 5
- Complexity: Medium

---

## Sprint Summary

| Story | Points | Priority | Status |
|-------|--------|----------|--------|
| STORY-152-001: HardenedTensorMock Test Double | 5 | P1 | TODO |
| STORY-152-002: Homotopy Tests — Top-Level Engines | 5 | P1 | TODO |
| STORY-152-003: Homotopy Tests — Codegen Engines | 3 | P1 | TODO |
| STORY-152-004: Homotopy Tests — Inference + Gateway | 5 | P1 | TODO |
| STORY-152-005: 80% Branch Coverage in CI | 3 | P2 | TODO |
| STORY-152-006: Chaos Invariant Report | 5 | P2 | TODO |
| **Total** | **26** | | |

---

## Quality Gates

| Gate | Threshold | Status |
|------|-----------|--------|
| Jester's Latch (no unittest.mock in Tier 0-5) | 0 violations | PENDING |
| Monkey's Latch (homotopy perturbation tests) | All engine test files | PENDING |
| Cartographer's Latch (map-territory parity) | Test file per source file | PENDING |
| Branch Coverage | >= 80% on anomalon_kernel | PENDING |
| Ruff Lint | 0 errors | PENDING |
| Mypy Type Check | 0 errors | PENDING |
| All Tests Pass | 100% | PENDING |
| Chaos Invariant Report | All engines scored | PENDING |

---

## Exit Criteria

1. `anomalon_kernel/testing/bedrock_mocks.py` exists with HardenedTensorMock
2. Every engine in `anomalon_kernel/engines/` has a corresponding `test_homotopy_perturbation_*` test
3. CI enforces 80% branch coverage on `anomalon_kernel/`
4. All three test latches (Jester, Monkey, Cartographer) pass in CI
5. Chaos Invariant Report produced with per-engine stability scores
6. No PROBATIONARY files in sprint scope

---

## Dependencies

| Dependency | From | Status |
|-----------|------|--------|
| Phase 2 (Sprint 151) completion | RULE 002 + 003 compliance | REQUIRED |
| Jester/Monkey/Cartographer latches | Sprint 150 sovereign_inversion.py | COMPLETE |
| OmegaAssigner engine | Sprint 148 SAGA-004 | COMPLETE |
| CrystallizationWatchdog engine | Sprint 149 SAGA-004 | COMPLETE |

---

## UROS Tier Mapping

| Sprint Phase | UROS Tier | CODEX Lambda | Sovereign Role | 4E Mode |
|-------------|-----------|-------------|---------------|---------|
| Sprint Planning | Tier 15 | LAMBDA-161 | Analyst | Embedded |
| Story Definition | Tier 11 | LAMBDA-129 | Inspector | Enacted |
| Quality Gates | Tier 14 | LAMBDA-151 | Analyst | Extended |
| Code Audit | Tier 7 | LAMBDA-046 | Analyst | Embodied |
