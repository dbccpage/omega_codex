# Sprint 136 Plan

**Goal:** Install the Anomalon Meta-10/9 kernel (IAnomalon protocol, scaffold, Meta-9 audit) and wire Diamond Press to meta9_audit before code is considered committed.

**Type:** Feature (Meta-Lambda / governance layer)

**Capacity:** 13 points

**Source of truth:** `.anomalon/sprints/136/backlog.md` and design docs in `0_planning/` (meta_lambda_design_document_003–007).

---

## Sprint Goal / Scope Alignment

- **Goal:** Meta-10 kernel scaffold + Meta-9 audit middleware + Diamond Press wiring.
- **Stories:** Three stories cover 100% of the goal (scaffold, middleware, wiring). No out-of-scope work.

---

## Stories

### [STORY-136-001] Create backend/engines/anom_kernel_scaffold.py (Meta-10)

**As a** developer working on the Anomalon kernel  
**I want** a single-file scaffold that defines IAnomalon and the @lambda_kernel decorator  
**So that** all crystallized code is a structure-preserving morphism with effect tags and can be routed through Meta-9.

#### Acceptance Criteria

- [ ] New file `backend/engines/anom_kernel_scaffold.py` exists.
- [ ] `IAnomalon` Protocol (from design doc 003) is present: `__call__`, effect tag, `jsonl()`, `verify(VerificationSpec) -> VerificationResult`, and morphism combinators (e.g. `map`, `contramap`, `dimap`, `compose`) as specified.
- [ ] `EffectTag` literal type includes at least: pure, verify, synthesize, compress, expand, integrate, explain, pedagogy.
- [ ] `@lambda_kernel` decorator exists; registers kernels with in-memory registry and attaches KernelMeta (uid, tier, effect).
- [ ] A minimal concrete implementation (e.g. `Morph` or equivalent) satisfies `IAnomalon` and is runtime-checkable.
- [ ] No external dependencies beyond stdlib; Python 3.11+.
- [ ] Module is importable and passes ruff/mypy on the file.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_anom_kernel_scaffold.py`
- [ ] Coverage target: minimum 80% for `anom_kernel_scaffold.py`
- [ ] **Assertion quality criteria:**
  - [ ] Protocol conformance: at least one test that a concrete implementation is `isinstance(..., IAnomalon)`.
  - [ ] Decorator: test that a decorated function is registered and callable and has expected metadata.
  - [ ] No tautological assertions; all claimed behaviors have corresponding assertions.

#### Technical Notes

- Copy/adapt from `.anomalon/sprints/136/0_planning/meta_lambda_design_document_003.md`; fix any placeholder syntax (e.g. `**future**` → `__future__`) for valid Python.
- Keep dataclasses only; no Pydantic in this file per design.

#### Estimate

- Points: 5
- Complexity: Medium

---

### [STORY-136-002] Create backend/engines/audit/audit_middleware.py (Meta-9)

**As a** governance layer  
**I want** Meta-9 audit middleware that runs SBE gate, Meta5/Meta6 coherence, and complexity budget checks  
**So that** Diamond Press cannot commit code when constitution invariants are violated.

#### Acceptance Criteria

- [ ] New package `backend/engines/audit/` with `audit_middleware.py` (and `__init__.py` if needed).
- [ ] `meta9_audit` (or equivalent) function/class from design doc 004 is present: inputs `sbe_report`, `meta_layer_states`, `complexity_budget_ok`; returns list of `InvariantViolation`.
- [ ] `AuditMiddleware` (or equivalent) runnable with injectable inputs (get_symmetry_report, get_meta_layer_state, is_within_budget) and outputs (emit_event, log_info, log_error).
- [ ] Policy: when invariants fail, commit is blocked (fail_on_any_violation); optional regime-change hook for coherence violations.
- [ ] Middleware imports from `anom_kernel_scaffold` (meta9_audit, InvariantViolation, VerificationResult) without circular imports.
- [ ] Ruff and mypy clean on new files.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_audit_middleware.py`
- [ ] Coverage target: minimum 80% for `backend/engines/audit/audit_middleware.py`
- [ ] **Assertion quality criteria:**
  - [ ] Test pass path: no violations → run() returns True.
  - [ ] Test fail path: at least one violation → run() returns False and violations list is non-empty.
  - [ ] No tautological assertions.

#### Technical Notes

- Adapt from `.anomalon/sprints/136/0_planning/meta_lambda_design_document_004.md`; fix typo `meta_lambda_design_document_0034md` reference to 004.
- If scaffold exposes `meta9_audit` with a different signature, align middleware to that.

#### Estimate

- Points: 5
- Complexity: Medium

---

### [STORY-136-003] Wire Diamond Press to meta9_audit before commit

**As a** pipeline owner  
**I want** DiamondPressEngine to run Meta-9 audit (SBE, coherence, budget) before treating output as committed  
**So that** only constitution-compliant code can proceed.

#### Acceptance Criteria

- [ ] Diamond Press AUDIT phase (or equivalent gate before “commit”) invokes Meta-9 audit (e.g. `AuditMiddleware.run()` or `meta9_audit`).
- [ ] If Meta-9 fails, the pipeline does not treat the run as successful commit (e.g. abort iteration, set recommendation to "abort", or fail the engine result).
- [ ] Integration point is documented (code comment or short doc in sprint folder); call can be behind a feature flag or optional injector if needed for incremental rollout.
- [ ] No regression: existing Diamond Press tests still pass (or are updated with clear acceptance).

#### Test Requirements

- [ ] Test type: integration (or unit with mocked middleware)
- [ ] Test file: `tests/test_diamond_press.py` (extend existing) or `tests/test_diamond_press_meta9.py`
- [ ] Coverage: behavior of “audit fails → pipeline does not succeed” is asserted.
- [ ] **Assertion quality criteria:**
  - [ ] At least one test where meta9 returns violations and Diamond Press does not report success for that run.
  - [ ] No tautological assertions.

#### Technical Notes

- Current AUDIT phase in `backend/engines/diamond_press.py` calls `_run_audit` (agent "are"). Options: (a) call Meta-9 after existing audit and gate on both, or (b) feed existing audit output into Meta-9 and gate on Meta-9. Prefer minimal change: add Meta-9 check and block completion on failure.
- SBE report / meta layer state / budget may be stubbed in this sprint (e.g. always pass) if real providers are out of scope; document the contract for future wiring.

#### Estimate

- Points: 3
- Complexity: Low–Medium

---

## Architecture Decisions

- **Meta-10 first:** IAnomalon and scaffold live in `backend/engines/` to stay close to Diamond Press and existing engines; no new top-level package this sprint.
- **Meta-9 as middleware:** Audit is a separate module under `backend/engines/audit/` to keep constitution logic out of the scaffold and allow injectable inputs/outputs.
- **Wire at AUDIT phase:** Diamond Press already has an AUDIT phase; Meta-9 runs as an additional gate before the run is considered successful.

---

## Timeline

| Milestone           | Target        |
|---------------------|---------------|
| STORY-136-001 done  | Day 1–2       |
| STORY-136-002 done  | Day 2–3       |
| STORY-136-003 done  | Day 3         |
| Quality gates pass  | Before review |

---

## Dependencies

- Design docs 003 and 004 in `.anomalon/sprints/136/0_planning/`.
- Existing `backend/engines/diamond_press.py` and `backend/engines/diamond_audit.py` (or verification modules) for context; no requirement to refactor them in this sprint beyond wiring.

---

## Definition of Done

- All three stories meet acceptance criteria.
- Tests added/updated as per test requirements; CI (ruff, mypy, pytest) passes.
- Quality gates (see `quality_gates.md`) satisfied.
- No new critical security or performance regressions.
