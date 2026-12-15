# Sprint 136 Quality Gates

## Code Quality

- [ ] Ruff lint clean on `backend/engines/anom_kernel_scaffold.py`, `backend/engines/audit/`, and any modified Diamond Press code
- [ ] mypy type check clean on the same paths (strict or project default)
- [ ] Test coverage: minimum 80% on new modules (anom_kernel_scaffold, audit_middleware); no regression on diamond_press coverage

## Security

- [ ] No secrets or credentials in new code
- [ ] New code does not introduce unsafe eval/exec or unchecked input to code generation paths beyond existing patterns

## Tests

- [ ] All new tests pass: `pytest tests/test_anom_kernel_scaffold.py tests/test_audit_middleware.py tests/test_diamond_press.py -v`
- [ ] No tautological or missing-assertion tests; test requirements in sprint plan satisfied

## Review

- [ ] Code reviewed and approved (per project norms)
- [ ] Integration point (Diamond Press ↔ Meta-9) documented in code or sprint folder

## Deployment / Operations

- [ ] No new runtime dependencies required for core scaffold/audit (stdlib-only for scaffold per design)
- [ ] Optional: Meta-9 wiring behind feature flag or injector for incremental rollout (documented if so)
