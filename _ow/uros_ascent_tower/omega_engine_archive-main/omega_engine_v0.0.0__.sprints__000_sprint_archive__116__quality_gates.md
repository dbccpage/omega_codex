# Sprint 116 Quality Gates

## Pre-Merge Gates

| Gate | Tool | Threshold | Scope |
|------|------|-----------|-------|
| Ruff lint | `ruff check` | 0 errors | All new/modified .py files |
| Ruff format | `ruff format --check` | 0 diffs | All new/modified .py files |
| pytest (sprint) | `pytest tests/test_*116*.py tests/test_ci_review*.py tests/test_skill_comp*.py tests/test_commit_gates.py tests/test_pr122*.py tests/test_handler_error*.py` | All pass | Sprint 116 test files |
| pytest (regression) | `pytest tests/ -k "not test_pipeline"` | 28+ pass | Existing test suite |
| Soviet Inspector | `python scripts/test_quality_inspector.py` | 0 weak assertions | All test files |

## Story-Specific Gates

### STORY-116-001: CI Review Parser
- [ ] `scripts/ci_review_parser.py` exists and is importable
- [ ] Minimum 10 test cases in `tests/test_ci_review_parser.py`
- [ ] CLI entry point works standalone

### STORY-116-002: PR #122 Fixes
- [ ] `scripts/validate_eff_baseline.py` None guard applied
- [ ] `tests/test_eff_baseline.py` path type fix applied
- [ ] All existing eff_baseline tests pass

### STORY-116-003: Skill Compression Analysis
- [ ] `scripts/skill_compression_analysis.py` exists and is importable
- [ ] Reports LOC, compression strategy, and naming issues
- [ ] Tests cover analysis logic

### STORY-116-004: Skill Compressor
- [ ] `scripts/skill_compressor.py` exists with delete/consolidate/extract operations
- [ ] `.claude/skills/skill-compressor/SKILL.md` created
- [ ] Dry-run mode tested

### STORY-116-005: Commit Workflow Gates
- [ ] `scripts/commit_gates.py` exists and is importable
- [ ] `.claude/skills/github/SKILL.md` updated with Section 13 reference
- [ ] Tests cover gate validation logic

### STORY-116-006: MCP Handler Error Standardization
- [ ] 4 handler files migrated to `error_response` pattern
- [ ] All 28 regression tests pass post-migration
- [ ] Verification tests confirm error format consistency

## Sprint Exit Criteria

- [ ] All 6 stories DONE
- [ ] All quality gates PASS
- [ ] Ruff lint: 0 errors
- [ ] pytest: 58+ tests pass (sprint) + 28 regression
- [ ] No new HIGH/CRITICAL security findings
- [ ] completion.md written
- [ ] retrospective.md written

## Tech Debt Tracking

| Item | Source | Priority | Status |
|------|--------|----------|--------|
| BLOB end-to-end verification | Sprint 113-0 | P1 | Deferred |
| evaluation_handlers sys.path | Sprint 113-0 | P3 | Deferred |
| Skill naming SKILL.md vs skill.md | This sprint finding | P3 | Tracked |
