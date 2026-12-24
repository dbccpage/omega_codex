---
name: code-review
description: Reviews code for quality, security, and patterns. Use when reviewing pull requests, checking code changes, or when asked to review code. Triggers on "review", "check this code", "PR review".
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: code-quality
  uros_mapping: UROS-9
  families: [code-quality]
  status: Goo
  invariance_level: Tier 8
  codex_ref: tiers/t08_meta_architectural
```

# Code Review

When reviewing code, follow this structured approach.

**Reference:** See [code_quality_checklist.md](../_shared/checklists/code_quality_checklist.md) for the complete checklist.

## 1. Understand Context

- What is the purpose of this change?
- What files are affected?
- Is this a bug fix, feature, or refactor?

## 2. Check for Issues

### Security

- [ ] No hardcoded secrets or credentials
- [ ] Input validation on user data
- [ ] No SQL injection vulnerabilities
- [ ] No XSS vulnerabilities

### Quality

- [ ] Code follows project patterns
- [ ] No duplicate code that should be abstracted
- [ ] Functions are focused and not too long
- [ ] Variable names are clear and descriptive

### Error Handling

- [ ] Domain-specific exceptions used (not generic `Exception` or `ValueError`)
- [ ] Exceptions include context (available options, current state, what failed)
- [ ] Pattern: `raise DomainError(f"X not found. Available: {options}")`
- [ ] Logging added for fallback/error scenarios (`logger.warning()` or `logger.error()`)
- [ ] DB connections closed in `finally` blocks (not just happy path)
- [ ] Pattern: `conn = None; try: conn = get_db(); ... finally: if conn: conn.close()`

**Source:** PR #122 Copilot review (Sprint 113) -- connection leak in crystallizer_handlers.py

### Correctness

- [ ] Logic handles edge cases
- [ ] Error handling is appropriate
- [ ] No obvious bugs or typos

### Test Quality (CRITICAL)

When reviewing test files, verify:

- [ ] No weak assertions (`assert >= 1` when exact count is known)
- [ ] No tautological assertions (`assert True`, `assert 1 == 1`)
- [ ] All docstring claims have corresponding test methods
- [ ] Migration tests include BOTH upgrade AND downgrade
- [ ] Type annotations guarded with `TYPE_CHECKING` if imports are optional

**Red flags that MUST be fixed:**
```python
# FORBIDDEN patterns
assert count >= 1       # Should be == exact_count
assert True             # Tautology
assert result is not None  # Often lazy - verify actual value instead
```

See `/test-quality` skill for complete anti-pattern list.

### Refactoring Assertions

**When refactoring assertions, preserve ALL behavioral guarantees:**
- If original assertion checked `>= 0`, new assertion must still check `>= 0`
- Type checks (`isinstance`) should ADD to value checks, not replace them
- Each assertion should test one distinct property

**Bad:**
```python
# Before: assert value >= 0
# After: assert isinstance(value, (int, float))  # Lost the >= 0 check!
```

**Good:**
```python
assert isinstance(value, (int, float)), "should be numeric"
assert value >= 0, "should be non-negative"
```

**Source:** Copilot review feedback (Sprint 065-0)

### Context-Aware Assertion Strength

For count/stat fields where another assertion validates correctness, type check alone may be sufficient:

```python
# When errors == 0 proves the operation succeeded, type check is sufficient
assert isinstance(stats["courses_created"], int), "courses_created should be an int"
assert stats["errors"] == 0  # This proves the import worked correctly
```

For timing/duration fields that need independent validation:
```python
# Both checks needed - no other assertion validates the value
assert result.duration_ms >= 0, "duration_ms should be non-negative"
assert isinstance(result.duration_ms, (int, float)), "duration_ms should be numeric"
```

**Guideline:** If another assertion in the same test already proves correctness (like `errors == 0`), redundant range checks may be removed.

**Source:** Sprint 086 session - passive rejection pattern

### Mathematically Correct Boundary Assertions

When `>= 0` represents a true mathematical or physical boundary (entropy is non-negative by definition, probabilities are in [0,1], distances are non-negative), keep the assertion as-is. Do NOT replace it with a weaker workaround (e.g., `> -1.0` or `isinstance` only) just to pass the Soviet Inspector. If the inspector flags a semantically correct boundary assertion, the inspector rule may need tuning -- not the assertion.

```python
# CORRECT - entropy is non-negative by definition
assert ent >= 0.0  # Keep: mathematically correct boundary

# WRONG - weakening the assertion to dodge the inspector
assert isinstance(ent, float)  # Lost the >= 0 check
assert ent > -1.0  # Meaningless boundary, not the real constraint
```

**Source:** Sprint 122 session -- user reverted entropy assertion workaround

## 3. Provide Feedback

Format feedback as:

- **Critical**: Must fix before merge
- **Important**: Should fix, may block merge
- **Suggestion**: Nice to have, won't block

Always be constructive and explain the "why" behind suggestions.

## Example Session

```
User: Review this PR for the new profile endpoint

Claude: Reviewing PR #42: Add profile validation endpoint

**Context:**
- Files changed: backend/api/profiles.py, backend/schemas/profile.py, tests/test_profiles.py
- Purpose: Add endpoint to validate profile data before submission
- Type: New feature

**Review Findings:**

### Critical (must fix)
1. **SQL Injection risk** at profiles.py:78
   - Raw string interpolation in query
   - Fix: Use parameterized query

### Important (should fix)
2. **Missing error context** at profiles.py:92
   - `raise ValueError("Invalid profile")` lacks detail
   - Fix: `raise ProfileValidationError(f"Field '{field}' invalid: {reason}")`

3. **No test for edge case** - Empty profile data not tested

### Suggestions
4. Consider extracting validation logic to dedicated module
5. Add docstring to `validate_profile()` function

**Summary:**
- 1 critical, 2 important, 2 suggestions
- Recommend: Fix critical and important before merge
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| lint | Run lint before code review |
| run-tests | Tests must pass before review approval |
| **test-quality** | MANDATORY: validates test assertion quality |
| security-scan | Security issues block review approval |
| commit | Review must pass before merge commit |
| refactor | May suggest refactoring during review |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, PRESERVE_VARIATION
