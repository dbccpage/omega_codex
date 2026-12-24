---
name: debug
description: Debugs and diagnoses code issues systematically. Use when fixing bugs, investigating errors, or troubleshooting. Triggers on "debug", "why is this failing", "investigate", "fix this bug".
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: code-quality
  uros_mapping: UROS-9
  families: [testing]
  status: Goo
  invariance_level: Tier 8
  codex_ref: tiers/t08_meta_architectural
```

# Debugging

Systematic approach to finding and fixing bugs.

## 1. Reproduce

- Get exact steps to reproduce
- Identify expected vs actual behavior
- Note any error messages or stack traces

## 2. Isolate

- Find the smallest code path that triggers the issue
- Check recent changes that might have introduced it
- Identify relevant files and functions

## 3. Investigate

```bash
# Search for related code
grep -r "function_name" --include="*.py"

# Check git history
git log -p --follow -- path/to/file.py

# Find similar patterns
grep -r "pattern" --include="*.py" -A 3 -B 3
```

## 4. Hypothesize

Form theories about the cause:

- Data issue (null, wrong type, out of range)
- Logic issue (wrong condition, missing case)
- State issue (race condition, stale data)
- Integration issue (API changed, config wrong)

## 5. Verify

Test each hypothesis:

- Add logging/print statements
- Check variable values at key points
- Step through logic manually

## 6. Fix

- Make minimal change to fix the issue
- Add test to prevent regression
- Document the root cause

## Example Session

```
User: The profile parser is crashing with a KeyError

Claude: Let me investigate this KeyError in the profile parser.

**Step 1: Reproduce**
[Reads error traceback]
```

KeyError: 'bio' at backend/scrapers/profile_parser.py:45

```

**Step 2: Isolate**
[Reads: backend/scrapers/profile_parser.py]

Found the issue at line 45:
```python
bio = profile_data['bio']  # Assumes 'bio' always exists
```

**Step 3: Investigate**
[Searches for similar patterns]
Found 3 other fields accessed without safe checks.

**Step 4: Hypothesize**

- Cause: The 'bio' field is optional in some profiles
- The parser assumes all fields exist
- This fails when parsing incomplete profiles

**Step 5: Verify**
[Checks test data]
Test profiles all have 'bio', but production data doesn't guarantee it.

**Step 6: Fix**
[Edits: backend/scrapers/profile_parser.py]

```python
bio = profile_data.get('bio', '')  # Safe access with default
```

Also fixed 3 similar occurrences.

[Adds test: tests/test_profile_parser.py]
Added test_parse_profile_missing_optional_fields()

Bug fixed. Root cause: Assumed required field was always present.

```

## Known Infrastructure Gotchas

### structlog `event` keyword collision

This project uses structlog via `backend.logging_config.get_logger()`. structlog bound loggers reserve `event` as the log message parameter. Never pass `event=` as a keyword argument to `log.debug()`, `log.info()`, etc. Use an alternative name like `trigger=`, `event_name=`, or `event_type=`.

```python
# WRONG - causes TypeError: got multiple values for argument 'event'
log.debug("State transition", event=event)

# CORRECT
log.debug("State transition", trigger=event)
```

**Source:** Sprint 115 -- state_machine.py `event` collision (2026-02-06)

### State persistence robustness

When loading JSON state files (`load_state`, `read_input`, etc.), always wrap `json.load()` in try/except for `json.JSONDecodeError`. State files can be corrupted by interrupted writes or partial failures.

### Recompute derived fields in pipeline phases

When parsing agent output in education pipeline phases, always recompute derived/gate fields (e.g., `passed`, `gate_result`) from source data (scores, congruence). Never trust the agent's self-reported gate result.

**Source:** Sprint 115 -- verify.py `gate_result` trusted raw agent output (2026-02-06)

## Related Skills

| Skill | Relationship |
|-------|--------------|
| run-tests | Tests help identify and verify bug fixes |
| code-review | Reviews may surface bugs to debug |
| refactor | Debugging may lead to refactoring |
| lint | Linter warnings may indicate bugs |

**Family:** testing (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: MAINTAIN_TESTS, SECURITY_FIRST
