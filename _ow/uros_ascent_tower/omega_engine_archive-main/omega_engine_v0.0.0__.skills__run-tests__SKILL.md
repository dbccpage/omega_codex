---
name: run-tests
description: Runs project tests with coverage reporting. Use when testing code, checking if tests pass, or validating changes. Triggers on "run tests", "test this", "check tests", "pytest".
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: code-quality
  uros_mapping: UROS-9
  families: [code-quality, testing]
  status: Goo
  invariance_level: Tier 8
  codex_ref: tiers/t08_meta_architectural
```

# Run Tests

Execute project tests and report results.

## Python Tests (pytest)

```bash
# Run all tests with coverage
python -m pytest --cov=backend --cov-report=term-missing

# Run specific test file
python -m pytest tests/test_specific.py -v

# Run tests matching pattern
python -m pytest -k "test_pattern" -v
```

## Frontend Tests (if applicable)

```bash
npm test
```

## Best Practices

### Cross-Platform Test Fixtures (Sprint 040 Learning)

When writing test fixtures that create files, always specify UTF-8 encoding explicitly:

```python
# GOOD - Explicit encoding for Windows compatibility
(tmp_path / "test_data.txt").write_text("content here", encoding="utf-8")

# BAD - Implicit encoding (fails on Windows with cp1252 default)
(tmp_path / "test_data.txt").write_text("content here")
```

**Why**: Windows defaults to `cp1252` encoding. Explicit `encoding="utf-8"` ensures consistent behavior across platforms and prevents `'utf-8' codec can't decode` errors in CI.

### Mocking Modules for Pytest (Sprint 046 Learning)

When using `sys.modules` to mock packages in test files, use `spec=[]` to prevent MagicMock from auto-creating attributes that interfere with pytest:

```python
# GOOD - spec=[] prevents pytest_plugins auto-creation
mock_mcp = MagicMock(spec=[])
sys.modules["mcp"] = mock_mcp

# BAD - causes pytest.UsageError about pytest_plugins
sys.modules["mcp"] = MagicMock()
```

**Why**: MagicMock auto-generates attributes including `pytest_plugins`. Pytest tries to interpret this as a plugin configuration, causing: `pytest.UsageError: Plugins may be specified as a sequence... Got: <MagicMock>`

### Testing Anti-Patterns: Module-Level sys.modules Pollution (Sprint 085 Learning)

**NEVER** assign to `sys.modules` at module level in test files. This pollutes the module cache for ALL tests in the suite, not just the current test file.

```python
# ANTI-PATTERN - DO NOT DO THIS
# (module level, outside any function/fixture/class)
import sys
from unittest.mock import MagicMock

mock_mcp = MagicMock(spec=[])
sys.modules["mcp"] = mock_mcp  # WRONG! Pollutes for entire test suite

# ... rest of test file
```

**Why this is dangerous:**
1. `sys.modules` is a global cache shared across ALL tests
2. Module-level assignments execute at import time (during pytest collection)
3. Other test files may import the real module and get your mock instead
4. Test order becomes non-deterministic - failures depend on which file loads first
5. Debugging is extremely difficult - symptoms appear in unrelated tests

**CORRECT Pattern - Use fixtures or context managers:**

```python
import sys
from unittest.mock import MagicMock, patch

# Option 1: Use patch.dict as context manager
class TestWithMockedModule:
    def test_something(self):
        with patch.dict(sys.modules, {"mcp": MagicMock(spec=[])}):
            # Mock only exists within this block
            from my_module import something
            # ... test code

# Option 2: Use fixture with save/restore
@pytest.fixture
def mock_mcp_modules():
    # Save originals
    original = sys.modules.get("mcp")

    # Apply mock
    sys.modules["mcp"] = MagicMock(spec=[])

    yield

    # Restore (CRITICAL!)
    if original is not None:
        sys.modules["mcp"] = original
    elif "mcp" in sys.modules:
        del sys.modules["mcp"]

# Option 3: patch.dict in fixture (cleanest)
@pytest.fixture
def mock_mcp_deps():
    with patch.dict(
        sys.modules,
        {
            "mcp": MagicMock(spec=[]),
            "mcp.types": MagicMock(spec=[]),
        },
    ):
        yield
```

**Key principle:** Any modification to `sys.modules` must be:
1. Scoped to a fixture or context manager
2. Automatically cleaned up after the test

**Source:** Sprint 085 - `test_hook_registry.py` module-level mocking caused cross-test contamination

### Patch Path Selection for Service Layer Tests (Sprint 056 Learning)

When mocking functions used by service layer code, patch at the **source module**, not where it's imported:

```python
# Scenario: ClaimsEngine._get_cognitive_context() imports detect_signals_in_text
class ClaimsEngine:
    def _get_cognitive_context(self, text: str) -> list[str]:
        # Import happens INSIDE the method body, not at module level
        from backend.stpm.signals import detect_signals_in_text

        # Call the imported function
        return detect_signals_in_text(text)


# WRONG - Tries to patch as if detect_signals_in_text were imported at module level
@patch("backend.engine_lib.engines.claims_engine.detect_signals_in_text")
def test_get_cognitive_context_wrong(self, mock_detect):
    # AttributeError: module has no attribute 'detect_signals_in_text'
    engine = ClaimsEngine()
    engine._get_cognitive_context("some text")


# CORRECT - Patch at the source module where the function is defined
@patch("backend.stpm.signals.detect_signals_in_text")
def test_get_cognitive_context(self, mock_detect):
    mock_detect.return_value = ["URGENCY_PAYMENT"]

    engine = ClaimsEngine()
    result = engine._get_cognitive_context("some text")
    # Works correctly, and result uses the mocked return value
```

**Decision tree for patch paths:**

| Import Location | Patch Path |
|-----------------|------------|
| Top of file: `from x import func` | Patch at consumer: `"consumer_module.func"` |
| Inside method: `from x import func` | Patch at source: `"x.func"` |
| Class/method attribute | Patch at source module |

**Why**: When a function is imported inside a method body, it's not bound to the consumer module's namespace at import time. The mock decorator can't find it there because it doesn't exist until the method runs.

**CognitiveWarfareService test patterns:**

```python
# Unit test with mocked session
@pytest.fixture
def mock_session():
    return MagicMock()

@pytest.fixture
def service(mock_session):
    return CognitiveWarfareService(mock_session)

def test_get_detection_signals(service, mock_session):
    mock_result = MagicMock()
    mock_result.scalars.return_value.all.return_value = []
    mock_session.execute.return_value = mock_result

    service.get_detection_signals(active_only=True)
    mock_session.execute.assert_called_once()

# Integration test with real database (skip if unavailable)
@pytest.fixture
def cog_warfare_session():
    try:
        from backend.database.registry import get_database_registry
        registry = get_database_registry()
        with registry.get_session("cognitive_warfare") as session:
            yield session
    except Exception:
        pytest.skip("cognitive_warfare database not available")
```

### Async Test Marking: pytest.mark.asyncio (Sprint 085 Learning)

When using `pytest-asyncio`, understand how `asyncio_mode` and decorators interact:

**Project configuration** (pyproject.toml):
```toml
[tool.pytest.ini_options]
asyncio_mode = "auto"  # Auto-detects async tests
```

**Common gotcha:** Class-level `@pytest.mark.asyncio` does NOT make sync functions async.

```python
# WRONG - generates "coroutine never awaited" warning
@pytest.mark.asyncio
class TestMyAsyncClass:
    def test_something(self):  # Missing 'async def'!
        result = some_function()
        assert result == expected

# CORRECT - each method must be async def
@pytest.mark.asyncio
class TestMyAsyncClass:
    async def test_something(self):  # async def required!
        result = await some_async_function()
        assert result == expected

# ALSO CORRECT - use pytestmark for class-level marking
class TestMyAsyncClass:
    pytestmark = pytest.mark.asyncio

    async def test_something(self):
        result = await some_async_function()
        assert result == expected

# SIMPLEST with asyncio_mode="auto" - no decorator needed
class TestMyAsyncClass:
    async def test_something(self):  # Auto-detected as async test
        result = await some_async_function()
        assert result == expected
```

**Rules:**
1. With `asyncio_mode = "auto"`, async tests are auto-detected - decorators optional
2. Class-level `@pytest.mark.asyncio` marks the class, not methods
3. Each test method still needs `async def` to be an actual coroutine
4. A sync `def` in an async-marked class generates runtime warnings

**Source:** Sprint 085 - `test_news_pipeline_integration.py` had class-level decorator with sync methods

### Running Tests on Windows

**Recommended**: Use Task tool with test-runner subagent for cross-platform reliability:

- Handles path translation automatically
- Works consistently across WSL2/native Windows

### Test Documentation Accuracy (Sprint 071-0 Learning)

When writing or reviewing tests, ensure docstrings and acceptance criteria accurately describe what the test actually verifies:

| Don't claim | When you actually |
|-------------|-------------------|
| "Tests migration upgrade/downgrade" | Only check if tables exist in DB |
| "Validates API endpoint security" | Only check response status codes |
| "Integration test" | Only mock all dependencies |

**Guidelines:**
- If tests check database state, say "verifies tables exist" not "tests migration applies cleanly"
- If tests don't run upgrade/downgrade commands, don't claim "downgrade tested"
- Mark gaps as tech debt rather than claiming untested behavior is covered

**Source:** Copilot AI feedback 2026-01-30 on test_news_migration.py

## Reporting

After running tests, report:

1. **Pass/Fail count**: X passed, Y failed
2. **Coverage**: Overall percentage
3. **Failures**: List each failed test with reason
4. **Action items**: What needs fixing

## Quality Gates

Tests should meet these thresholds:

- All tests passing
- Coverage >= 80% for new code
- No flaky tests

## Test Quality Gates (MANDATORY)

Before marking tests as passing, verify assertions are meaningful:

**Forbidden Patterns (auto-fail):**
- `assert True` or `assert 1 == 1` - trivial assertions
- `assert count >= 1` when exact count is known - use exact value
- Tests that claim to test behavior but don't exercise it
- Missing downgrade tests for migrations that claim reversibility

**Required for Migration Tests:**
- Both upgrade AND downgrade must be tested if migration is reversible
- FK counts must match migration definition exactly (not `>= 1`)
- Column types must be verified against expected types

**Red Flags to Check:**
- Quality gates showing "PASS" but assertions don't match gate claims
- Tests that pass without exercising the code path they claim to test
- Mock returns that make tests trivially pass

See `/test-quality` skill for full requirements and enforcement patterns.

**Source:** Sprint 058 Copilot PR review feedback (weak assertions in test_news_migration.py)

## Example Session

```
User: /run-tests

Claude: Running the test suite with coverage.

[Runs: python -m pytest --cov=backend --cov-report=term-missing]

**Results:**

| Metric | Value |
|--------|-------|
| Tests run | 79 |
| Passed | 77 |
| Failed | 2 |
| Coverage | 68% |

**Failed Tests:**

1. `test_profile_validation` - AssertionError: expected 400, got 422
   - File: tests/test_api.py:145
   - Cause: Validation error returns 422 (Pydantic), not 400

2. `test_session_timeout` - TimeoutError
   - File: tests/test_sessions.py:89
   - Cause: Flaky test, timing issue

**Coverage Gaps:**
- backend/scrapers/linkedin.py: 45% (missing lines 78-120)
- backend/api/admin.py: 30% (missing lines 15-45)

**Action Items:**
1. Fix test_profile_validation: Update expected status to 422
2. Fix test_session_timeout: Add retry or increase timeout
3. Add tests for linkedin scraper edge cases
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| lint | Lint before testing |
| code-review | Tests must pass for review approval |
| security-scan | Both are pre-merge quality gates |
| debug | Use when tests fail to investigate |
| commit | Tests must pass before committing |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: MAINTAIN_TESTS

## Example Session

```
User: Run tests before I commit

Claude: [Uses run-tests skill] Runs pytest from repo root with coverage (e.g. pytest --cov=backend -v), reports pass/fail and coverage; suggests fixing failures before commit. No weak assertions.
```
