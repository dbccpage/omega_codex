# Sprint 154-0: Cleanup Sprint

**Source:** Sprint 154 Retrospective Action Items
**Status:** Planned
**Points:** 8
**Sprint Goal:** Close technical debt from Sprint 154 by fixing the crystallizer scan import, adding a live Ollama integration test, and verifying PPT workflow compliance.

## Sprint Backlog

| Story | Points | Priority | Status | Source |
|-------|--------|----------|--------|--------|
| STORY-154-0-001: Verify PPT workflow compliance | 1 | P1 | Pending | Retro Action #1 |
| STORY-154-0-002: Fix crystallizer_scan import for batch signal extraction | 4 | P2 | Pending | Retro Action #2 |
| STORY-154-0-003: Add live Ollama integration test | 3 | P2 | Pending | Retro Action #4 |

## Dependency Chain

```
STORY-154-0-001 (PPT verification)   [independent]
STORY-154-0-002 (crystallizer fix)   [independent]
STORY-154-0-003 (Ollama integ test)  [independent]

All three are independent and can execute in parallel.
```

---

## Story Details

### STORY-154-0-001: Verify PPT Workflow Compliance (1 pt)

**As a** sprint orchestrator
**I want** confirmation that sprint-planning creates kickoff.md and quality_gates.md, and sprint-review creates review.md
**So that** Sprint 154's retroactive-document pattern does not recur

#### Code Audit Findings

The sprint-planning skill (`SKILL.md` Step 11) already mandates creation of:
- `sprint_{N}_plan.md`
- `kickoff.md`
- `quality_gates.md`

The sprint-execution skill already has a pre-execution gate (line 42+) that checks for these 4 documents:
```bash
test -f "$SPRINT_DIR/kickoff.md" || MISSING="$MISSING kickoff.md"
test -f "$SPRINT_DIR/quality_gates.md" || MISSING="$MISSING quality_gates.md"
```

The root cause in Sprint 154 was that planning was done via a plan-mode file rather than the `/sprint-planning` skill, so the mandatory document creation steps were skipped.

**Conclusion:** The gates exist. This story verifies compliance by confirming that THIS sprint (154-0) correctly creates all required documents during planning (this session) and review (next session).

#### Acceptance Criteria
- [x] Sprint-planning skill mandates kickoff.md and quality_gates.md creation (verified: `.claude/skills/sprint-planning/SKILL.md:220-221`)
- [x] Sprint-execution skill has pre-execution gate for documents (verified: `.claude/skills/sprint-execution/SKILL.md:42+`)
- [ ] Sprint 154-0 planning creates kickoff.md and quality_gates.md (this session)
- [ ] Sprint 154-0 review creates review.md

#### Test Requirements
- Test type: process verification (no code changes)
- Test file: N/A (workflow compliance, not code)
- Assertion quality criteria:
  - [ ] Verify all 3 documents exist after planning + review phases

#### Estimate
- Points: 1 (reduced from 2 -- no code changes needed, verification only)
- Complexity: Low

---

### STORY-154-0-002: Fix Crystallizer Scan Import for Batch Signal Extraction (4 pts)

**As a** sprint retrospective workflow
**I want** `run_crystallizer_scan` importable as a synchronous function from `crystallizer_handlers`
**So that** batch signal extraction works during retrospectives without async overhead

#### Code Audit Findings

The crystallizer handler module (`anomalon_kernel/agents_mcp/handlers/crystallizer_handlers.py`) has:

| Function | Type | Exported | Issue |
|----------|------|----------|-------|
| `_run_crystallizer_scan_logic(arguments)` | sync, private | No (underscore prefix) | Contains the actual scan logic but is private |
| `handle_run_crystallizer_scan(arguments)` | async | Yes (via `__init__.py`) | Async MCP handler; can't be called synchronously |
| `handle_crystallize_scan(arguments)` | async | Yes (via `__init__.py`) | Different tool, different logic (CrystallizationWatchdog) |

The sprint-retrospective skill (`SKILL.md:393`) tries to import:
```python
from anomalon_kernel.agents_mcp.handlers.crystallizer_handlers import run_crystallizer_scan
```

This import fails because `run_crystallizer_scan` does not exist as a public function. The private `_run_crystallizer_scan_logic` has the right logic but:
1. Is prefixed with underscore (not part of public API)
2. Is not exported in `__init__.py`'s `__all__`

**Fix:** Add a public `run_crystallizer_scan()` synchronous wrapper that calls `_run_crystallizer_scan_logic()` and returns a plain dict.

#### Acceptance Criteria
- [ ] `run_crystallizer_scan` function exists as public sync function in `crystallizer_handlers.py`
- [ ] Importable: `from anomalon_kernel.agents_mcp.handlers.crystallizer_handlers import run_crystallizer_scan`
- [ ] Exported in `anomalon_kernel/agents_mcp/handlers/__init__.py` `__all__`
- [ ] Returns dict with keys: `patterns_detected`, `patterns_crystallized` (or `upserted`), `new_constants` (or `newly_crystallized`)
- [ ] Sprint retrospective skill's import pattern works without modification
- [ ] Existing `handle_run_crystallizer_scan` async handler unchanged

#### Files
- `anomalon_kernel/agents_mcp/handlers/crystallizer_handlers.py` — add `run_crystallizer_scan()` wrapper (~15 LOC)
- `anomalon_kernel/agents_mcp/handlers/__init__.py` — add to exports

#### Test Requirements
- Test type: unit
- Test file: `tests/test_crystallizer_scan_import.py` (new)
- Minimum 4 tests:
  - Import succeeds without error
  - Calling with valid log_entries returns expected dict shape
  - Calling with empty log_entries returns error or empty result
  - Return dict has required keys (`patterns_detected`, etc.)
- Assertion quality criteria:
  - [ ] Exact key names verified (not just `isinstance(result, dict)`)
  - [ ] Error case tested (empty input)
  - [ ] No tautological assertions

#### Estimate
- Points: 4 (increased from 3 -- need to handle DB dependency in wrapper, write tests, update exports)
- Complexity: Medium

---

### STORY-154-0-003: Add Live Ollama Integration Test (3 pts)

**As a** CI pipeline operator
**I want** at least one integration test that verifies real Ollama HTTP communication
**So that** Ollama routing changes in Sprint 154 are validated against a live service

#### Code Audit Findings

Current state:
- `tests/test_pipeline_agent_invoker.py` has 9 Ollama-related tests, all using `unittest.mock.patch` to mock `httpx.post`
- `pytest.mark.integration` marker is configured in `pyproject.toml`
- `_call_ollama_chat()` in `agent_invoker.py` uses `httpx.post` to `http://localhost:11434/api/chat`
- No test currently hits the real Ollama service

**Approach:** Create an integration test that:
1. Checks if Ollama is running on localhost:11434 (skip if not)
2. Sends a minimal chat request to a small model
3. Verifies the response structure
4. Tests timeout behavior with a very short timeout

#### Acceptance Criteria
- [ ] Integration test file: `tests/test_ollama_integration.py`
- [ ] All tests marked with `@pytest.mark.integration`
- [ ] Tests skip gracefully if Ollama not running (`pytest.mark.skipif` or `pytest.skip()`)
- [ ] Test verifies actual HTTP call to `localhost:11434/api/chat`
- [ ] Test verifies response parsing from real Ollama output
- [ ] Test verifies connection error handling when Ollama is down (separate test)

#### Files
- `tests/test_ollama_integration.py` — new file (~60 LOC)

#### Test Requirements
- Test type: integration
- Test file: `tests/test_ollama_integration.py`
- Minimum 3 tests:
  - Happy path: send chat request, verify response is non-empty string
  - Response structure: verify Ollama returns expected JSON shape
  - Error handling: verify behavior when Ollama is unreachable (use bad port)
- Assertion quality criteria:
  - [ ] Response content verified as non-empty string (not just `assert result`)
  - [ ] HTTP status code verified
  - [ ] Error type verified (not bare `except`)

#### Estimate
- Points: 3
- Complexity: Medium

---

## Point Summary

| Story | Points | Dependencies |
|-------|--------|-------------|
| 001: PPT verification | 1 | None |
| 002: Crystallizer scan fix | 4 | None |
| 003: Ollama integration test | 3 | None |
| **Total** | **8** | |

## Execution Sequence

All three stories are independent. Execute in order: 002, 003, 001 (code changes first, verification last).

## Verification

1. **Import test:** `python -c "from anomalon_kernel.agents_mcp.handlers.crystallizer_handlers import run_crystallizer_scan; print('OK')"`
2. **Unit tests:** `pytest tests/test_crystallizer_scan_import.py -v`
3. **Integration tests:** `pytest tests/test_ollama_integration.py -v -m integration` (requires running Ollama)
4. **Local CI:** `python scripts/local_ci.py` — ruff + mypy + pytest pass
5. **PPT compliance:** Verify kickoff.md, quality_gates.md, review.md exist for Sprint 154-0

## Deferred (not in this cleanup sprint)

| Item | Target |
|------|--------|
| Wire token counts from API responses into PhaseReceipt | Sprint 156 |
| mypy baseline remediation (120 errors) | Backlog |
| Cost tracking dashboard from PhaseReceipt data | Sprint 156 |
| Auto-tier-escalation on Ollama timeout | Sprint 156 |
