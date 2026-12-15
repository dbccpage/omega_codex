# Sprint 114 Review: "Wire Pipeline"

**Reviewer:** Code Review (Sprint 114)
**Date:** 2026-02-06
**Verdict:** APPROVED WITH FIXES (5 findings: 1 critical, 3 important, 1 suggestion)

---

## Documents Reviewed

- `sprint_114_plan.md` -- 319 lines
- `kickoff.md` -- 81 lines
- `quality_gates.md` -- 100 lines

## Reference Code Reviewed

| File | Lines | Purpose |
|------|-------|---------|
| `backend/education/pipeline.py` | 343 | Pipeline executor, `phase_handler` interface |
| `backend/sdlc/shared/phase_executor.py` | 440 | `PhaseConfig`, `PhaseResult` dataclasses |
| `backend/sdlc/agent_invoker.py` | 640 | SDLC reference invoker pattern |
| `.anomalon/agents/lesson-planner.md` | 84 | OUTLINE agent profile + JSON schema |
| `.anomalon/agents/monkey.md` | 89 | EXPAND agent profile + JSON schema |
| `.anomalon/agents/jester.md` | 41 | Jester agent profile (NO pipeline schema) |

---

## Findings

### Finding 1: CRITICAL -- Jester Agent Profile Missing Pipeline Schema

**Location:** `.anomalon/agents/jester.md`

The plan says "Wire `jester` agent to the COMPRESS phase" but Jester's agent profile has **no pipeline output schema** and **no mention of `ContentPhase.COMPRESS`**.

Compare:
- `lesson-planner.md`: Full JSON output schema, explicit `ContentPhase.OUTLINE` role, `01_outline.json` output spec
- `monkey.md`: Full JSON output schema, explicit `ContentPhase.EXPAND` role, `02_expanded.json` output spec
- `jester.md`: **Only** describes organizational hubris detection role. No `compressed_sections[]`, no `attack_report`, no `03_compressed.json`

**Impact:** When `get_agent_prompt("jester")` loads the Jester prompt, it will NOT instruct the agent to produce the COMPRESS phase output schema. The agent will respond as "The Holy Fool" doing hubris detection, not content compression. The `phase_context: "education_pipeline_compress"` mentioned in the plan has nowhere to land.

**Fix:** Before or during L1-004 implementation, the Jester agent profile MUST be updated with a pipeline section defining:
- Pipeline role: `ContentPhase.COMPRESS` (tier 3), output: `03_compressed.json`
- Input schema (receives `02_expanded.json` sections + claims)
- Output schema (`compressed_sections[]`, `attack_report`)
- Phase context handling (distinguish pipeline compress from org hubris)

Add this to L1-004 acceptance criteria or as a pre-requisite task in the plan.

---

### Finding 2: IMPORTANT -- Monkey Claims Confidence Type Mismatch

**Location:** `monkey.md` output schema vs Sprint 114 plan L1-003

The plan states (L1-003, line 59): "Each claim has confidence score (0-1)" and quality gates say "Claims confidence range validated (0-1)."

But `monkey.md` output schema specifies:
```json
"confidence": "high|medium|low"
```

This is a **categorical string**, not a float in [0, 1].

**Impact:** The `validate_expand_output()` function and tests expecting `0 <= confidence <= 1.0` will fail against actual Monkey output.

**Fix (choose one):**
1. Update `monkey.md` schema to use numeric confidence (0-1). Requires modifying the agent profile.
2. Accept categorical strings in the expand phase module and map: `high=0.8, medium=0.5, low=0.2`. Update plan to say "confidence: high|medium|low (categorical)" and adjust tests.
3. Accept both formats in validation (recommended for robustness).

Update the plan's L1-003 acceptance criteria to clarify which format is expected.

---

### Finding 3: IMPORTANT -- SDLC AgentInvoker Is NOT A Reusable Pattern

**Location:** `backend/sdlc/agent_invoker.py` + plan L1-001 line 64

The plan says "Follow `backend/sdlc/agent_invoker.py` pattern (proven reference implementation)" but the SDLC invoker is **tightly coupled** to `SprintConstructionOrchestrator`:
- Constructor takes `SprintConstructionOrchestrator` (not generic)
- Uses `ConstructionPhase` enum (not `ContentPhase`)
- Loads prompts from filesystem (`Path.read_text()`) NOT via MCP
- Has handoff protocol specific to sprint construction

The education invoker should:
- Be standalone (no orchestrator dependency)
- Use MCP `get_agent_prompt` (not filesystem reads) -- MCP handles skill injection
- Use `ContentPhase` / `PhaseConfig` from `pipeline.py`
- Skip handoff protocol (pipeline.py handles phase sequencing)

**Impact:** If developers copy the SDLC pattern too closely, they'll create unnecessary coupling or miss MCP integration.

**Fix:** Update plan L1-001 Technical Notes to clarify: "Reference the SDLC invoker for **conceptual flow** (load prompt -> prepare input -> invoke -> parse output -> emit events), but implement as a standalone class using MCP for prompt loading instead of filesystem reads."

---

### Finding 4: IMPORTANT -- `previous_output` is `Optional[dict]`, Not `dict`

**Location:** `pipeline.py:194` + plan L1-001 line 75

The plan defines the invoker signature as:
```python
invoke_phase(config: PhaseConfig, previous_output: dict) -> dict
```

But `pipeline.py:194` initializes `previous_output: Optional[dict[str, Any]] = None` and passes `None` for the first phase (OUTLINE). Line 214:
```python
output_data = phase_handler(config, previous_output)
```

For the OUTLINE phase, `previous_output` will be `None`.

**Impact:** If the invoker only accepts `dict`, the first phase call will crash with a type error or unexpected behavior.

**Fix:** Update the plan's invoker signature to:
```python
invoke_phase(config: PhaseConfig, previous_output: Optional[dict] = None) -> dict
```

And add to L1-001 tests: "Test invoke_phase with previous_output=None (first phase scenario)."

---

### Finding 5: SUGGESTION -- Test Count Alignment

**Location:** Quality gates + plan verification

The plan claims 29 tests total (10 + 6 + 7 + 6). Quality gates reference "29/29 tests passing" in both story-level and cross-cutting gates. This is consistent.

However, the test count for L1-001 (10 tests) covers: MCP load, Anthropic call, JSON parse (valid/invalid/missing), timeout, retry, Event Spine emissions, integration. This is a reasonable but dense count for an 8-point story. Consider whether the retry + timeout tests might each need 2 tests (happy path + edge case), which could push the count to 12. Not a blocker -- just a flag to revisit during implementation.

---

## Verification Results

| Check | Result | Notes |
|-------|--------|-------|
| Plan-to-code alignment | PARTIAL | `phase_handler` interface confirmed, but agent profiles incomplete |
| `PhaseConfig` fields match | PASS | `timeout_seconds`, `retry_count`, `agent_code` all present |
| `PhaseResult` methods match | PASS | `mark_complete()`, `mark_failed()` confirmed |
| Agent profiles have output schemas | FAIL | Jester missing pipeline schema entirely |
| Monkey confidence type | FAIL | Plan says float 0-1, profile says categorical |
| SDLC reference pattern viable | PARTIAL | Conceptual pattern OK, implementation approach differs |
| Test count math | PASS | 10 + 6 + 7 + 6 = 29 |
| No new migrations | PASS | Plan correctly states no DB changes needed |

---

## Summary of Required Fixes

| # | Severity | Finding | Fix |
|---|----------|---------|-----|
| 1 | CRITICAL | Jester profile has no pipeline schema | Add COMPRESS pipeline section to `jester.md` as L1-004 prerequisite |
| 2 | IMPORTANT | Monkey confidence is categorical, not float | Clarify format in plan + adjust tests |
| 3 | IMPORTANT | SDLC invoker is not directly reusable | Clarify "conceptual reference" in plan |
| 4 | IMPORTANT | `previous_output` is Optional | Fix signature + add None test case |
| 5 | SUGGESTION | L1-001 test count may grow | Flag for implementation |

---

## Verdict: APPROVED WITH FIXES

The sprint plan is well-structured with clear stories, proper test requirements, and correct dependency ordering. The 19-point scope is achievable. However, the 4 required fixes above must be applied to the plan before execution begins.

**Recommendation:** Apply fixes #1-#4 to the plan now. Fix #5 can be addressed during implementation.

---

## ADDENDUM: Re-Review for GH-001 Story Addition

**Re-Review Date:** 2026-02-06
**Scope:** Evaluation of new story GH-001 added to Sprint 114 plan after original review

---

### GH-001 Story Analysis

**Story:** Reconcile github-mgr Agent with github Skill (2 pts, P1)

**Story Definition Quality:** WEAK

The story has significant structural and scoping issues:

1. **Vague Acceptance Criteria:**
   - "github-mgr will be much less dense" is not measurable
   - No definition of what "rules and definitions" should move
   - No specification of what stays vs. what moves
   - Missing verification criteria (how to test the reconciliation)

2. **Incomplete Test Requirements:**
   - Story claims "Test Requirements:" but provides NO actual tests
   - Only has an "Execution Order" section (says story can run in parallel)
   - Zero test count means this is untestable as written

3. **Confusing Scope:**
   - User story says "utilize robust and self-improving skills" but story body is about moving content
   - No clear deliverable: is this refactoring content, updating cross-references, or functional changes?
   - "related skills like 'commit'" is mentioned but `commit` skill was deprecated in Sprint 111 (merged into github skill)

---

### Prerequisite File Check: PASS

All four prerequisite files exist and are valid:

| File | Status | Notes |
|------|--------|-------|
| `.anomalon/agents/github-mgr.md` | EXISTS (529 lines, v9) | Canonical agent profile |
| `.claude/agents/github-mgr.md` | EXISTS (529 lines, v9) | Secondary store (duplicate) |
| `.anomalon/skills/github/` | EXISTS | Directory contains `SKILL.md` |
| `.claude/skills/github/` | EXISTS | Directory contains `SKILL.md` |

Both `.anomalon` and `.claude` copies of `github-mgr.md` are identical (529 lines).

Both `.anomalon/skills/github/SKILL.md` and `.claude/skills/github/SKILL.md` exist and appear identical (first 100 lines match).

---

### Risk Assessment

| Risk | Severity | Description |
|------|----------|-------------|
| Scope creep | HIGH | "Reconcile" could mean anything from updating cross-references to major refactoring. 2 points severely underestimates potential work. |
| No testability | CRITICAL | Zero tests specified means no way to verify completion or prevent regressions. |
| Duplicate maintenance | MEDIUM | Both `.anomalon` and `.claude` copies must stay synchronized but story doesn't specify sync mechanism. |
| Stale reference | LOW | Story mentions `commit` skill which was deprecated in Sprint 111 and merged into github skill. |
| CLAUDE.md conflict | MEDIUM | CLAUDE.md states `.anomalon/agents/` is canonical, but story treats both locations as equal. Update strategy unclear. |

---

### Findings

**Finding 6: CRITICAL -- Missing Test Requirements**

GH-001 has **zero tests specified**. The "Test Requirements:" header is followed only by an "Execution Order" section. This violates the sprint's own quality gate: "29/29 tests passing."

**Impact:** No way to verify the reconciliation succeeded or catch regressions.

**Fix:** Add explicit test requirements such as:
- Verify github-mgr agent profile references github skill correctly
- Verify both `.anomalon` and `.claude` copies remain synchronized
- Verify deprecated `commit` skill references are removed
- Verify no duplicate content between agent and skill files

---

**Finding 7: IMPORTANT -- Acceptance Criteria Not Measurable**

"github-mgr will be much less dense" is subjective. What is "less dense"? 50% fewer lines? Specific sections removed? No objective success criteria.

**Impact:** Story cannot be objectively closed. Different implementers could produce wildly different results.

**Fix:** Replace with measurable criteria such as:
- Move sections 4.A-4.K (Atomic Skills List) from github-mgr to github skill
- Reduce github-mgr from 529 lines to ≤350 lines
- Update github-mgr section 8 to reference github skill sections by number
- Verify no content duplication (DRY check)

---

**Finding 8: IMPORTANT -- Scope vs. Points Mismatch**

The story is tagged as 2 points but involves:
- Reading/analyzing 2 agent files (529 lines each)
- Reading/analyzing 2 skill files (content length unknown)
- Making synchronized updates across 4 files
- Ensuring no content duplication
- Maintaining semantic correctness
- Updating cross-references

**Impact:** 2 points assumes trivial work but the scope suggests 5-8 points minimum.

**Fix:** Either:
1. Narrow scope to "Update cross-references only" (keep 2 pts)
2. Re-estimate to 5-8 points for full reconciliation
3. Split into multiple stories (Update agent, Update skill, Sync copies)

---

**Finding 9: SUGGESTION -- Clarify "Reconcile" Intent**

The story doesn't specify what "reconcile" means. Options include:
- Move duplicate content from agent to skill
- Update agent to reference skill sections
- Synchronize `.anomalon` and `.claude` copies
- All of the above

**Impact:** Ambiguity leads to implementation drift.

**Fix:** Add "Key Design Decisions" that explicitly state:
- What content moves from agent to skill
- What content stays in agent (identity, orchestration integration)
- How to handle cross-references
- Sync strategy for `.anomalon` vs `.claude` copies

---

### Updated Verification Results

| Check | Result | Notes |
|-------|--------|-------|
| Prerequisites exist | PASS | All 4 files/directories confirmed |
| Story definition quality | FAIL | Vague acceptance criteria, no tests |
| Test count alignment | FAIL | Story adds 0 tests, breaks "29/29" claim |
| Points vs. scope | FAIL | 2 pts too low for described work |
| Integration with L1-001-004 | PASS | Execution order allows parallel work |

---

### Updated Summary of Required Fixes

| # | Severity | Finding | Fix |
|---|----------|---------|-----|
| 1 | CRITICAL | Jester profile has no pipeline schema | Add COMPRESS pipeline section to `jester.md` as L1-004 prerequisite |
| 2 | IMPORTANT | Monkey confidence is categorical, not float | Clarify format in plan + adjust tests |
| 3 | IMPORTANT | SDLC invoker is not directly reusable | Clarify "conceptual reference" in plan |
| 4 | IMPORTANT | `previous_output` is Optional | Fix signature + add None test case |
| 5 | SUGGESTION | L1-001 test count may grow | Flag for implementation |
| **6** | **CRITICAL** | **GH-001 has no test requirements** | **Add explicit test cases (4-6 tests minimum)** |
| **7** | **IMPORTANT** | **GH-001 acceptance criteria not measurable** | **Replace with objective, measurable criteria** |
| **8** | **IMPORTANT** | **GH-001 scope vs. points mismatch** | **Re-estimate to 5-8 pts or narrow scope** |
| **9** | **SUGGESTION** | **GH-001 "reconcile" intent unclear** | **Clarify what moves, what stays, sync strategy** |

---

### Updated Verdict: APPROVED WITH FIXES (Conditional)

**Original findings 1-5 still apply** and must be addressed.

**GH-001 is WEAK** and requires significant rework before execution. The story is conceptually valid (reducing duplication between agent and skill is good) but the current definition is not sprint-ready.

**Recommendation for GH-001:**

1. **OPTION A (Recommended):** Defer GH-001 to Sprint 115 and use this sprint to properly scope it
2. **OPTION B:** Fix GH-001 now by:
   - Adding 4-6 explicit test cases
   - Replacing vague acceptance criteria with measurable outcomes
   - Re-estimating to 5-8 points OR narrowing scope to match 2 points
   - Clarifying reconciliation strategy in Key Design Decisions

**Recommendation for Sprint 114 overall:**

- If GH-001 is deferred → Sprint 114 verdict: **APPROVED WITH FIXES** (apply fixes #1-#4)
- If GH-001 is fixed per Option B → Sprint 114 verdict: **APPROVED WITH FIXES** (apply fixes #1-#4, #6-#8)
- If GH-001 is kept as-is → Sprint 114 verdict: **BLOCKED** (cannot execute untestable story)

---

*-- Code Review, Sprint 114 Re-Review Addendum (2026-02-06)*
