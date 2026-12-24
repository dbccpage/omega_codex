# Sprint 114: "Wire Pipeline" -- Agent-Pipeline Integration (Layer 1, Part 1)

**Start Date:** 2026-02-06
**Theme:** Wire education pipeline agents to MCP, implement first 3 pipeline phases
**Status:** PLANNING
**Type:** Backend + Infrastructure (Medium-Risk)
**Points:** 24 (cap: 30)

---

## Sprint Goal

> Build the Pipeline Agent Invoker and wire the first 3 education pipeline phases (OUTLINE, EXPAND, COMPRESS) to their assigned agents via MCP. This enables the first half of the content production pipeline to execute end-to-end.

**Context:** Layer 0 (Verification & Conscience) is complete after Sprints 110 + 113. Layer 1 (Agent-Pipeline Integration) wires the 5 education pipeline agents to the existing `EducationPipelineExecutor`. The pipeline infrastructure is solid -- `PhaseExecutor`, `LinearStateMachine`, `PhaseConfig`, `PhaseResult` all exist. Agent profiles are defined. MCP `get_agent_prompt` works. What's missing is the `phase_handler` implementation that actually calls agents.

**Dependency Note:** The epic roadmap originally placed these stories in Sprints 111-112 (as "Hardened Prompts" + "Wire Pipeline"). Due to sprint divergence (Sprint 111 = GitHub Consolidation, Sprint 112 = Agent Teams), Layer 1 starts here. Sprint 114 covers L1-001 + 3 phase implementations. Sprint 115 will cover the remaining phases + E2E test.

---

## Carryover / Prior Work

- Sprint 110: Layer 0 Part 1 (Event Spine, Sentinel Threshold, Calibration Store, Dashboard CLI)
- Sprint 113: Layer 0 Part 2 (Cartographer MCP, Crystallizer, EFF Baseline, Skills Parity)
- `EducationPipelineExecutor` exists in `backend/education/pipeline.py` with full phase progression
- `PhaseExecutor` + `PhaseConfig` + `PhaseResult` in `backend/sdlc/shared/phase_executor.py`
- `AgentInvoker` pattern in `backend/sdlc/agent_invoker.py` (SDLC reference, not education)
- All 5 agent profiles exist: lesson-planner, monkey, jester, pedagogy, cartographer
- MCP `get_agent_prompt` returns fully injected prompts with auto-loaded skills

---

## Sprint Backlog

| Story | Points | Priority | Description |
|-------|--------|----------|-------------|
| L1-001 | 8 | P0 | **Pipeline Agent Invoker** -- Generic `PipelineAgentInvoker` that loads agent via MCP, invokes, captures output |
| L1-002 | 3 | P0 | **OUTLINE Phase** -- Wire `lesson_planner` agent to OUTLINE phase |
| L1-003 | 5 | P1 | **EXPAND Phase (Monkey)** -- Wire `monkey` agent to EXPAND phase |
| L1-004 | 3 | P1 | **COMPRESS Phase (Jester)** -- Wire `jester` agent to COMPRESS phase |
| GH-001 | 5 | P1 | **Reconcile github-mgr Agent with github Skill** -- Remove duplicated operational detail from agent, delegate to skill via cross-references |

**Total: 24 points**

--- 

## Stories

### L1-001: Pipeline Agent Invoker (8 pts, P0)

Generic `PipelineAgentInvoker` that takes a `PhaseConfig`, loads the assigned agent's prompt via MCP (`get_agent_prompt`), prepares phase inputs from previous output, invokes the agent, captures output, and returns `PhaseResult`. Handles timeouts, retries, and BLOB-1/BLOB-2 submission per phase.

**As a** pipeline orchestrator
**I want** a generic agent invoker that executes any pipeline phase by calling the assigned agent
**So that** the education pipeline can run end-to-end with real agent invocations

**New Files:**
- `backend/education/agent_invoker.py` -- `PipelineAgentInvoker` class with `invoke_phase()`, `_load_agent_prompt()`, `_prepare_phase_input()`, `_call_agent()`, `_parse_agent_output()`
- `tests/test_pipeline_agent_invoker.py` -- 10 unit tests

**Modified Files:**
- `backend/education/pipeline.py` -- Wire `PipelineAgentInvoker.invoke_phase` as the `phase_handler` parameter in `run_pipeline()`

**Key Design Decisions:**
- Reference `backend/sdlc/agent_invoker.py` for **conceptual flow** (load prompt -> prepare input -> invoke -> parse output -> emit events), but implement as a standalone class. The SDLC invoker is tightly coupled to `SprintConstructionOrchestrator` and loads prompts from filesystem -- the education invoker uses MCP for prompt loading (which handles skill injection) and takes `PhaseConfig` directly.
- Agent prompt loading: call MCP `get_agent_prompt(agent_name=config.agent_code)` via HTTP to the running MCP server
- Agent invocation: call Anthropic API directly with the loaded system prompt + phase input as user message
- Phase input preparation: read previous phase's `output_file` JSON, extract fields relevant to current phase
- Output parsing: expect JSON from agent, parse into dict, validate required keys per phase
- BLOB integration: emit BLOB-1 (Event Spine `invoke` event) at phase start, BLOB-2 (`complete`/`error`) at phase end with `elapsed_ms`
- Timeout: use `PhaseConfig.timeout_seconds` (default 600s)
- Retry: use `PhaseConfig.retry_count` (default 1)
- Fire-and-forget: BLOB/Event Spine failures don't block phase execution

**Acceptance Criteria:**
- [ ] `PipelineAgentInvoker` class with `invoke_phase(config: PhaseConfig, previous_output: Optional[dict] = None) -> dict`
- [ ] Loads agent prompt via MCP `get_agent_prompt`
- [ ] Calls Anthropic API with system prompt + phase input
- [ ] Parses JSON output from agent response
- [ ] Emits Event Spine events (invoke/complete/error) with call_id and elapsed_ms
- [ ] Handles timeout (raises after `timeout_seconds`)
- [ ] Handles retry (retries `retry_count` times on failure)
- [ ] Returns dict matching phase output schema
- [ ] Integrated as `phase_handler` in `EducationPipelineExecutor.run_pipeline()`
- [ ] 10 tests passing

**Test Requirements:**
- [ ] Test type: unit (mocked MCP + Anthropic API)
- [ ] Test file: `tests/test_pipeline_agent_invoker.py`
- [ ] Coverage target: 90%+ of invoker code
- [ ] **Assertion quality criteria:**
  - [ ] MCP `get_agent_prompt` called with correct agent_code
  - [ ] Anthropic API called with correct system prompt and user message
  - [ ] Output JSON parsing verified (valid JSON, invalid JSON, missing keys)
  - [ ] Timeout behavior tested (mock slow response)
  - [ ] Retry behavior tested (first call fails, second succeeds)
  - [ ] Event Spine emission verified with exact event types
  - [ ] First phase invocation tested with `previous_output=None`
  - [ ] No tautological assertions

---

### L1-002: OUTLINE Phase Implementation (3 pts, P0)

Wire `lesson_planner` agent to the OUTLINE phase. Input: lesson topic + prerequisites + course context. Output: structured lesson outline (sections, learning objectives, duration estimates). This is the first real agent-driven pipeline phase.

**As a** content producer
**I want** the OUTLINE phase to invoke lesson_planner and produce a structured outline
**So that** subsequent pipeline phases have a well-defined starting point

**New Files:**
- `backend/education/phases/outline.py` -- `prepare_outline_input()`, `validate_outline_output()`
- `tests/test_phase_outline.py` -- 6 unit tests

**Key Design Decisions:**
- Input preparation: build JSON with `topic`, `prerequisites`, `course_context`, `target_audience`, `style_guide` from pipeline configuration
- Output validation: verify required keys (`lesson_title`, `learning_objectives`, `sections`) present
- Each section must have: `section_title`, `duration_minutes`, `learning_objectives`, `hook_angle`
- Bloom's level validation: each learning objective must specify a Bloom's taxonomy level
- Write output to `01_outline.json` in pipeline working directory

**Acceptance Criteria:**
- [ ] `prepare_outline_input()` builds correct input dict for lesson_planner
- [ ] `validate_outline_output()` checks required keys and structure
- [ ] Output contains `lesson_title`, `learning_objectives[]`, `sections[]`
- [ ] Each section has `section_title`, `duration_minutes`, `learning_objectives`, `hook_angle`
- [ ] Learning objectives include Bloom's taxonomy level
- [ ] Output written to `01_outline.json`
- [ ] 6 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_phase_outline.py`
- [ ] Coverage target: 90%+
- [ ] **Assertion quality criteria:**
  - [ ] Input preparation tested with known topic/prerequisites
  - [ ] Output validation tested with valid, invalid, and partial outputs
  - [ ] Missing required keys detected and reported
  - [ ] Bloom's level validation tested
  - [ ] No tautological assertions

---

### L1-003: EXPAND Phase -- Monkey (5 pts, P1)

Wire `monkey` agent to the EXPAND phase. Input: lesson outline from OUTLINE phase. Output: expansive first draft of all sections. High temperature, creative, verbose. Monkey receives the outline and produces full content drafts with hooks, analogies, thought experiments, and claims.

**As a** content producer
**I want** the EXPAND phase to invoke Monkey and produce a rich first draft
**So that** subsequent phases have abundant material to compress and refine

**New Files:**
- `backend/education/phases/expand.py` -- `prepare_expand_input()`, `validate_expand_output()`
- `tests/test_phase_expand.py` -- 7 unit tests

**Key Design Decisions:**
- Input: read `01_outline.json`, extract sections + learning objectives
- Output structure: `expanded_sections[]` with `content_draft` (markdown), `hooks`, `analogies`, `thought_experiments`, `visual_proof_suggestions`, `claims[]` (with confidence), `exercises_draft`, `word_count`
- Coverage metric: every section in outline must appear in expanded output
- Claims tracking: each claim gets a confidence level (`high|medium|low` per monkey.md schema). Validation maps to numeric: high=0.8, medium=0.5, low=0.2 for downstream Cartographer use.
- Temperature: agent profile sets 1.0 (unconstrained expansion)
- Write output to `02_expanded.json`

**Acceptance Criteria:**
- [ ] `prepare_expand_input()` reads `01_outline.json` and extracts sections
- [ ] `validate_expand_output()` checks all sections expanded
- [ ] Output contains `expanded_sections[]` with required fields
- [ ] Each section has `content_draft`, `hooks`, `claims[]`
- [ ] Claims include `confidence` level (`high|medium|low`), mapped to numeric (0.8/0.5/0.2)
- [ ] Coverage: every outline section appears in expanded output
- [ ] Output written to `02_expanded.json`
- [ ] 7 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_phase_expand.py`
- [ ] Coverage target: 90%+
- [ ] **Assertion quality criteria:**
  - [ ] Input preparation from known outline tested
  - [ ] Section coverage validation tested (all sections, missing section, extra section)
  - [ ] Claims confidence validated (accepts `high|medium|low`, maps to numeric)
  - [ ] Output structure fully verified
  - [ ] No tautological assertions

---

### L1-004: COMPRESS Phase -- Jester (3 pts, P1)

Wire `jester` agent to the COMPRESS phase. Input: Monkey's expanded draft. Output: attacked, mocked, compressed draft. Jester red-teams the content for factual errors, logical fallacies, and unnecessary fluff. Produces an attack report alongside the compressed output.

**As a** content producer
**I want** the COMPRESS phase to invoke Jester and produce a tighter, verified draft
**So that** only rigorous, well-supported content proceeds to validation

**New Files:**
- `backend/education/phases/compress.py` -- `prepare_compress_input()`, `validate_compress_output()`
- `tests/test_phase_compress.py` -- 6 unit tests

**Prerequisite:** Update `.anomalon/agents/jester.md` to add a pipeline section with COMPRESS phase role, input/output JSON schema, and `03_compressed.json` output spec. Currently the Jester profile only describes the organizational hubris detection role and has no pipeline output schema. Without this update, `get_agent_prompt("jester")` will NOT instruct the agent to produce COMPRESS output.

**Key Design Decisions:**
- Input: read `02_expanded.json`, extract expanded sections + claims
- Jester dual-role: pipeline context distinguishes content compression from org hubris detection. Include `phase_context: "education_pipeline_compress"` in input.
- Output structure: `compressed_sections[]` with `content` (markdown, shorter than input), `attacks[]` (factual errors, logic gaps, fluff removed), `word_count`, plus `attack_report` with `total_attacks`, `severity_breakdown`, `compression_ratio`
- Compression metric: output word count < input word count
- Write output to `03_compressed.json`

**Acceptance Criteria:**
- [ ] `prepare_compress_input()` reads `02_expanded.json` and extracts sections + claims
- [ ] `validate_compress_output()` checks compression occurred
- [ ] Output contains `compressed_sections[]` and `attack_report`
- [ ] Each section has `content`, `attacks[]`, `word_count`
- [ ] `attack_report` has `total_attacks`, `severity_breakdown`, `compression_ratio`
- [ ] Compression: output total word count < input total word count
- [ ] Output written to `03_compressed.json`
- [ ] 6 tests passing

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_phase_compress.py`
- [ ] Coverage target: 90%+
- [ ] **Assertion quality criteria:**
  - [ ] Input preparation from known expanded output tested
  - [ ] Compression validation tested (smaller output, same output, larger output)
  - [ ] Attack report structure verified
  - [ ] Phase context includes "education_pipeline_compress"
  - [ ] No tautological assertions

---

### GH-001: Reconcile github-mgr Agent with github Skill (5 pts, P1)

**As a** devops manager
**I want** the github-mgr agent profile to delegate operational detail to the github skill
**So that** the agent defines identity and orchestration integration while the skill owns operational procedures, eliminating content duplication

**New Files:**
None

**Prerequisite:**
- File exists: `.anomalon/agents/github-mgr.md` (529 lines, v9)
- File exists: `.claude/agents/github-mgr.md` (529 lines, v9 -- identical copy)
- File exists: `.anomalon/skills/github/SKILL.md`
- File exists: `.claude/skills/github/SKILL.md`

**Overlap Analysis (performed during Sprint 114 review):**

The agent (529 lines) duplicates content that already exists in the skill (1252 lines):

| Agent Section | Lines | Skill Equivalent | Action |
|---------------|-------|------------------|--------|
| 1. Role Definition | 1-19 | None | KEEP in agent |
| 2. Core Philosophy | 20-32 | None | KEEP in agent |
| 3. Orchestration Integration | 33-84 | None (OE-specific) | KEEP in agent |
| **4. Atomic Skills List (A-K)** | **85-198** | **Skill sections 1-10 (detailed commands)** | **REMOVE from agent, add cross-ref** |
| **5. Constraints & Safety** | **209-284** | **Skill "Constraints" + "Commit Constraints" + "Push Constraints"** | **REMOVE from agent, add cross-ref** |
| **6. Workflow Examples** | **293-345** | **Skill "Recovery Playbooks" 1-10 (more detailed)** | **REMOVE from agent, add cross-ref** |
| **7. Error Recovery Playbooks** | **347-381** | **Skill playbooks 1-8 + decision tree** | **REMOVE from agent, add cross-ref** |
| 8. Skills Reference | 383-389 | N/A | KEEP (update cross-ref) |
| **9. Self-Improvement Loop** | **391-435** | **Skill "Self-Improvement Loop" section** | **REMOVE from agent, add cross-ref** |
| 10. Clean Architecture | 446-502 | None (architecture-specific) | KEEP in agent |
| 11. Related Documents | 504-512 | None | KEEP in agent |
| 12. Deprecation Notice | 514-528 | None | KEEP in agent |

**Key Design Decisions:**
- Agent retains: identity (sections 1-3), architecture position (10), related docs (11), deprecation (12)
- Agent removes: operational detail (sections 4-7, 9) that duplicates skill content
- Agent adds: cross-reference section pointing to skill for operational procedures
- Skill adds: nothing new (already has all content in more evolved form)
- Both `.anomalon/` and `.claude/` copies must be updated identically
- Agent version bumps from v9 to v10

**Acceptance Criteria:**
- [ ] github-mgr agent reduced from 529 lines to <= 280 lines
- [ ] Sections 4 (Atomic Skills), 5 (Constraints), 6 (Workflows), 7 (Recovery), 9 (Self-Improvement) removed from agent
- [ ] New "Operational Reference" section added to agent pointing to `.claude/skills/github/SKILL.md`
- [ ] Agent version bumped to v10 in frontmatter
- [ ] `.anomalon/agents/github-mgr.md` and `.claude/agents/github-mgr.md` are identical after update
- [ ] No content lost: every removed section has a more detailed equivalent in the skill
- [ ] Skill `SKILL.md` "Agent Reference" section still correctly references github-mgr
- [ ] Deprecated `commit` skill references removed (already merged into github skill in Sprint 111)

**Test Requirements:**
- [ ] Test type: verification (no code tests -- content-only change)
- [ ] Verification method: manual diff and checklist
- [ ] Verification checklist:
  - [ ] Agent line count <= 280 (measure with `wc -l`)
  - [ ] Agent sections 1-3, 8, 10-12 preserved verbatim
  - [ ] Agent sections 4-7, 9 replaced with cross-references
  - [ ] `.anomalon/` and `.claude/` agent copies are byte-identical (`diff` returns 0)
  - [ ] Skill "Agent Reference" section still says `github-mgr`
  - [ ] No broken cross-references (all referenced sections exist in skill)

## Execution Order

```
SEQUENTIAL (each builds on prior):
  L1-001 (Pipeline Agent Invoker) -- core infrastructure, everything depends on this
  L1-002 (OUTLINE Phase) -- first phase, validates invoker works
  L1-003 (EXPAND Phase/Monkey) -- second phase, reads outline output
  L1-004 (COMPRESS Phase/Jester) -- third phase, reads expanded output
PARALLEL
  GH-001 Run whenever
```

---

## Pre-Sprint Discovery Checklist

| Story | Discovery Check | Result | Action |
|-------|-----------------|--------|--------|
| L1-001 | `backend/education/pipeline.py` exists | EXISTS (~200 lines) | Wire invoker as phase_handler |
| L1-001 | `backend/sdlc/agent_invoker.py` exists | EXISTS (~150 lines) | Reference pattern, don't reuse |
| L1-001 | `PhaseConfig` / `PhaseResult` exist | EXISTS in phase_executor.py | Use directly |
| L1-001 | MCP `get_agent_prompt` works | EXISTS in agent_handlers.py | Call via HTTP |
| L1-002 | lesson-planner.md agent profile | EXISTS | Has input/output JSON schema |
| L1-003 | monkey.md agent profile | EXISTS | Has input/output JSON schema |
| L1-004 | jester.md agent profile | EXISTS (org role only) | **Missing pipeline schema** -- must add COMPRESS output schema before L1-004 |
| All | `backend/education/phases/` directory | NOT FOUND | Create during execution |
| All | Phase output Pydantic models | NOT FOUND | Not needed yet (raw dicts) |

---

## Risk Assessment

| Risk | Likelihood | Mitigation |
|------|------------|------------|
| Agent output not valid JSON | High | JSON parsing with fallback extraction (search for JSON block in response); retry on parse failure |
| MCP server not running during tests | Medium | All tests mock MCP calls; integration test deferred to L1-007 |
| Anthropic API rate limiting | Medium | Retry with exponential backoff; test with mocked responses |
| Agent output missing required keys | Medium | Validation functions per phase; clear error messages for missing fields |
| Jester dual-role confusion | Low | Phase context in input clearly identifies content compression role |
| Phase output file I/O errors | Low | Standard Path operations; test with tmp directories |

---

## File Summary

### New Files (8)

| File | Story | Purpose |
|------|-------|---------|
| `backend/education/agent_invoker.py` | L1-001 | PipelineAgentInvoker class |
| `backend/education/phases/__init__.py` | L1-002 | Phases package init |
| `backend/education/phases/outline.py` | L1-002 | OUTLINE phase input/output |
| `backend/education/phases/expand.py` | L1-003 | EXPAND phase input/output |
| `backend/education/phases/compress.py` | L1-004 | COMPRESS phase input/output |
| `tests/test_pipeline_agent_invoker.py` | L1-001 | Invoker unit tests (10) |
| `tests/test_phase_outline.py` | L1-002 | OUTLINE phase tests (6) |
| `tests/test_phase_expand.py` | L1-003 | EXPAND phase tests (7) |
| `tests/test_phase_compress.py` | L1-004 | COMPRESS phase tests (6) |

### Modified Files (2)

| File | Story | Change |
|------|-------|--------|
| `backend/education/pipeline.py` | L1-001 | Wire `PipelineAgentInvoker.invoke_phase` as `phase_handler` |
| `.anomalon/agents/jester.md` | L1-004 | Add pipeline COMPRESS section with input/output JSON schema |

---

## Schema Note

- No new DB tables or migrations needed
- Event Spine events used: `invoke`, `complete`, `error` (already valid observation types)
- Phase output files stored in pipeline working directory (not DB)

---

## Verification Plan

| Check | Command | Expected |
|-------|---------|----------|
| Ruff lint | `ruff check backend/education/ tests/test_pipeline_agent_invoker.py tests/test_phase_*.py` | 0 errors |
| pytest (sprint) | `pytest tests/test_pipeline_agent_invoker.py tests/test_phase_outline.py tests/test_phase_expand.py tests/test_phase_compress.py -k "not integration"` | 29/29 passed |
| Total new tests | -- | 29 |

---

## Remaining Layer 1 Stories (Sprint 115)

| Story | Points | Description | Depends On |
|-------|--------|-------------|------------|
| L1-005 | 3 | VALIDATE Phase (Pedagogy) | L1-001 |
| L1-006 | 5 | VERIFY Phase (Cartographer) | L0-002, L1-001 |
| L1-007 | 3 | Pipeline E2E Test | L1-002 through L1-006 |
| L1-008 | 3 | Pipeline Resume & Recovery | L1-007 |

Sprint 115 will complete Layer 1 (14 pts) and unblock Layer 2 (Quality Gates).
