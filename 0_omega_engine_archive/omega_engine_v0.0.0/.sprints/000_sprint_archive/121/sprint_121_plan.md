# Sprint 121 Plan: "Scale & Shield" (Tiered Inference & Active Defense)

## Sprint Goal

Operationalize the **Tiered Inference Architecture** (Tier 1 Router + Tier 2 Local Reasoning) to reduce token costs by ~90%, and wire the **Cognition Defender** to convert the SBE from passive logging to active blocking of hallucinations.

**Capacity:** 24 points (4 stories)
**Branch:** `sprint-121`

---

## Pre-Flight Status

### PREREQUISITE: Sprint 120 Must Be Committed First

**Sprint 120 SBE code exists in the working tree on `sprint-120` branch but has NOT been committed or merged.**

The SBE files (`sbe.py`, `sbe_embedder.py`, `sbe_detector.py`, `sbe_dispatcher.py`) and their tests are present on disk and importable, but are untracked by git. Before Sprint 121 execution:

1. Sprint 120 work must be committed to `sprint-120` branch
2. Sprint 120 PR must be created and merged to `main`
3. Sprint 121 branch (`sprint-121`) must be created from `main` after the merge

**If Sprint 120 is NOT committed first**, STORY-121-003 (Cognition Defender) cannot proceed -- it depends on `BreakDetector`, `CognitiveState`, and `HilbertMapper`.

### Sprint 120 Foundation (What We Build On)

Sprint 120 delivered the complete Symmetry Breaking Engine (uncommitted, in working tree):

| Artifact | File | Status |
|----------|------|--------|
| SBE Core Engine | `backend/engines/sbe.py` | COMPLETE (226 lines) -- **UNCOMMITTED** |
| Hilbert Space Mapper | `backend/engines/sbe_embedder.py` | COMPLETE (HilbertMapper, MockHilbertMapper) -- **UNCOMMITTED** |
| Break Detector | `backend/engines/sbe_detector.py` | COMPLETE (BreakReport, detect_divergence, BreakDetector) -- **UNCOMMITTED** |
| Async Dispatcher | `backend/engines/sbe_dispatcher.py` | COMPLETE (SBEDispatcher with TaskGroup) -- **UNCOMMITTED** |
| 54 SBE tests | `tests/test_sbe*.py` | PASSING -- **UNCOMMITTED** |

### Sprint 119 Foundation (Also Required)

| Artifact | File | Status |
|----------|------|--------|
| DiamondPressEngine | `backend/engines/diamond_press.py` | COMPLETE (289 lines) |
| Lambda Commit Protocol | `backend/engines/lambda_commit.py` | COMPLETE |
| Diamond Auditor | `backend/engines/diamond_audit.py` | COMPLETE |
| Cartographer Schemas | `backend/engines/schemas/cartographer_schemas.py` | COMPLETE |
| Symmetry Hunter Schemas | `backend/engines/schemas/symmetry_hunter_schemas.py` | COMPLETE |
| 71 tests | `tests/test_diamond_*.py`, `tests/test_lambda_commit.py`, `tests/test_cartographer_schemas.py` | PASSING |

### Existing Integration Surface

| Component | Key Interface | Sprint 121 Relevance |
|-----------|--------------|---------------------|
| `Engine` base class | `async process(EngineInput) -> EngineOutput` | All new engines subclass this |
| `EngineRegistry` | `register()`, `get()`, `call_engine()` | Router + Local Inference register here |
| `WarEngine` | `epistemic_score`, `detect_exploitation` | Cognition Defender wires into this |
| `SBEConfig` | `distance_threshold`, `coherence_threshold`, `entropy_threshold` | Defender thresholds derive from here |
| `detect_divergence()` | `(prior, new_claim, mapper, config) -> BreakReport` | Core detection function Defender wraps |
| `BreakReport` | `distance`, `violated`, `break_type`, `evidence` | Defender decision input |
| `DiamondPressConfig` | `task_description`, `max_iterations`, `quality_threshold` | Content Adapter extends config |
| `PipelineAgentInvoker` | `invoke_phase(PhaseConfig, previous_output)` | Diamond Press agent calls |

---

## ADR-121-001: Tiered Inference Replaces Original Epic Sprint 121 Stories

**Context:** The epic planned Sprint 121 as SBE-004 (5pts) + L10-008 (3pts) + L9-003 (5pts) + L9-004 (5pts) = 18pts. The tiered inference planning documents in `.anomalon/sprints/121/` and `.gemini/antigravity/brain/` argue for prioritizing economic viability infrastructure.

**Decision:** Replace original 4 stories with 4 stories focused on Tiered Inference + Cognition Defender. L10-008, L9-003, L9-004 deferred to Sprint 122+.

**Rationale:**
1. Sprint 119 proved Tier 0 code generation (Diamond Press). Sprint 120 proved truth detection (SBE). Sprint 121 must make both *economically viable* via local inference.
2. SBE-004 (Cognition Defender) is retained as STORY-121-003 -- it is the natural next step for SBE.
3. L9-003/L9-004 (UOW Decomp, Parallel States) are deferred -- they are parallelism infrastructure, less urgent than cost reduction.
4. L10-008 (Blackrod EFF Enforcement) deferred -- EFF is already tracked manually; enforcement can wait.
5. Diamond Press Content Adapter (STORY-121-004) added to enable text workloads, unblocking Lesson 003+ production.

| Original Epic Story | Sprint 121 Replacement |
|---|---|
| SBE-004: Cognition Defender (5pts) | STORY-121-003 (5pts) |
| L10-008: Blackrod EFF Enforcement (3pts) | DEFERRED to Sprint 122+ |
| L9-003: UOW Decomposition (5pts) | DEFERRED to Sprint 122+ |
| L9-004: Parallel Workflow States (5pts) | DEFERRED to Sprint 122+ |
| (NEW) Task Router | STORY-121-001 (8pts) |
| (NEW) Local Inference Provider | STORY-121-002 (8pts) |
| (NEW) Diamond Press Content Adapter | STORY-121-004 (3pts) |

---

## Risk Mitigations

### RISK-001: httpx Dependency (Ollama HTTP Client)

**Status: RESOLVED** -- `httpx>=0.24.0` is already listed in `pyproject.toml` (line 23 and 35) and `requirements.txt` (line 17). No action needed during Sprint 121.

### RISK-002: CognitiveState Numpy Serialization Contract

**Problem:** `CognitiveState.hilbert_point` is a `numpy.ndarray`. The Cognition Defender's `process(EngineInput)` method receives input as a dict, so the `CognitiveState` must be serialized/deserialized across the engine boundary.

**Decision:** The Cognition Defender will accept TWO input modes:

1. **Direct mode** (internal use): `defend(prior: CognitiveState, new_claim: str)` -- accepts the Python object directly. Used when the Defender is called programmatically within the same process.

2. **Engine mode** (via `process()`): Accepts a dict with:
   ```python
   {
       "prior_state": {
           "hilbert_point": list[float],  # numpy array as list
           "coherence": float,
           "entropy": float,
           "symmetry_group": str,
           "agent_id": str,
           "timestamp": str  # ISO 8601
       },
       "new_claim": str,
       "agent_id": str
   }
   ```
   The engine reconstructs `CognitiveState` from the dict, converting `hilbert_point` back to `np.array()`.

**Serialization helper:** Add `cognitive_state_to_dict(state: CognitiveState) -> dict` and `dict_to_cognitive_state(d: dict) -> CognitiveState` utility functions in `cognition_defender.py`.

### RISK-003: `__init__.py` Merge Coordination

**Problem:** All 4 stories add imports to `backend/engines/__init__.py`. If implemented in parallel, edits will conflict.

**Decision:** Use a single atomic edit at the end of implementation:
1. Implement all 4 engine modules independently (no `__init__.py` edits during story work)
2. After all 4 stories pass their isolated tests, apply ONE combined edit to `__init__.py`
3. This edit adds all 4 imports and `__all__` entries in a single commit

**Expected final `__init__.py` additions:**
```python
from backend.engines.task_router import TaskRouterEngine
from backend.engines.local_inference import LocalInferenceEngine
from backend.engines.cognition_defender import CognitionDefender
from backend.engines.diamond_press_content import ContentPressAdapter
```

---

## Stories

### STORY-121-001: Task Router (Tier 1 Micro-Model) (8 pts, P0)

**As a** system architect
**I want** a task router that classifies incoming work by complexity and recommends an inference tier
**So that** simple tasks bypass expensive Tier 3 (Claude) and route to free local models

**New files:**
- `backend/engines/task_router.py` -- TaskRouterEngine, TaskMetadata, TierRecommendation, TaskRouterConfig
- `tests/test_task_router.py` -- 12+ tests

**Modified files:**
- `backend/engines/__init__.py` -- Add TaskRouterEngine export

**Key patterns reused:**
- Subclasses `Engine` (ADR-034-001) from `backend/engines/base.py`
- Uses `InMemoryEventStore` from `backend/engine_lib/events/sprint_events.py`
- Follows `EngineInput`/`EngineOutput` contract

**Design:**

The Task Router operates in two modes:
1. **Heuristic mode (default):** Rule-based classification using task metadata (keyword analysis, token count, presence of code, risk level). No model required. Deterministic and testable.
2. **Model mode (optional):** Wraps an Ollama endpoint (Qwen2.5-0.5B) for more nuanced classification. Falls back to heuristic mode if Ollama is unavailable.

**Acceptance Criteria:**
- [ ] `TaskMetadata` (frozen dataclass): task_description (str), token_estimate (int), has_code (bool), risk_level (str: "low"/"medium"/"high"), domain (str), complexity_signals (list[str])
- [ ] `TierRecommendation` (frozen dataclass): recommended_tier (int: 1/2/3), confidence (float 0-1), reasoning (str), fallback_tier (int)
- [ ] `TaskRouterConfig` (frozen dataclass): ollama_base_url (str, default "http://localhost:11434"), model_name (str, default "qwen2.5:0.5b"), use_model (bool, default False), complexity_threshold (float, default 0.6), risk_escalation (bool, default True)
- [ ] `TaskRouterEngine` subclasses `Engine`, name = "task_router"
- [ ] `process(EngineInput)` accepts dict with `task_description` + optional metadata fields
- [ ] Heuristic classifier: keyword-based complexity scoring (code keywords, reasoning keywords, creative keywords)
- [ ] Risk escalation: risk_level "high" always recommends Tier 3 regardless of complexity
- [ ] Token budget: tasks > 2000 tokens escalate to Tier 3
- [ ] Model-based classifier: calls Ollama `/api/generate` with structured JSON output prompt
- [ ] Graceful degradation: if Ollama unreachable, falls back to heuristic mode
- [ ] Registered in `backend/engines/__init__.py`
- [ ] Events emitted for each classification

**Test Requirements:**
- [ ] `tests/test_task_router.py`, minimum 12 tests
- [ ] Heuristic mode: simple task -> Tier 2
- [ ] Heuristic mode: complex reasoning task -> Tier 3
- [ ] Heuristic mode: code with high risk -> Tier 3
- [ ] Heuristic mode: short text task -> Tier 1
- [ ] Risk escalation override test
- [ ] Token budget escalation test
- [ ] Model mode with mocked Ollama response
- [ ] Graceful fallback when Ollama unreachable (mocked)
- [ ] Config defaults validated
- [ ] EngineOutput structure validated
- [ ] Invalid input handling
- [ ] TierRecommendation confidence bounds [0, 1]

---

### STORY-121-002: Local Inference Provider (Tier 2 Integration) (8 pts, P0)

**As a** system architect
**I want** a local inference engine that wraps Ollama/vLLM endpoints for reasoning, summarization, and code generation
**So that** 80% of logic loops run for $0.00 on local hardware instead of consuming Claude tokens

**New files:**
- `backend/engines/local_inference.py` -- LocalInferenceEngine, LocalInferenceConfig, InferenceTask, InferenceResult
- `tests/test_local_inference.py` -- 14+ tests

**Modified files:**
- `backend/engines/__init__.py` -- Add LocalInferenceEngine export

**Design:**

The Local Inference Engine provides three capabilities:
1. `local_reason(context)` -- Logic/reasoning using DeepSeek-R1-Distill-Llama-8B
2. `local_summarize(text)` -- Summarization using SmolLM2 or Qwen2.5-0.5B
3. `local_code(spec)` -- Code drafting using DeepSeek-Coder or Llama-3.1-8B

Each wraps Ollama's `/api/generate` or `/api/chat` endpoint. The engine handles:
- Connection pooling via `httpx.AsyncClient`
- Timeout management (configurable per-task)
- Retry with exponential backoff (max 3 retries)
- Graceful degradation: if Ollama unavailable, returns structured failure (never crashes)

**Acceptance Criteria:**
- [ ] `LocalInferenceConfig` (frozen dataclass): ollama_base_url (str, default "http://localhost:11434"), reason_model (str, default "deepseek-r1:8b"), summarize_model (str, default "qwen2.5:0.5b"), code_model (str, default "deepseek-coder:6.7b"), default_timeout (float, default 120.0), max_retries (int, default 3)
- [ ] `InferenceTask` (frozen dataclass): task_type (str: "reason"/"summarize"/"code"), prompt (str), context (dict, optional), temperature (float, default 0.7), max_tokens (int, default 2048)
- [ ] `InferenceResult` (frozen dataclass): text (str), model_used (str), tokens_generated (int), latency_ms (float), success (bool), error (str | None)
- [ ] `LocalInferenceEngine` subclasses `Engine`, name = "local_inference"
- [ ] `process(EngineInput)` dispatches to appropriate capability based on `task_type`
- [ ] `_call_ollama()` internal method: POST to Ollama API, parse streaming/non-streaming response
- [ ] Retry logic with exponential backoff on connection errors
- [ ] Timeout per request (configurable)
- [ ] Health check method: `check_ollama_health()` -> bool (GET `/api/tags`)
- [ ] Model availability check: verify requested model is pulled
- [ ] Registered in `backend/engines/__init__.py`
- [ ] Events emitted per inference call

**Test Requirements:**
- [ ] `tests/test_local_inference.py`, minimum 14 tests
- [ ] `local_reason` with mocked Ollama response
- [ ] `local_summarize` with mocked Ollama response
- [ ] `local_code` with mocked Ollama response
- [ ] Timeout handling (mocked slow response)
- [ ] Retry logic (mocked transient failure then success)
- [ ] Graceful degradation (Ollama unreachable)
- [ ] Health check success (mocked)
- [ ] Health check failure (mocked)
- [ ] Config defaults validated
- [ ] InferenceResult structure validated
- [ ] Invalid task_type handling
- [ ] Max retries exhausted
- [ ] Token count tracking
- [ ] Latency measurement

---

### STORY-121-003: Cognition Defender (Active Shield) (5 pts, P0)

**As a** system architect
**I want** a Cognition Defender that actively blocks hallucinations detected by the SBE
**So that** the system stops lies in real-time instead of just observing them

**New files:**
- `backend/engines/cognition_defender.py` -- CognitionDefender, DefenseConfig, DefenseVerdict, ThreatClassification
- `tests/test_cognition_defender.py` -- 12+ tests

**Modified files:**
- `backend/engines/__init__.py` -- Add CognitionDefender export

**Design:**

The Cognition Defender sits between the SBE's detection output and the workflow engine. It:
1. Receives a `CognitiveState` (prior) and a new claim
2. Runs `detect_divergence()` from `sbe_detector.py`
3. Classifies the threat level
4. Returns a `DefenseVerdict`: ALLOW, CHALLENGE, or BLOCK
5. On BLOCK: emits a rejection event and returns structured error
6. On CHALLENGE: flags for human review, allows with warning

Integration points:
- Uses `BreakDetector` from `backend/engines/sbe_detector.py`
- Uses `HilbertMapper`/`MockHilbertMapper` from `backend/engines/sbe_embedder.py`
- Uses `WarEngine` via `call_engine()` for epistemic scoring of the new claim
- Uses `CognitiveState` and `SBEConfig` from `backend/engines/sbe.py`

**Acceptance Criteria:**
- [ ] `DefenseConfig` (frozen dataclass): distance_threshold (float, default 2.0), coherence_floor (float, default 0.3), entropy_ceiling (float, default 4.0), auto_block_types (list[str], default ["orthogonal_jump", "coherence_collapse"]), challenge_types (list[str], default ["entropy_spike", "adversarial_drift"]), epistemic_floor (float, default 0.4)
- [ ] `ThreatClassification` enum: NONE, LOW, MEDIUM, HIGH, CRITICAL
- [ ] `DefenseVerdict` (frozen dataclass): action (str: "allow"/"challenge"/"block"), threat_level (ThreatClassification), break_report (BreakReport | None), epistemic_score (float | None), reasoning (str), recommended_action (str)
- [ ] `CognitionDefender` subclasses `Engine`, name = "cognition_defender"
- [ ] `process(EngineInput)` accepts dict with `prior_state` (dict with hilbert_point as list[float], coherence, entropy, symmetry_group, agent_id, timestamp), `new_claim` (str), `agent_id` (str) -- see RISK-002 serialization contract
- [ ] `defend(prior: CognitiveState, new_claim: str)` -> DefenseVerdict (core method, direct Python object API)
- [ ] `cognitive_state_to_dict(state: CognitiveState) -> dict` utility function (numpy array -> list)
- [ ] `dict_to_cognitive_state(d: dict) -> CognitiveState` utility function (list -> numpy array)
- [ ] Uses `BreakDetector` for divergence detection
- [ ] Uses `WarEngine` (via registry) for epistemic scoring when available
- [ ] Threat classification logic:
  - CRITICAL: orthogonal_jump with distance > 2x threshold
  - HIGH: coherence_collapse or orthogonal_jump
  - MEDIUM: entropy_spike or adversarial_drift with distance > threshold
  - LOW: adversarial_drift with distance near threshold (0.8-1.0x)
  - NONE: no violation detected
- [ ] Action mapping:
  - BLOCK: threat_level in {CRITICAL, HIGH} AND break_type in auto_block_types
  - CHALLENGE: threat_level == MEDIUM OR break_type in challenge_types
  - ALLOW: threat_level in {NONE, LOW}
- [ ] Events emitted: defense_start, defense_complete (with verdict)
- [ ] Registered in `backend/engines/__init__.py`

**Test Requirements:**
- [ ] `tests/test_cognition_defender.py`, minimum 12 tests
- [ ] Clean pass (no divergence) -> ALLOW
- [ ] Minor drift -> ALLOW (LOW threat)
- [ ] Adversarial drift exceeding threshold -> CHALLENGE
- [ ] Entropy spike -> CHALLENGE
- [ ] Coherence collapse -> BLOCK
- [ ] Orthogonal jump -> BLOCK
- [ ] Critical orthogonal jump (2x threshold) -> BLOCK with CRITICAL
- [ ] Epistemic score integration (mocked WarEngine)
- [ ] Graceful handling when WarEngine unavailable
- [ ] Config defaults validated
- [ ] DefenseVerdict structure validated
- [ ] Event emission verified
- [ ] CognitiveState round-trip serialization (to_dict -> from_dict)
- [ ] process() with serialized CognitiveState dict input

---

### STORY-121-004: Diamond Press Content Adapter (3 pts, P1)

**As a** content producer
**I want** the Diamond Press to handle text/content workloads in addition to code
**So that** lesson content (Lesson 003+) can be produced through the Monkey->Jester->Pedagogy loop

**New files:**
- `backend/engines/diamond_press_content.py` -- ContentPressConfig, ContentPressAdapter
- `tests/test_diamond_press_content.py` -- 8+ tests

**Design:**

The Content Adapter wraps `DiamondPressEngine` with content-specific configuration:
1. Replaces code-focused agents with content-focused agent codes
2. Adjusts quality thresholds for text (higher quality bar: 0.85 vs 0.8)
3. Adds content-specific phase hooks (e.g., pedagogy validation, LaTeX check)
4. Maps Diamond Press output to content schemas (markdown, sections, learning objectives)

The adapter does NOT duplicate the engine -- it composes it with content-specific config and pre/post-processing.

**Acceptance Criteria:**
- [ ] `ContentPressConfig` (frozen dataclass): extends/wraps DiamondPressConfig with: content_type (str: "lesson"/"blog_post"/"explainer"), target_audience (str), prerequisites (list[str]), learning_objectives (list[str]), quality_threshold (float, default 0.85), max_word_count (int, default 5000)
- [ ] `ContentPressAdapter` class with:
  - `__init__(config: ContentPressConfig, invoker, event_store)` -- creates internal DiamondPressEngine
  - `produce_content(topic: str) -> ContentResult` -- orchestrates the Diamond Press for text
  - `_prepare_content_input(topic, config) -> EngineInput` -- builds content-specific input
  - `_post_process(engine_output) -> ContentResult` -- extracts text, validates word count
- [ ] `ContentResult` (frozen dataclass): content (str), word_count (int), iteration_count (int), quality_score (float), content_type (str), metadata (dict)
- [ ] Agent code mapping: expand -> "monkey", prune -> "jester", compress -> "pedagogy" (not sentinel -- pedagogy compresses content), audit -> "cartographer"
- [ ] Word count validation in post-processing
- [ ] Events emitted per content production run

**Test Requirements:**
- [ ] `tests/test_diamond_press_content.py`, minimum 8 tests
- [ ] Content config creation with defaults
- [ ] Lesson content production (mocked agents)
- [ ] Blog post content production (mocked agents)
- [ ] Word count enforcement
- [ ] Quality threshold respected
- [ ] Agent code mapping verified
- [ ] ContentResult structure validated
- [ ] Post-processing extracts content correctly

---

## Execution Strategy

```
Pre-Sprint Gate (BLOCKING):
  1. Commit Sprint 120 SBE files to sprint-120 branch
  2. Create Sprint 120 PR and merge to main
  3. Create sprint-121 branch from updated main

Batch 0 (Independent, parallel -- no SBE dependency):
  STORY-121-001 (8pts) -- Task Router
  STORY-121-002 (8pts) -- Local Inference Provider
  STORY-121-004 (3pts) -- Diamond Press Content Adapter
  (All three have zero dependency on SBE; can start immediately)

Batch 1 (Depends on Sprint 120 SBE being on the branch):
  STORY-121-003 (5pts) -- Cognition Defender
  (Requires SBE imports: CognitiveState, BreakDetector, HilbertMapper)

Post-Story Gate (Single atomic edit):
  Apply RISK-003 mitigation: one combined __init__.py edit with all 4 imports
```

---

## Quality Gates

| Gate | Criteria |
|------|----------|
| Ruff lint | 0 errors on all new files |
| mypy | 0 errors on all new files |
| pytest | All tests pass |
| Test count | >= 48 total across 4 test files |
| Engine registered | All 4 new engines in `__init__.py` exports |
| No real API calls | All Ollama calls mocked in tests |
| No real model loads | MockHilbertMapper used in all SBE tests |
| local_ci.py | No new failures introduced |

---

## New File Inventory (8 files)

| File | Story |
|------|-------|
| `backend/engines/task_router.py` | 001 |
| `backend/engines/local_inference.py` | 002 |
| `backend/engines/cognition_defender.py` | 003 |
| `backend/engines/diamond_press_content.py` | 004 |
| `tests/test_task_router.py` | 001 |
| `tests/test_local_inference.py` | 002 |
| `tests/test_cognition_defender.py` | 003 |
| `tests/test_diamond_press_content.py` | 004 |

## Modified File Inventory (1 file)

| File | Change |
|------|--------|
| `backend/engines/__init__.py` | Add 4 new engine imports and exports |

---

## Technical Stack

| Component | Technology | Purpose |
|-----------|-----------|---------|
| Tier 1 Runtime | Ollama (localhost:11434) | Micro-model hosting |
| Tier 1 Model | Qwen2.5-0.5B | Task routing/classification |
| Tier 2 Model | DeepSeek-R1-Distill-Llama-8B | Reasoning/logic loops |
| Tier 2 Model | DeepSeek-Coder-6.7B | Code drafting |
| HTTP Client | httpx (async) | Ollama API communication |
| SBE Integration | sentence-transformers (optional) | Hilbert space mapping |
| Orchestration | Python (no LangChain) | Direct API wrapping |

---

## Verification

1. Run `python scripts/local_ci.py` -- no new failures
2. Run `pytest tests/test_task_router.py tests/test_local_inference.py tests/test_cognition_defender.py tests/test_diamond_press_content.py -v` -- all 48+ tests pass
3. Verify all 4 engines importable: `from backend.engines import TaskRouterEngine, LocalInferenceEngine, CognitionDefender`
4. Verify no real Ollama/model calls in tests (all mocked)
5. Verify CognitionDefender correctly blocks orthogonal_jump and coherence_collapse break types
