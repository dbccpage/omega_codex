# Sprint 122 Plan: The God Pipeline & Publishing (v3 -- Final)

## Sprint Goal

> Wire the autonomous **God Pipeline** that takes a topic, generates content via the Education Pipeline, extracts visual proof specs, hardens and renders matplotlib plots, renders JSON to WordPress HTML, verifies truth via chunked SBE, enforces content quality gates (including engagement), and publishes to WordPress -- all from a single CLI command.

**Epic Source:** `.anomalon/sprints/122/epic_education_system.md`
**Backlog Source:** `.anomalon/sprints/122/proposed_sprint_122.md`, `.anomalon/sprints/121/backlog_sprints_121_and_122.md`
**Points:** 28 (High capacity -- justified by 5th story addition)

## Dependency Analysis

| Prerequisite | Status | Impact on Sprint 122 |
|-------------|--------|---------------------|
| Sprint 119: Diamond Press | COMPLETE (595 lines, 71 tests) | Ready to compose |
| Sprint 120: SBE | COMPLETE (692 lines, 4 test files) | Ready to compose -- needs chunking wrapper |
| Sprint 120: Education Pipeline | COMPLETE (655 lines, 7 test files) | Ready to compose -- outputs JSON, not HTML |
| Sprint 121: Tiered Inference | NOT STARTED | **Not a blocker** -- cost optimization, not functional dependency |
| WordPress Publisher | SKELETON (283 lines, 8 tests) | Needs SEO + image upload |

**Decision:** Sprint 121 (Tiered Inference) is deferred. The God Pipeline works without it -- phases already declare `model_tier` in `PhaseConfig`. Cost optimization can be layered in later without architectural changes.

## Critical Architectural Fixes (from ooutwire review)

| Flaw | Root Cause | Fix |
|------|-----------|-----|
| **Renderer Gap** | Education Pipeline outputs JSON, WordPress expects HTML | Add STORY-122-005: BlogPostRenderer stage |
| **SBE Token Truncation** | sentence-transformers cap at 256-512 tokens; full posts are 1500+ | Implement `chunk_and_score()` in SBE gate |
| **Blind Painter** | VisualProofEngine needs specific code prompts, not raw lesson text | Add EXTRACT stage to extract visual_proof_prompt from content |
| **No Engagement Check** | SBE checks truth, LaTeX checks syntax, nothing checks readability | Add Jester "Boringness" gate |
| **Tier 2 Dependency Paradox** | EXTRACT stage referenced Tier 2 micro-model, but Sprint 121 (Tiered Inference) is deferred | Use Tier 3 (Claude) for EXTRACT; Tier 0 (regex) as fallback |
| **SBE Reference Frame** | SBE measures distance but needs a reference point (distance from what?) | Pass Lesson Outline as `context_text`; metric = `distance(Outline_Vector, Content_Vector)` |
| **Blind Publishing** | Matplotlib may generate unreadable plots (overlapping legends, tiny fonts) | Add optional VLM verification step (Claude Vision) in Visual Proof Engine |
| **Brittle Halt** | Pipeline halts on first gate failure with no recovery | Add 1-loop repair for repairable gates (Boringness, LaTeX); max 1 retry |

---

## Stories (5 stories, 28 points)

### STORY-122-001: Visual Proof Engine (5 pts)

**As a** content pipeline
**I want** a Matplotlib-based plotting engine
**So that** blog posts include 300 DPI academic-style visual proofs

**Files:**
- NEW: `backend/engines/visual_proof.py`
- NEW: `tests/test_visual_proof_engine.py` (minimum 8 tests)

**Delivers:**
- `VisualProofEngine(Engine)` with `name = "visual_proof"`
- `async process(EngineInput) -> EngineOutput`
- Input: `{"code": "matplotlib code string", "output_path": "path/to/save.png", "dpi": 300}`
  - Input MUST be a specific code generation prompt, NOT raw lesson text
- Diamond Press hardening of matplotlib code before execution (calls `diamond_press` engine via registry)
- Output: `{"image_path": "...", "format": "png", "dpi": 300, "dimensions": [w, h]}`
- Academic styling: Computer Modern font, clean axes, consistent color palette
- **Headless execution**: `matplotlib.use('Agg')` forced in subprocess (no GUI)
- Sandboxed execution: code runs in subprocess with timeout (30s) and restricted imports
- **Optional VLM Verification**: After rendering PNG, pass image to Claude Vision API to check readability (no overlapping labels, legible fonts, correct axis labels). Returns `VLMCheck(readable: bool, issues: list[str])`. Gated behind `vlm_verify: bool = False` parameter (off by default; God Pipeline enables it).

**Acceptance Criteria:**
- [ ] Engine subclasses `Engine` from `backend/engines/base.py`
- [ ] Generates 300 DPI PNG from matplotlib code string
- [ ] Code is hardened via DiamondPressEngine before execution
- [ ] `matplotlib.use('Agg')` injected before any plotting code
- [ ] Subprocess execution with 30s timeout
- [ ] Returns `EngineOutput.failure()` on invalid/dangerous code
- [ ] Academic styling applied (Computer Modern font if available, clean axes)
- [ ] Optional VLM verification via Claude Vision API (gated behind `vlm_verify` flag)
- [ ] VLM check returns `VLMCheck(readable, issues)` with actionable feedback

**Test Requirements:**
- [ ] Test type: unit + integration
- [ ] Test file: `tests/test_visual_proof_engine.py`
- [ ] Minimum 9 tests
- [ ] Assertion quality criteria:
  - [ ] Output image file exists and is valid PNG
  - [ ] DPI matches requested value
  - [ ] Failure on timeout (mock subprocess)
  - [ ] Failure on dangerous imports (os, subprocess, etc.)
  - [ ] Diamond Press integration called
  - [ ] `matplotlib.use('Agg')` present in executed code
  - [ ] VLM verification: mock Vision API returns readable=True (pass) and readable=False (fail)

---

### STORY-122-002: Content Quality Gate Orchestrator (5 pts)

**As a** publishing pipeline
**I want** sequential quality gates before publishing
**So that** only verified, safe, engaging, correctly-rendered content reaches the public

**Files:**
- NEW: `backend/engines/content_gates.py`
- NEW: `tests/test_content_gates.py` (minimum 12 tests)

**Delivers:**
- `ContentGateOrchestrator` class with sequential gate execution
- Four gates:
  1. **LaTeX Validation Gate**: Verify all `$...$` and `$$...$$` expressions parse correctly (regex pattern matching + known-good symbol check)
  2. **Link Check Gate**: Verify no dead external links (async HEAD requests with timeout)
  3. **SBE Truth Gate**: Run content through SBE with **chunking strategy** and **reference frame**:
     - **Reference Frame**: Pass Lesson Outline (from GENERATE stage) as `context_text`. The metric is `distance(Outline_Vector, Content_Vector)` -- measuring how far the final content drifted from the approved plan.
     - Split content into semantic chunks (paragraphs or individual claims)
     - For each chunk, compute `distance(outline_embedding, chunk_embedding)`
     - Aggregate via `max_gap` (worst chunk determines pass/fail)
     - Reject if any chunk's magic gap > threshold
  4. **Jester Engagement Gate (Boringness Check)**: Score the "Hook" (first section / Atom A) for engagement. Reject if hook_score < 3/5. Uses a simple heuristic: question presence, concrete example count, passive voice ratio.
- Each gate returns `GateResult(passed: bool, gate_name: str, details: str, score: float | None, repairable: bool = False)`
  - `repairable=True` for Boringness and LaTeX gates (God Pipeline can retry GENERATE)
  - `repairable=False` for SBE Truth and Link Check gates (content must be fixed upstream)
- Orchestrator runs all gates sequentially, halts on first failure
- Returns `ContentGateReport(all_passed: bool, gate_results: list[GateResult])`

**Acceptance Criteria:**
- [ ] LaTeX gate catches malformed expressions (unmatched `$`, empty `$$$$`)
- [ ] Link check gate detects dead links (mock HTTP 404)
- [ ] SBE gate receives Lesson Outline as `context_text` (reference frame)
- [ ] SBE gate chunks content before scoring (no single-pass truncation)
- [ ] SBE gate measures `distance(outline_embedding, chunk_embedding)` per chunk
- [ ] SBE gate rejects when max_gap of any chunk exceeds threshold
- [ ] Jester gate rejects hooks scoring below 3/5
- [ ] Orchestrator halts on first gate failure
- [ ] All gates pass for well-formed, engaging content
- [ ] Gate report includes per-gate details and scores

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_content_gates.py`
- [ ] Minimum 12 tests
- [ ] Assertion quality criteria:
  - [ ] Each gate tested independently (pass and fail cases)
  - [ ] SBE gate receives outline as reference (not scoring from zero)
  - [ ] SBE chunking tested: long content split into chunks, each scored against outline
  - [ ] SBE gate: single bad chunk causes overall failure
  - [ ] Jester gate: boring hook rejected, engaging hook passes
  - [ ] Orchestrator tested with all-pass, first-fail, last-fail scenarios
  - [ ] No network calls in unit tests (all external calls mocked)
  - [ ] GateResult fields validated exactly

---

### STORY-122-003: WordPress Publisher Enhancement (5 pts)

**As a** publishing pipeline
**I want** the WordPress publisher to handle images, SEO, and scheduling
**So that** posts are publish-ready with featured images and metadata

**Files:**
- MODIFY: `mcp_servers/agents_mcp/content/publishers/wordpress.py`
- MODIFY: `tests/test_wordpress_e2e.py` (add minimum 6 new tests, total minimum 14)

**Delivers:**
- `upload_media(image_path, alt_text) -> MediaUploadResult` -- upload images to WP media library
- `set_yoast_seo(post_id, meta_title, meta_description, focus_keyword)` -- set Yoast SEO fields via REST API
- `schedule_post(title, content, publish_date, ...)` -- create post with future `date` field
- `publish_with_media(title, content, image_paths, seo_metadata)` -- convenience method combining all

**Acceptance Criteria:**
- [ ] Media upload returns media ID and URL
- [ ] Yoast SEO metadata set via `yoast_wpseo_*` meta fields
- [ ] Scheduled posts use ISO 8601 date format
- [ ] `publish_with_media` uploads images, sets featured image, sets SEO, publishes
- [ ] All new methods return typed result dataclasses
- [ ] Graceful failure when WP not configured (no crashes)

**Test Requirements:**
- [ ] Test type: unit (mocked HTTP)
- [ ] Test file: `tests/test_wordpress_e2e.py`
- [ ] Minimum 6 new tests (14 total)
- [ ] Assertion quality criteria:
  - [ ] Media upload request body verified
  - [ ] Yoast field names exactly match WP REST API
  - [ ] Schedule date format verified as ISO 8601
  - [ ] Error cases: upload failure, SEO failure, timeout

---

### STORY-122-004: Blog Post Renderer (5 pts)

**As a** publishing pipeline
**I want** a renderer that transforms Lesson JSON into WordPress HTML
**So that** structured pipeline output becomes publishable web content

**Files:**
- NEW: `backend/engines/blog_renderer.py`
- NEW: `tests/test_blog_renderer.py` (minimum 10 tests)

**Delivers:**
- `BlogPostRenderer` class that transforms `Lesson` JSON artifacts into WordPress-ready HTML
- Responsibilities:
  1. Convert Markdown headers to `<h2>`/`<h3>` hierarchy
  2. Inject `<img>` tags for visual proof images at correct anchor points
  3. Format LaTeX blocks for WordPress compatibility (MathJax `<script>` wrapper or `[latex]` shortcode)
  4. Generate `meta_description` from the "Summary" atom
  5. Generate `focus_keyword` from lesson topic
  6. Produce `RenderedPost(html: str, meta_description: str, focus_keyword: str, image_refs: list[str])`
- Input: JSON output from Education Pipeline + list of image paths from VisualProofEngine
- Output: `RenderedPost` dataclass ready for `WordPressPublisher.publish_with_media()`

**Acceptance Criteria:**
- [ ] Markdown-to-HTML conversion covers headers, bold, italic, links, code blocks
- [ ] LaTeX expressions wrapped in WordPress-compatible format
- [ ] Image tags injected at `<!-- VISUAL_PROOF:N -->` anchors (or section boundaries)
- [ ] `meta_description` extracted from summary/hook content (<= 160 chars)
- [ ] `focus_keyword` derived from lesson topic
- [ ] Missing image paths handled gracefully (placeholder or skip)
- [ ] Output is valid HTML (no unclosed tags)

**Test Requirements:**
- [ ] Test type: unit
- [ ] Test file: `tests/test_blog_renderer.py`
- [ ] Minimum 10 tests
- [ ] Assertion quality criteria:
  - [ ] Each conversion type tested (headers, LaTeX, images, code blocks)
  - [ ] meta_description length <= 160 chars
  - [ ] Image injection at correct positions
  - [ ] Missing image graceful handling
  - [ ] Full lesson JSON -> HTML round-trip tested

---

### STORY-122-005: God Pipeline Engine (8 pts, depends on 001, 002, 003, 004)

**As a** operator
**I want** a single CLI command `python -m backend.cli.run_pipeline "Topic"`
**So that** a blog post is autonomously generated, verified, illustrated, rendered, and published

**Files:**
- NEW: `backend/engines/god_pipeline.py`
- NEW: `backend/cli/__init__.py`
- NEW: `backend/cli/run_pipeline.py` (CLI entry point)
- MODIFY: `backend/engines/__init__.py` (register new engines)
- NEW: `tests/test_god_pipeline.py` (minimum 10 tests)
- NEW: `tests/test_god_pipeline_e2e.py` (minimum 6 tests)

**Delivers:**
- `GodPipelineEngine(Engine)` with `name = "god_pipeline"`
- `GodPipelineStage` enum: GENERATE, EXTRACT, HARDEN, RENDER, VERIFY, GATE, PUBLISH
- Orchestrates 7 stages via EngineRegistry composition:
  1. **GENERATE**: `EducationPipelineExecutor.run_pipeline()` -> Lesson JSON
  2. **EXTRACT**: **Tier 3 (Claude)** extracts `visual_proof_prompt` from lesson content (structured matplotlib code prompt, not raw text). Tier 0 regex fallback if API unavailable: extract fenced code blocks tagged `matplotlib` or `visual_proof`.
  3. **HARDEN**: `VisualProofEngine.process()` (calls DiamondPress internally, optional VLM verification) -> image paths
  4. **RENDER**: `BlogPostRenderer.render()` (Lesson JSON + image paths) -> `RenderedPost` (HTML + SEO metadata)
  5. **VERIFY**: `SBE` via chunked scoring with **Lesson Outline as reference frame** -> MagicGapReport (measures drift from plan, not from zero)
  6. **GATE**: `ContentGateOrchestrator.run_gates()` (LaTeX, Links, Jester) -> Pass/Fail
  7. **PUBLISH**: `WordPressPublisher.publish_with_media()` -> live URL
- `GodPipelineState` dataclass tracking stage progression
- Each stage emits structured log events
- **1-Loop Repair for repairable gates**: If GATE fails with `repairable=True` (Boringness or LaTeX errors), re-invoke GENERATE with the specific error as a constraint. Max 1 retry before halting. Non-repairable failures (SBE truth, dead links) halt immediately.
- Stage failure halts pipeline with clear error message and stage name (after repair attempts exhausted)
- `--dry-run` flag: execute stages 1-6, skip PUBLISH, print would-be-published HTML
- CLI: `python -m backend.cli.run_pipeline "Similar Triangles"` -> published URL

**Acceptance Criteria:**
- [ ] Engine subclasses `Engine` from `backend/engines/base.py`
- [ ] All 7 stages execute sequentially with proper data passing
- [ ] EXTRACT stage uses Tier 3 (Claude) to produce valid matplotlib code prompt; Tier 0 regex fallback works
- [ ] RENDER stage bridges JSON-to-HTML gap (no format mismatch)
- [ ] VERIFY stage uses chunked SBE with Lesson Outline as reference frame (no token truncation, no "distance from zero")
- [ ] GATE stage includes Jester engagement check
- [ ] Repairable gate failures (Boringness, LaTeX) trigger 1-loop repair via GENERATE re-invocation
- [ ] Non-repairable failures (SBE truth, dead links) halt immediately
- [ ] Stage failure produces `EngineOutput.failure()` with stage name and error (after repair exhausted)
- [ ] `--dry-run` skips PUBLISH and prints output
- [ ] CLI entry point works as documented
- [ ] All engines registered in EngineRegistry

**Test Requirements:**
- [ ] Test type: unit + integration
- [ ] Test file: `tests/test_god_pipeline.py` (minimum 10 unit tests)
- [ ] Test file: `tests/test_god_pipeline_e2e.py` (minimum 6 integration tests)
- [ ] Assertion quality criteria:
  - [ ] Each stage tested independently with mocked sub-engines
  - [ ] Full pipeline tested with all mocks
  - [ ] Stage failure at each point tested (7 failure scenarios)
  - [ ] EXTRACT uses Tier 3; Tier 0 fallback tested
  - [ ] EXTRACT output is valid code prompt (not raw text)
  - [ ] VERIFY receives outline as reference frame
  - [ ] RENDER output is valid HTML
  - [ ] 1-loop repair: repairable gate failure triggers re-GENERATE, then passes on retry
  - [ ] 1-loop repair: second failure on same gate halts pipeline
  - [ ] Non-repairable gate failure halts immediately (no retry)
  - [ ] Dry-run skips PUBLISH
  - [ ] CLI entry point tested (argparse + engine invocation)
  - [ ] EngineOutput fields validated exactly

---

## Execution Order

```
Parallel:  STORY-122-001 (visual proof)  |  STORY-122-002 (content gates)  |  STORY-122-003 (wordpress)  |  STORY-122-004 (renderer)
                    ↓                              ↓                              ↓                              ↓
Sequential:                              STORY-122-005 (god pipeline -- composes all four)
```

## New File Tree

```
backend/engines/
    visual_proof.py          # 001: VisualProofEngine
    content_gates.py         # 002: ContentGateOrchestrator (LaTeX, Links, SBE chunked, Jester)
    blog_renderer.py         # 004: BlogPostRenderer (JSON -> HTML)
    god_pipeline.py          # 005: GodPipelineEngine (7-stage orchestrator)

backend/cli/
    __init__.py
    run_pipeline.py          # 005: CLI entry point

mcp_servers/agents_mcp/content/publishers/
    wordpress.py             # 003: Enhanced (existing -- add media, SEO, scheduling)

tests/
    test_visual_proof_engine.py    # 001 (min 8)
    test_content_gates.py          # 002 (min 12)
    test_wordpress_e2e.py          # 003 (existing + min 6 new)
    test_blog_renderer.py          # 004 (min 10)
    test_god_pipeline.py           # 005 (min 10)
    test_god_pipeline_e2e.py       # 005 (min 6)
```

## God Pipeline Data Flow

```
Topic string
    │
    ▼
┌─────────────┐     ┌──────────────┐
│  GENERATE   │────►│  Lesson JSON │
│ (EduPipeline)│    │  (sections,  │
└─────────────┘     │  metadata,   │
       ▲            │  outline)    │
       │            └──────┬───────┘
       │                   │
  1-loop repair     ┌──────▼───────┐
  (if repairable    │   EXTRACT    │
   gate fails)      │(Tier 3 Claude│
                    │ Tier 0 regex)│
                    └──────┬───────┘
                           │
                    visual_proof_prompt (code string)
                           │
                    ┌──────▼───────┐     ┌──────────────┐
                    │   HARDEN     │────►│  image.png   │
                    │(VisualProof+ │     │  (300 DPI)   │
                    │ DiamondPress │     │  + VLM check │
                    │ + VLM verify)│     └──────┬───────┘
                    └──────────────┘            │
                           ┌───────────────────┘
                           │
                    ┌──────▼───────┐     ┌──────────────┐
                    │   RENDER     │────►│ RenderedPost │
                    │(BlogRenderer)│     │ (HTML + SEO) │
                    └──────────────┘     └──────┬───────┘
                                                │
                    ┌──────▼───────┐     outline_embedding
                    │   VERIFY     │  ◄── (from GENERATE)
                    │ (SBE Gate)   │  distance(outline, chunk)
                    └──────┬───────┘  max_gap < threshold
                           │
                    ┌──────▼───────┐
                    │    GATE      │  LaTeX + Links + Jester
                    │(ContentGates)│  repairable? → retry
                    └──────┬───────┘
                           │
                    ┌──────▼───────┐     ┌──────────────┐
                    │   PUBLISH    │────►│ WordPress URL│
                    │  (WP REST)   │     └──────────────┘
                    └──────────────┘
```

## Critical Reference Files

| File | Purpose |
|------|---------|
| `backend/engines/base.py` | Engine/EngineInput/EngineOutput base classes |
| `backend/engines/diamond_press.py` | DiamondPressEngine to compose (code hardening) |
| `backend/engines/sbe.py` | SymmetryBreakingEngine to compose (truth verification) |
| `backend/education/pipeline.py` | EducationPipelineExecutor to invoke (content generation) |
| `backend/education/agent_invoker.py` | PipelineAgentInvoker pattern |
| `mcp_servers/agents_mcp/content/publishers/wordpress.py` | WordPress publisher to enhance |
| `backend/engine_lib/gates/sprint_gates.py` | GateRegistry pattern to follow |
| `backend/engines/__init__.py` | Engine registration |

## Deferred to Sprint 123+

- Tiered Inference / Task Router (Sprint 121 scope) -- cost optimization layer
- Cognition Defender (Sprint 121 scope) -- real-time hallucination blocking
- Manim video generation (Sprint 123 roadmap)
- TTS/voiceover integration (Sprint 123 roadmap)
- Engagement tracking / feedback loop (Sprint 124 roadmap)
- Autonomous topic triggering (Sprint 125 roadmap)

## Verification

```bash
# All new tests pass
pytest tests/test_visual_proof_engine.py tests/test_content_gates.py tests/test_wordpress_e2e.py tests/test_blog_renderer.py tests/test_god_pipeline.py tests/test_god_pipeline_e2e.py -v

# Local CI
python scripts/local_ci.py

# God Pipeline proof (dry-run -- no WP credentials needed)
python -m backend.cli.run_pipeline "Similar Triangles" --dry-run
```

## Quality Gates

| Gate | Threshold |
|------|-----------|
| Ruff lint | 0 errors |
| mypy type check | 0 errors |
| pytest | All pass (minimum 56 new tests) |
| Soviet Inspector | 0 weak assertions |
| Local CI | All jobs pass |
