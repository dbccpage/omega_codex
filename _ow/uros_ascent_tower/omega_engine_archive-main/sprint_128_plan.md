# Sprint 128 Plan: "Eyes" (Visual Verification)

**Date:** 2026-02-07
**Branch:** `sprint-128`
**Points:** 21
**Prerequisites:** Sprint 127 (GitOperations, TaskRouter), Sprint 126 (Nervous System Activation), Education Pipeline operational

---

## Sprint Goal

> Give the Education Engine the ability to SEE its own output -- implement a Visual Verification Engine that captures screenshots of rendered lessons (MathJax/LaTeX, blog layout), compares them against golden baselines, and gates the Lesson Factory pipeline so that no content ships without passing visual inspection.

---

## Executive Summary

The Education Engine generates blog posts containing MathJax/LaTeX equations, academic-style matplotlib plots, and structured HTML layouts. Currently, there is no automated system to verify that rendered output actually looks correct to a human reader. A LaTeX expression might parse successfully but render as garbage. A plot might exist on disk but display broken in the browser. This sprint adds "Eyes" -- a Playwright-based screenshot capture and comparison system that verifies rendered content visually before publication.

---

## ADR-128-001: Visual Verification Architecture

**Context:** The Education Pipeline (Sprint 112+) produces blog posts with MathJax/LaTeX equations and matplotlib visual proofs. The existing `LaTeXValidationGate` in `content_gates.py` validates LaTeX syntax but does NOT verify rendering. A syntactically valid `$$\int_0^\infty e^{-x^2} dx = \frac{\sqrt{\pi}}{2}$$` could render incorrectly due to MathJax configuration, CSS conflicts, or WordPress theme issues.

**Decision:** Implement a `VisualVerificationEngine` that:
1. Uses Playwright to render lesson HTML in a headless browser
2. Captures screenshots of the full page and individual equation blocks
3. Compares screenshots against golden baseline images using pixel-diff
4. Returns a structured verification result (pass/fail + diff regions)
5. Integrates as a pipeline gate between VERIFY and COMPLETE phases

**Rationale:**
- Screenshot comparison catches rendering bugs invisible to syntax validation
- Playwright is production-grade, supports headless Chromium, and handles MathJax rendering
- Golden baselines create a regression safety net for WordPress theme or MathJax version changes
- Automated visual verification is the last gate before autonomous publication

---

## ADR-128-002: Playwright over Puppeteer

**Context:** Both Playwright and Puppeteer can capture browser screenshots. The project uses Python throughout.

**Decision:** Use Playwright (Python bindings) as the screenshot engine.

**Rationale:**
- Native Python API (`playwright` package) aligns with the existing backend stack
- Supports Chromium, Firefox, and WebKit (cross-browser verification possible)
- Built-in `page.wait_for_function()` can wait for MathJax `MathJax.typesetPromise()` completion
- Superior to Puppeteer for Python projects (Puppeteer is Node.js native)
- `pip install playwright && playwright install chromium` -- single dependency

---

## Stories

### STORY-128-001: Visual Verification Engine -- Playwright Screenshot Capture (8 pts, P0)

**As a** content quality system
**I want** an engine that captures screenshots of rendered lesson HTML using Playwright
**So that** generated content can be visually inspected before publication

**Description:**
Build a `VisualVerificationEngine` extending the unified `Engine` base class. The engine accepts rendered HTML (or a URL to a local preview server), launches a headless Chromium browser via Playwright, waits for MathJax/KaTeX rendering to complete, and captures full-page and element-level screenshots. Screenshots are saved to a structured output directory for downstream comparison.

**New files:**
- `backend/engines/visual_verifier.py` -- Core VisualVerificationEngine
- `tests/test_visual_verifier.py` -- Unit tests

**Modified files:**
- `backend/engines/__init__.py` -- Export VisualVerificationEngine

**Implementation:**

```python
"""Visual Verification Engine -- Sprint 128.

Uses Playwright to capture screenshots of rendered lesson HTML
and verify that MathJax/LaTeX equations and layout render correctly.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from backend.engines.base import Engine, EngineInput, EngineOutput


@dataclass(frozen=True)
class ScreenshotResult:
    """Result of a screenshot capture operation."""
    page_screenshot_path: str          # Full-page screenshot
    element_screenshots: list[str]     # Per-equation/per-figure screenshots
    mathjax_rendered: bool             # Did MathJax finish rendering?
    render_time_ms: float              # Time from page load to MathJax complete
    element_count: int                 # Number of math/figure elements found
    errors: list[str]                  # Browser console errors captured


@dataclass(frozen=True)
class VisualVerifierConfig:
    """Configuration for visual verification."""
    browser: str = "chromium"
    viewport_width: int = 1280
    viewport_height: int = 720
    mathjax_timeout_ms: int = 10000
    screenshot_dir: str = ".anomalon/visual_verification/screenshots"
    wait_for_mathjax: bool = True
    capture_element_screenshots: bool = True
    full_page: bool = True


class VisualVerificationEngine(Engine):
    """Captures and verifies rendered lesson screenshots via Playwright."""

    name = "visual_verifier"

    def __init__(self, config: VisualVerifierConfig | None = None):
        self.config = config or VisualVerifierConfig()

    async def capture(
        self,
        html_path: str | Path,
        output_dir: str | Path | None = None,
    ) -> ScreenshotResult:
        """Render HTML in headless browser and capture screenshots.

        Args:
            html_path: Path to local HTML file or URL to render
            output_dir: Directory for screenshot output (overrides config)

        Returns:
            ScreenshotResult with paths to captured screenshots
        """
        ...

    async def process(self, input: EngineInput) -> EngineOutput:
        """Engine interface implementation."""
        html_path = input.content
        output_dir = (input.context or {}).get("output_dir")

        result = await self.capture(html_path, output_dir)

        return EngineOutput(
            request_id=input.request_id,
            result=result.__dict__,
            success=result.mathjax_rendered and len(result.errors) == 0,
        )
```

**Playwright MathJax Wait Pattern:**

```python
# Wait for MathJax to finish rendering all equations
await page.wait_for_function(
    """() => {
        if (typeof MathJax === 'undefined') return true;  // No MathJax on page
        if (MathJax.startup && MathJax.startup.promise) {
            return MathJax.startup.promise.then(() => true);
        }
        return true;
    }""",
    timeout=config.mathjax_timeout_ms,
)
```

**Acceptance Criteria:**
- [ ] `VisualVerificationEngine` extends `Engine` base class with `name = "visual_verifier"`
- [ ] `capture()` method launches headless Chromium via Playwright
- [ ] Waits for MathJax/KaTeX rendering completion before screenshot
- [ ] Captures full-page screenshot saved as PNG
- [ ] Captures per-element screenshots for `.MathJax` and `figure` elements
- [ ] Captures browser console errors during rendering
- [ ] `ScreenshotResult` dataclass with all capture metadata
- [ ] Registered in `backend/engines/__init__.py`
- [ ] 12+ tests in `test_visual_verifier.py` (Playwright mocked for CI)

**Dependencies:** Playwright Python package (`pip install playwright`)
**Estimated Complexity:** Medium-High

---

### STORY-128-002: MathJax/LaTeX Rendering Validation (5 pts, P0)

**As a** content verification system
**I want** to validate that MathJax/LaTeX equations render correctly in the browser
**So that** equations are visually correct before content ships to WordPress

**Description:**
Extend the visual verification system with specific MathJax/LaTeX validation logic. This story verifies that every `$$...$$` and `\(...\)` block in the lesson HTML produces a visible rendered element in the DOM, that no MathJax error placeholders appear (red error boxes), and that rendered equations have non-zero bounding box dimensions.

**New files:**
- `backend/engines/mathjax_validator.py` -- MathJax-specific validation logic
- `tests/test_mathjax_validator.py` -- Unit tests

**Implementation:**

```python
"""MathJax/LaTeX Rendering Validator -- Sprint 128.

Validates that LaTeX expressions in lesson HTML actually render
correctly in the browser, beyond mere syntax validation.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class EquationValidation:
    """Validation result for a single equation."""
    latex_source: str             # Original LaTeX source
    element_selector: str         # DOM selector for rendered element
    rendered: bool                # Did it produce a visible element?
    has_error: bool               # Does it show MathJax error styling?
    bounding_box: dict | None     # {x, y, width, height} or None
    screenshot_path: str | None   # Path to element screenshot


@dataclass(frozen=True)
class MathJaxValidationResult:
    """Aggregated validation result for all equations in a page."""
    total_equations: int
    rendered_count: int
    error_count: int
    missing_count: int             # LaTeX blocks with no rendered element
    zero_size_count: int           # Rendered but with 0x0 bounding box
    equations: list[EquationValidation]
    all_valid: bool                # True only if all equations pass

    @property
    def pass_rate(self) -> float:
        if self.total_equations == 0:
            return 1.0
        return self.rendered_count / self.total_equations
```

**Validation checks per equation:**
1. LaTeX source block in HTML has a corresponding rendered `.MathJax` element
2. Rendered element does NOT have MathJax error class (`.MathJax_Error`, `[data-mjx-error]`)
3. Rendered element has `width > 0` and `height > 0`
4. No JavaScript console errors related to MathJax during rendering

**Acceptance Criteria:**
- [ ] Extracts all LaTeX blocks from HTML (`$$...$$`, `\(...\)`, `\[...\]`)
- [ ] Validates each block has a corresponding rendered DOM element
- [ ] Detects MathJax error placeholders (red error boxes)
- [ ] Checks rendered element bounding box dimensions > 0
- [ ] Captures per-equation screenshots for failed validations
- [ ] Returns `MathJaxValidationResult` with per-equation detail
- [ ] `pass_rate` property computes fraction of valid equations
- [ ] Handles pages with zero equations gracefully (returns `all_valid=True`)
- [ ] 10+ tests in `test_mathjax_validator.py`

**Dependencies:** STORY-128-001 (Playwright infrastructure)
**Estimated Complexity:** Medium

---

### STORY-128-003: Layout Assertion Framework -- Golden Baseline Comparison (5 pts, P1)

**As a** content quality system
**I want** to compare rendered screenshots against golden baseline images
**So that** layout regressions are detected before content ships

**Description:**
Implement a pixel-diff comparison framework that compares current screenshots against stored golden baselines. The framework detects visual regressions in layout, font rendering, spacing, and image placement. Uses perceptual hash (pHash) for fuzzy matching and pixel-level diff for precise regression detection.

**New files:**
- `backend/engines/layout_assertion.py` -- Baseline comparison framework
- `tests/test_layout_assertion.py` -- Unit tests

**Implementation:**

```python
"""Layout Assertion Framework -- Sprint 128.

Compares screenshots against golden baselines to detect
visual regressions in rendered lesson content.
"""

from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class DiffRegion:
    """A region of visual difference between screenshots."""
    x: int
    y: int
    width: int
    height: int
    pixel_diff_count: int
    diff_percentage: float  # Percentage of pixels different in region


@dataclass(frozen=True)
class LayoutAssertionConfig:
    """Configuration for layout comparison."""
    baseline_dir: str = ".anomalon/visual_verification/baselines"
    diff_threshold: float = 0.02     # Max 2% pixel difference allowed
    perceptual_threshold: int = 10   # pHash hamming distance tolerance
    ignore_regions: list[dict] | None = None  # Regions to exclude (e.g., timestamps)
    update_baselines: bool = False   # If True, save current as new baseline


@dataclass(frozen=True)
class ComparisonResult:
    """Result of comparing a screenshot against its baseline."""
    baseline_path: str | None        # Path to baseline (None if no baseline exists)
    current_path: str                # Path to current screenshot
    diff_path: str | None            # Path to visual diff image
    match: bool                      # Does it pass the threshold?
    pixel_diff_percentage: float     # Overall pixel difference
    perceptual_distance: int         # pHash hamming distance
    diff_regions: list[DiffRegion]   # Regions with significant differences
    baseline_missing: bool           # True if no baseline exists yet


class LayoutAssertionEngine:
    """Compares screenshots against golden baselines."""

    def __init__(self, config: LayoutAssertionConfig | None = None):
        self.config = config or LayoutAssertionConfig()

    async def compare(
        self,
        screenshot_path: str | Path,
        baseline_key: str,
    ) -> ComparisonResult:
        """Compare a screenshot against its golden baseline.

        Args:
            screenshot_path: Path to current screenshot
            baseline_key: Unique key identifying the baseline
                         (e.g., "lesson_001_section_03_full_page")

        Returns:
            ComparisonResult with match boolean and diff details
        """
        ...

    async def update_baseline(
        self,
        screenshot_path: str | Path,
        baseline_key: str,
    ) -> str:
        """Save current screenshot as the new golden baseline.

        Returns:
            Path to the saved baseline file
        """
        ...

    async def list_baselines(self) -> list[str]:
        """List all stored baseline keys."""
        ...
```

**Comparison algorithm:**
1. Load baseline image for the given key (if missing, flag as `baseline_missing`)
2. Resize current screenshot to baseline dimensions if needed
3. Compute perceptual hash (pHash) hamming distance for quick fuzzy check
4. If pHash distance > threshold, compute pixel-level diff
5. Identify contiguous regions of difference
6. Report pass/fail based on `diff_threshold` (default: 2% max pixel diff)

**Acceptance Criteria:**
- [ ] `LayoutAssertionEngine` with `compare()` and `update_baseline()` methods
- [ ] Pixel-diff comparison using Pillow (`PIL.ImageChops.difference()`)
- [ ] Perceptual hash (pHash) for fast fuzzy matching
- [ ] `DiffRegion` dataclass identifies specific areas of visual difference
- [ ] Generates visual diff image (red overlay on changed pixels)
- [ ] `baseline_missing` flag when no golden baseline exists yet
- [ ] `update_baselines` config option for establishing new baselines
- [ ] Configurable ignore regions (e.g., timestamps, dynamic content)
- [ ] 10+ tests in `test_layout_assertion.py`

**Dependencies:** STORY-128-001 (screenshot capture), Pillow package
**Estimated Complexity:** Medium

---

### STORY-128-004: Integration with Lesson Factory Pipeline -- Auto-Verify Before Publish (5 pts, P1)

**As a** system architect
**I want** visual verification wired into the education pipeline as a gate
**So that** all generated lessons are visually verified before content ships

**Description:**
Add a new `ContentPhase.VISUAL_VERIFY` phase to the Education Pipeline, positioned between VERIFY and COMPLETE. This phase renders the lesson HTML, captures screenshots, validates MathJax rendering, and compares layout against baselines. If any check fails, the pipeline blocks progression to COMPLETE and emits a `visual_verification_failed` event via the Event Spine.

**Modified files:**
- `backend/education/pipeline.py` -- Add VISUAL_VERIFY phase
- `backend/education/phases/visual_verify.py` -- New phase module
- `backend/engines/__init__.py` -- Ensure all exports

**New files:**
- `backend/education/phases/visual_verify.py` -- VISUAL_VERIFY phase implementation
- `tests/test_phase_visual_verify.py` -- Phase tests

**Implementation:**

Pipeline phase sequence change:
```
BEFORE: OUTLINE -> EXPAND -> COMPRESS -> VALIDATE -> VERIFY -> COMPLETE
AFTER:  OUTLINE -> EXPAND -> COMPRESS -> VALIDATE -> VERIFY -> VISUAL_VERIFY -> COMPLETE
```

Phase logic:
```python
"""VISUAL_VERIFY Phase -- Sprint 128.

Renders lesson HTML, captures screenshots, validates MathJax,
and compares layout against golden baselines.
"""

async def prepare_input(verified_output: dict, lesson_code: str) -> dict:
    """Prepare input for visual verification.

    Renders the verified lesson content to HTML using BlogPostRenderer,
    saves to a temporary file, and returns the path.
    """
    ...

async def validate_output(result: dict) -> bool:
    """Check if visual verification passed all gates.

    Gates:
    1. All MathJax equations rendered successfully (pass_rate == 1.0)
    2. No browser console errors during rendering
    3. Layout diff within threshold (or baseline_missing accepted on first run)
    """
    ...
```

**Event Spine integration:**
```python
from mcp_servers.agents_mcp.event_spine import get_event_spine, make_event

if not verification_passed:
    event = make_event(
        event_type="visual_verification_failed",
        subject_type="lesson",
        subject_id=lesson_code,
        severity="WARNING",
        details={
            "mathjax_pass_rate": result.mathjax.pass_rate,
            "layout_match": result.layout.match,
            "error_count": len(result.screenshot.errors),
        },
    )
    get_event_spine().emit_fire_and_forget(event)
```

**Acceptance Criteria:**
- [ ] `ContentPhase.VISUAL_VERIFY` added to pipeline enum (value 5, COMPLETE becomes 6)
- [ ] Phase module at `backend/education/phases/visual_verify.py`
- [ ] Renders lesson HTML via `BlogPostRenderer` before screenshot capture
- [ ] Runs MathJax validation (STORY-128-002) on rendered HTML
- [ ] Runs layout comparison (STORY-128-003) against baselines
- [ ] Pipeline blocks on failed verification (does not progress to COMPLETE)
- [ ] Emits `visual_verification_failed` event via Event Spine on failure
- [ ] First-run behavior: accepts `baseline_missing` and saves initial baselines
- [ ] 8+ tests in `test_phase_visual_verify.py`

**Dependencies:** STORY-128-001, STORY-128-002, STORY-128-003
**Estimated Complexity:** Medium

---

### STORY-128-005: Education Engine Autonomy Gate -- Definition of Done (3 pts, P2)

**As a** system operator
**I want** a clear "done" criteria for Education Engine autonomous operation
**So that** we know exactly when the engine can run without human oversight

**Description:**
Define and implement a machine-readable autonomy checklist that the system evaluates before declaring the Education Engine ready for autonomous operation. This is the meta-gate: a gate that verifies all other gates are operational.

**New files:**
- `backend/engines/autonomy_gate.py` -- Autonomy readiness checker
- `tests/test_autonomy_gate.py` -- Unit tests

**Implementation:**

```python
"""Education Engine Autonomy Gate -- Sprint 128.

Evaluates whether the Education Engine meets all criteria
for autonomous (unattended) content production and publication.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class AutonomyCriterion:
    """A single autonomy readiness criterion."""
    name: str
    description: str
    satisfied: bool
    evidence: str             # How we verified this
    blocking: bool = True     # If True, must be satisfied for autonomy


@dataclass(frozen=True)
class AutonomyGateResult:
    """Aggregated autonomy readiness assessment."""
    criteria: list[AutonomyCriterion]
    autonomous_ready: bool    # True only if ALL blocking criteria satisfied
    blocking_count: int       # Number of unsatisfied blocking criteria
    advisory_count: int       # Number of unsatisfied non-blocking criteria

    @property
    def readiness_score(self) -> float:
        """Fraction of all criteria satisfied."""
        if not self.criteria:
            return 0.0
        return sum(1 for c in self.criteria if c.satisfied) / len(self.criteria)


AUTONOMY_CRITERIA = [
    # Pipeline completeness
    ("pipeline_all_phases", "All 7 pipeline phases operational (OUTLINE through VISUAL_VERIFY)", True),
    ("pipeline_agent_invoker", "PipelineAgentInvoker wired to real Anthropic API (not simulated)", True),
    ("pipeline_resume", "Pipeline resume from any phase tested and working", True),

    # Quality gates
    ("gate_pedagogy", "Pedagogy validation gate operational (L1-005)", True),
    ("gate_cartographer", "Cartographer verification gate operational (L1-006)", True),
    ("gate_latex_syntax", "LaTeX syntax validation gate operational (L2-002)", True),
    ("gate_visual_verify", "Visual verification gate operational (Sprint 128)", True),
    ("gate_bias_check", "Bias check gate operational (L2-001)", False),  # Advisory

    # Observability
    ("event_spine", "Event Spine emitting observations for all phases", True),
    ("sentinel_monitoring", "Sentinel monitoring pipeline execution", True),
    ("blob_calibration", "BLOB-1/BLOB-2 calibration active per phase", True),

    # Publishing
    ("wordpress_publisher", "WordPress publisher tested and operational", True),
    ("publication_tracking", "Publication records written to aletheia.publications", True),

    # Safety
    ("visual_baselines", "Golden baselines established for at least 1 lesson", True),
    ("kill_switch", "Pipeline can be halted via Sentinel enforcement", True),
]
```

**Acceptance Criteria:**
- [ ] `AutonomyGateResult` dataclass with readiness assessment
- [ ] 15+ criteria covering pipeline, gates, observability, publishing, safety
- [ ] Blocking vs. advisory classification for each criterion
- [ ] `readiness_score` property returns fraction satisfied
- [ ] `autonomous_ready` requires ALL blocking criteria satisfied
- [ ] Evidence field documents how each criterion was verified
- [ ] CLI-invocable check: `python -m backend.engines.autonomy_gate`
- [ ] 6+ tests in `test_autonomy_gate.py`

**Dependencies:** All prior Sprint 128 stories (this is the capstone)
**Estimated Complexity:** Low-Medium

---

## Execution Strategy

```
Batch 0 (Foundation):
  STORY-128-001 (8pts) -- VisualVerificationEngine + Playwright

Batch 1 (Parallel, depends on 001):
  STORY-128-002 (5pts) -- MathJax/LaTeX rendering validation
  STORY-128-003 (5pts) -- Layout assertion framework

Batch 2 (Depends on 001, 002, 003):
  STORY-128-004 (5pts) -- Pipeline integration

Batch 3 (Depends on all):
  STORY-128-005 (3pts) -- Autonomy gate definition
```

---

## Quality Gates

| Gate | Criteria |
|------|----------|
| Ruff lint | 0 errors on all modified files |
| mypy | 0 errors on all modified files |
| pytest | All tests pass |
| Test count | >= 46 new tests across 5 stories |
| Playwright mocked | All Playwright tests use mocks (no real browser in CI) |
| Type hints | All new functions have complete type hints |
| local_ci.py | All jobs pass |

---

## File Inventory

### New Files (8)

| File | Story |
|------|-------|
| `backend/engines/visual_verifier.py` | 001 |
| `backend/engines/mathjax_validator.py` | 002 |
| `backend/engines/layout_assertion.py` | 003 |
| `backend/education/phases/visual_verify.py` | 004 |
| `backend/engines/autonomy_gate.py` | 005 |
| `tests/test_visual_verifier.py` | 001 |
| `tests/test_mathjax_validator.py` | 002 |
| `tests/test_layout_assertion.py` | 003 |
| `tests/test_phase_visual_verify.py` | 004 |
| `tests/test_autonomy_gate.py` | 005 |

### Modified Files (2)

| File | Story | Change |
|------|-------|--------|
| `backend/engines/__init__.py` | 001 | Export VisualVerificationEngine |
| `backend/education/pipeline.py` | 004 | Add VISUAL_VERIFY phase |

---

## Technical Dependencies

| Component | Location | Status |
|-----------|----------|--------|
| `Engine` base class | `backend/engines/base.py` | EXISTS |
| `BlogPostRenderer` | `backend/engines/blog_renderer.py` | EXISTS |
| `LaTeXValidationGate` | `backend/engines/content_gates.py` | EXISTS (syntax only) |
| `EventSpine` | `mcp_servers/agents_mcp/event_spine.py` | EXISTS (Sprint 125) |
| `EducationPipelineExecutor` | `backend/education/pipeline.py` | EXISTS |
| `ContentPhase` enum | `backend/education/pipeline.py` | EXISTS (6 phases) |
| `PipelineAgentInvoker` | `backend/education/agent_invoker.py` | EXISTS |
| Playwright Python | `pip install playwright` | EXTERNAL |
| Pillow | `pip install Pillow` | EXTERNAL (for image comparison) |

---

## Points Summary

| Story | Points | Complexity |
|-------|--------|------------|
| STORY-128-001 | 8 | Medium-High |
| STORY-128-002 | 5 | Medium |
| STORY-128-003 | 5 | Medium |
| STORY-128-004 | 5 | Medium |
| STORY-128-005 | 3 | Low-Medium |
| **Total** | **26** | |

---

## Verification Checklist

1. Run `python scripts/local_ci.py` -- all jobs pass
2. Run visual verifier tests:
   ```bash
   pytest tests/test_visual_verifier.py tests/test_mathjax_validator.py tests/test_layout_assertion.py tests/test_phase_visual_verify.py tests/test_autonomy_gate.py -v
   ```
3. Verify engine registration:
   ```python
   from backend.engines import VisualVerificationEngine
   engine = VisualVerificationEngine()
   assert engine.name == "visual_verifier"
   ```
4. Verify pipeline phase addition:
   ```python
   from backend.education.pipeline import ContentPhase
   assert hasattr(ContentPhase, "VISUAL_VERIFY")
   assert ContentPhase.VISUAL_VERIFY.value == 5
   ```
5. Verify autonomy gate:
   ```python
   from backend.engines.autonomy_gate import evaluate_autonomy
   result = evaluate_autonomy()
   print(f"Readiness: {result.readiness_score:.0%}")
   ```

---

## References

- Sprint 125 (Conscience): Event Spine foundation
- Sprint 126 (Nervous System): Real agent invocation
- Sprint 127 (Skill Evolution): GitOperations + TaskRouter
- Epic: `.anomalon/sprints/125/epic_education_system.md`
- LaTeX Validation Gate: L2-002 in epic, `backend/engines/content_gates.py`
- Blog Post Renderer: `backend/engines/blog_renderer.py`
- WordPress Publisher: `mcp_servers/agents_mcp/content/publishers/wordpress.py`
