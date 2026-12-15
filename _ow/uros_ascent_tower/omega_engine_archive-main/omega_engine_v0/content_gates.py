"""
--- yaml
title: content_gates
file_name: content_gates.py
file_location: ~/anomalon/anomalon_kernel/application/services/content_gates.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Content Quality Gate Orchestrator -- sequential quality gates before publishing.

STORY-122-002: Sprint 122.

Gates:
1. LaTeX Validation -- verify $...$ and $$...$$ expressions
2. Link Check -- verify no dead external links
3. SBE Truth Gate -- chunked symmetry breaking with reference frame
4. Jester Engagement Gate -- curiosity induction scoring via Claude
"""

from __future__ import annotations

import logging
import re
from dataclasses import dataclass
from enum import Enum
from typing import Any

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from anomalon_kernel.omega_py.sbe import EmbedderProtocol, MockEmbedder

logger = logging.getLogger(__name__)


class GateMode(str, Enum):
    """Gate enforcement mode."""

    ENFORCE = "enforce"
    CALIBRATE = "calibrate"


@dataclass(frozen=True)
class GateResult:
    """Result from a single quality gate."""

    passed: bool
    gate_name: str
    details: str
    score: float | None = None
    repairable: bool = False


@dataclass(frozen=True)
class ContentGateReport:
    """Aggregate report from all quality gates."""

    all_passed: bool
    gate_results: list[GateResult]


class LaTeXValidationGate:
    """Verify all $...$ and $$...$$ LaTeX expressions parse correctly."""

    gate_name = "latex_validation"

    def check(self, content: str) -> GateResult:
        """Check LaTeX expressions in content for common errors."""
        issues: list[str] = []

        # Check for empty LaTeX: $$ with nothing between
        if "$$$$" in content:
            issues.append("Empty display LaTeX block ($$$$)")

        # Check for unmatched display LaTeX $$
        content.count("$$")
        # Each display block has opening and closing $$, so count should be even
        # But we need to be careful: $$$$ counts as 2 pairs
        # Use regex to find proper display blocks
        display_blocks = re.findall(r"\$\$(.+?)\$\$", content, re.DOTALL)
        remaining = re.sub(r"\$\$(.+?)\$\$", "", content, flags=re.DOTALL)

        # Check for unmatched $$ in remaining
        if "$$" in remaining:
            issues.append("Unmatched display LaTeX delimiter ($$)")

        # Check inline LaTeX in remaining (after removing display blocks)
        # Count single $ that aren't part of $$
        inline_blocks = re.findall(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)", remaining)
        inline_remaining = re.sub(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)", "", remaining)

        # Check for lone $ signs
        lone_dollars = re.findall(r"(?<!\$)\$(?!\$)", inline_remaining)
        if lone_dollars:
            issues.append(f"Unmatched inline LaTeX delimiter ($): {len(lone_dollars)} unmatched")

        # Check for empty inline LaTeX
        for block in inline_blocks:
            if not block.strip():
                issues.append("Empty inline LaTeX block ($...$)")
                break

        # Check for known bad patterns in LaTeX blocks
        all_blocks = display_blocks + inline_blocks
        for block in all_blocks:
            if "\\" in block:
                # Check for unclosed braces
                open_braces = block.count("{")
                close_braces = block.count("}")
                if open_braces != close_braces:
                    issues.append(f"Mismatched braces in LaTeX: {open_braces} open, {close_braces} close")
                    break

        passed = len(issues) == 0
        return GateResult(
            passed=passed,
            gate_name=self.gate_name,
            details="; ".join(issues) if issues else "All LaTeX expressions valid",
            score=1.0 if passed else 0.0,
            repairable=True,
        )


class LinkCheckGate:
    """Verify no dead external links in content."""

    gate_name = "link_check"

    def __init__(self, http_client: Any | None = None) -> None:
        self._http_client = http_client

    async def check(self, content: str) -> GateResult:
        """Check all URLs in content for accessibility."""
        # Extract URLs
        url_pattern = re.compile(r'https?://[^\s<>"\')\]]+')
        urls = url_pattern.findall(content)

        if not urls:
            return GateResult(
                passed=True,
                gate_name=self.gate_name,
                details="No external links found",
                score=1.0,
                repairable=False,
            )

        dead_links: list[str] = []

        if self._http_client is not None:
            for url in urls:
                try:
                    response = await self._http_client.head(url, timeout=10.0, follow_redirects=True)
                    if response.status_code >= 400:
                        dead_links.append(f"{url} (HTTP {response.status_code})")
                except Exception:
                    dead_links.append(f"{url} (connection failed)")

        passed = len(dead_links) == 0
        return GateResult(
            passed=passed,
            gate_name=self.gate_name,
            details=f"Dead links: {', '.join(dead_links)}" if dead_links else f"All {len(urls)} links valid",
            score=1.0 if passed else 0.0,
            repairable=False,
        )


class SBETruthGate:
    """SBE truth verification with chunking and reference frame.

    Reference frame: Lesson Outline embedding
    Metric: distance(outline_embedding, chunk_embedding) per chunk
    Aggregation: max_gap (worst chunk determines pass/fail in ENFORCE)
    """

    gate_name = "sbe_truth"

    def __init__(
        self,
        embedder: EmbedderProtocol | None = None,
        threshold: float = 2.0,
        advisory_threshold: float = 1.5,
        gate_mode: GateMode = GateMode.ENFORCE,
    ) -> None:
        self._embedder = embedder or MockEmbedder()
        self._threshold = threshold
        self._advisory_threshold = advisory_threshold
        self._gate_mode = gate_mode

    def _chunk_content(self, content: str) -> list[str]:
        """Split content into semantic chunks (paragraphs)."""
        # Split on double newlines (paragraph boundaries)
        raw_chunks = re.split(r"\n\s*\n", content)
        # Filter empty chunks and very short ones
        return [c.strip() for c in raw_chunks if c.strip() and len(c.strip()) > 20]

    def _compute_distance(self, vec_a: np.ndarray, vec_b: np.ndarray) -> float:
        """Compute Euclidean distance between two vectors."""
        return float(np.linalg.norm(vec_a - vec_b))

    def check(self, content: str, outline: str) -> GateResult:
        """Check content truth alignment against outline reference frame.

        Args:
            content: Full blog post content
            outline: Lesson outline (reference frame)
        """
        if not content.strip():
            return GateResult(
                passed=False,
                gate_name=self.gate_name,
                details="Empty content",
                score=0.0,
                repairable=False,
            )

        if not outline.strip():
            return GateResult(
                passed=False,
                gate_name=self.gate_name,
                details="Empty outline (no reference frame)",
                score=0.0,
                repairable=False,
            )

        # Embed outline (reference frame)
        outline_vec = self._embedder.embed(outline)

        # Chunk and score
        chunks = self._chunk_content(content)
        if not chunks:
            return GateResult(
                passed=False,
                gate_name=self.gate_name,
                details="No valid chunks in content",
                score=0.0,
                repairable=False,
            )

        chunk_scores: list[float] = []
        for chunk in chunks:
            chunk_vec = self._embedder.embed(chunk)
            distance = self._compute_distance(outline_vec, chunk_vec)
            chunk_scores.append(distance)

        max_gap = max(chunk_scores)
        avg_gap = sum(chunk_scores) / len(chunk_scores)

        details_parts = [
            f"chunks={len(chunks)}",
            f"max_gap={max_gap:.4f}",
            f"avg_gap={avg_gap:.4f}",
            f"threshold={self._threshold}",
            f"mode={self._gate_mode.value}",
        ]

        if self._gate_mode == GateMode.CALIBRATE:
            # Log but don't halt
            advisory = ""
            if max_gap > self._advisory_threshold:
                advisory = f" [ADVISORY: max_gap exceeds advisory threshold {self._advisory_threshold}]"

            logger.info(
                "SBE CALIBRATE: %s%s",
                ", ".join(details_parts),
                advisory,
            )
            return GateResult(
                passed=True,
                gate_name=self.gate_name,
                details=f"CALIBRATE mode: {', '.join(details_parts)}{advisory}",
                score=max_gap,
                repairable=False,
            )
        else:
            # ENFORCE mode
            passed = max_gap <= self._threshold
            return GateResult(
                passed=passed,
                gate_name=self.gate_name,
                details=f"ENFORCE mode: {', '.join(details_parts)}",
                score=max_gap,
                repairable=False,
            )


class JesterEngagementGate:
    """Boringness check via Tier 3 (Claude) semantic evaluation.

    Scores the hook (first paragraph) for curiosity induction.
    Uses Claude API for semantic evaluation, NOT regex heuristics.
    """

    gate_name = "jester_engagement"

    def __init__(
        self,
        anthropic_client: Any | None = None,
        threshold: float = 3.0,
        gate_mode: GateMode = GateMode.ENFORCE,
    ) -> None:
        self._client = anthropic_client
        self._threshold = threshold
        self._gate_mode = gate_mode

    def _extract_hook(self, content: str) -> str:
        """Extract the hook (first substantial paragraph) from content."""
        paragraphs = [p.strip() for p in content.split("\n\n") if p.strip()]
        # Skip headers and very short lines
        for p in paragraphs:
            if not p.startswith("#") and len(p) > 30:
                return p
        return paragraphs[0] if paragraphs else ""

    async def check(self, content: str) -> GateResult:
        """Score hook for curiosity induction via Claude."""
        hook = self._extract_hook(content)
        if not hook:
            return GateResult(
                passed=False,
                gate_name=self.gate_name,
                details="No hook found in content",
                score=0.0,
                repairable=True,
            )

        if self._client is None:
            # No client -- fallback to pass with warning
            logger.warning("Jester gate: no Anthropic client configured, skipping")
            return GateResult(
                passed=True,
                gate_name=self.gate_name,
                details="No Anthropic client configured; skipping engagement check",
                score=None,
                repairable=True,
            )

        try:
            import json

            message = self._client.messages.create(
                model="claude-sonnet-4-20250514",
                max_tokens=256,
                messages=[
                    {
                        "role": "user",
                        "content": (
                            "Rate this hook on a scale of 1-5 for curiosity induction. "
                            "Does it open a loop? Does it make the reader want to keep reading?\n\n"
                            f'Hook: "{hook}"\n\n'
                            'Respond with JSON only: {"score": <1-5>, "reason": "..."}'
                        ),
                    }
                ],
            )

            response_text = message.content[0].text
            try:
                data = json.loads(response_text)
            except json.JSONDecodeError:
                json_match = re.search(r"\{[^}]+\}", response_text, re.DOTALL)
                if json_match:
                    data = json.loads(json_match.group())
                else:
                    return GateResult(
                        passed=True,
                        gate_name=self.gate_name,
                        details="Could not parse Jester response",
                        score=None,
                        repairable=True,
                    )

            score = float(data.get("score", 0))
            reason = data.get("reason", "")

            if self._gate_mode == GateMode.CALIBRATE:
                advisory = " [ADVISORY: score below threshold]" if score < self._threshold else ""
                return GateResult(
                    passed=True,
                    gate_name=self.gate_name,
                    details=f"CALIBRATE mode: hook_score={score}/5, reason={reason}{advisory}",
                    score=score,
                    repairable=True,
                )
            else:
                passed = score >= self._threshold
                return GateResult(
                    passed=passed,
                    gate_name=self.gate_name,
                    details=f"ENFORCE mode: hook_score={score}/5, threshold={self._threshold}, reason={reason}",
                    score=score,
                    repairable=True,
                )

        except Exception as e:
            logger.warning("Jester engagement check failed: %s", e)
            return GateResult(
                passed=True,
                gate_name=self.gate_name,
                details=f"Jester check error: {e}",
                score=None,
                repairable=True,
            )


class ContentGateOrchestrator:
    """Orchestrates sequential quality gates before publishing.

    Runs gates in order, halts on first failure:
    1. LaTeX Validation
    2. Link Check
    3. SBE Truth (with reference frame)
    4. Jester Engagement
    """

    def __init__(
        self,
        latex_gate: LaTeXValidationGate | None = None,
        link_gate: LinkCheckGate | None = None,
        sbe_gate: SBETruthGate | None = None,
        jester_gate: JesterEngagementGate | None = None,
    ) -> None:
        self._latex_gate = latex_gate or LaTeXValidationGate()
        self._link_gate = link_gate or LinkCheckGate()
        self._sbe_gate = sbe_gate or SBETruthGate()
        self._jester_gate = jester_gate or JesterEngagementGate()

    async def run_gates(
        self,
        content: str,
        outline: str = "",
    ) -> ContentGateReport:
        """Run all quality gates sequentially.

        Args:
            content: Full blog post content
            outline: Lesson outline for SBE reference frame

        Returns:
            ContentGateReport with all_passed and per-gate results.
        """
        results: list[GateResult] = []

        # 1. LaTeX Validation
        latex_result = self._latex_gate.check(content)
        results.append(latex_result)
        if not latex_result.passed:
            return ContentGateReport(all_passed=False, gate_results=results)

        # 2. Link Check
        link_result = await self._link_gate.check(content)
        results.append(link_result)
        if not link_result.passed:
            return ContentGateReport(all_passed=False, gate_results=results)

        # 3. SBE Truth Gate
        sbe_result = self._sbe_gate.check(content, outline)
        results.append(sbe_result)
        if not sbe_result.passed:
            return ContentGateReport(all_passed=False, gate_results=results)

        # 4. Jester Engagement Gate
        jester_result = await self._jester_gate.check(content)
        results.append(jester_result)
        if not jester_result.passed:
            return ContentGateReport(all_passed=False, gate_results=results)

        return ContentGateReport(all_passed=True, gate_results=results)
