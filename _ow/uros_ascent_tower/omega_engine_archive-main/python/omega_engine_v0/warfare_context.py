"""
--- yaml
title: warfare_context
file_name: warfare_context.py
file_location: ~/anomalon/anomalon_kernel/application/services/warfare_context.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

War Engine (WE) - Cognitive warfare defense and epistemic quality scoring.

The War Engine is the CORE engine that all others call for quality assessment.
It provides:
- Epistemic quality scoring for content
- Cognitive exploitation detection for incoming content
- Counter-narrative generation (future)
- Threat assessment (future)

All content-producing engines (CCE, EE, NE, JE) should call WE before publishing
to ensure they don't send bullshit into the world.

See ADR-034-001 for the full architecture specification.
"""

from __future__ import annotations

import re
from typing import Any

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput


class WarEngine(Engine):
    """War Engine - Cognitive warfare defense, epistemic scoring.

    This is the CORE engine that all others call for quality assessment.
    It evaluates content for epistemic quality and detects manipulation.

    Supported tasks:
    - epistemic_score: Score content quality (0.0-1.0)
    - detect_exploitation: Detect cognitive manipulation patterns

    Example:
        we = WarEngine(registry)
        result = await we.process(EngineInput.create({
            "task": "epistemic_score",
            "text": "Some content to evaluate...",
        }))
        score = result.result["score"]  # 0.0-1.0
    """

    name = "war"

    # Indicators of honest, high-quality content
    HEDGING_PATTERNS = [
        r"\b(might|may|could|possibly|perhaps|likely|unlikely)\b",
        r"\b(I think|I believe|in my view|it seems|appears to)\b",
        r"\b(approximately|roughly|around|about)\b",
        r"\b(some|certain|many|few|several)\b",
        r"\b(uncertain|unclear|unknown)\b",
    ]

    # Indicators of low-quality or manipulative content
    MANIPULATION_PATTERNS = [
        r"\b(always|never|everyone|no one|impossible)\b",  # Absolutist language
        r"\b(obviously|clearly|undoubtedly|certainly|definitely)\b",  # False certainty
        r"!!!|!{2,}",  # Excessive punctuation
        r"\b(wake up|sheeple|they don't want you to know)\b",  # Conspiracy markers
        r"\b(BREAKING|URGENT|SHOCKING)\b",  # Clickbait markers
    ]

    # Positive indicators
    SOURCE_PATTERNS = [
        r"\[[\d]+\]",  # Citation markers [1], [2]
        r"according to",
        r"research shows|studies indicate|data suggests",
        r"source:|reference:|citation:",
    ]

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process a War Engine request.

        Args:
            input: EngineInput with content dict containing:
                - task: "epistemic_score" or "detect_exploitation"
                - text: Content to analyze

        Returns:
            EngineOutput with task-specific results.
        """
        if not isinstance(input.content, dict):
            return EngineOutput.failure(
                input.request_id,
                "War Engine requires content to be a dict with 'task' and 'text' keys",
            )

        task = input.content.get("task")
        text = input.content.get("text", "")

        if task == "epistemic_score":
            score = await self._score_epistemic_quality(text)
            return EngineOutput(
                request_id=input.request_id,
                result={"score": score, "task": "epistemic_score"},
                epistemic_score=score,
            )

        elif task == "detect_exploitation":
            analysis = await self._detect_exploitation(text)
            # Exploitation score is inverse of epistemic quality
            score = 1.0 - analysis["epistemic_score"]
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "exploitation_score": score,
                    "patterns_found": analysis["manipulation_count"],
                    "task": "detect_exploitation",
                },
                epistemic_score=analysis["epistemic_score"],
            )

        else:
            return EngineOutput.failure(
                input.request_id,
                f"Unknown task: {task}. Supported: epistemic_score, detect_exploitation",
            )

    async def _score_epistemic_quality(self, text: str) -> float:
        """Score content for epistemic quality.

        Evaluates:
        - Hedging language (honest uncertainty) +
        - Source citations +
        - Manipulation patterns -
        - Absolutist language -

        Args:
            text: Content to evaluate.

        Returns:
            Score from 0.0 (bullshit) to 1.0 (high quality).
        """
        if not text or not text.strip():
            return 0.5  # Neutral for empty content

        text_lower = text.lower()
        word_count = len(text.split())

        # Start with neutral score
        score = 0.5

        # Positive: Hedging language indicates honest uncertainty
        hedging_count = sum(len(re.findall(pattern, text_lower, re.IGNORECASE)) for pattern in self.HEDGING_PATTERNS)
        hedging_ratio = min(hedging_count / max(word_count, 1) * 10, 0.2)
        score += hedging_ratio

        # Positive: Source citations indicate research backing
        source_count = sum(len(re.findall(pattern, text_lower, re.IGNORECASE)) for pattern in self.SOURCE_PATTERNS)
        source_bonus = min(source_count * 0.05, 0.15)
        score += source_bonus

        # Negative: Manipulation patterns
        manipulation_count = sum(
            len(re.findall(pattern, text, re.IGNORECASE)) for pattern in self.MANIPULATION_PATTERNS
        )
        manipulation_penalty = min(manipulation_count * 0.08, 0.4)
        score -= manipulation_penalty

        # Clamp to [0.0, 1.0]
        return max(0.0, min(1.0, score))

    async def _detect_exploitation(self, text: str) -> dict[str, Any]:
        """Detect cognitive exploitation patterns in content.

        Args:
            text: Content to analyze.

        Returns:
            Dict with analysis results including epistemic_score and pattern counts.
        """
        manipulation_count = sum(
            len(re.findall(pattern, text, re.IGNORECASE)) for pattern in self.MANIPULATION_PATTERNS
        )

        epistemic_score = await self._score_epistemic_quality(text)

        return {
            "epistemic_score": epistemic_score,
            "manipulation_count": manipulation_count,
            "word_count": len(text.split()),
        }
