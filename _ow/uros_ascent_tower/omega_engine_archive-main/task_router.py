"""
--- yaml
title: task_router
file_name: task_router.py
file_location: ~/anomalon/anomalon_kernel/application/services/task_router.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Task Router Engine -- Sprint 121, STORY-121-001; Sprint 127 Tier 0 upgrade.

Classifies incoming tasks by complexity using keyword heuristics or an optional
Ollama micro-model (Qwen2.5-0.5B) and recommends a tier:

- Tier 0: Deterministic tasks (regex match, no LLM needed). Sprint 127.
- Tier 1: Simple tasks (micro-model / cached response).
- Tier 1.5: Hardware pressure valve -- offloads to Claude 3.5 Haiku API
  when context_length > 10 000 tokens OR GPU load > 0.8. Sprint 132.
- Tier 2: Moderate tasks (local reasoning model).
- Tier 3: Complex tasks (cloud / Claude API).

Sprint 127 additions:
- Tier 0 deterministic routing via regex pattern matching.
- ``router_micro`` integration for micro-model classification.
- ``execute_tier_0`` static method for executing deterministic tasks.

Sprint 132 additions:
- Hardware-aware Tier 1.5 pressure valve routing.
- ``HardwareSnapshot`` integration for GPU/RAM monitoring.
- Automatic escalation to Haiku API when local resources are constrained.

Follows ADR-034-001 (Unified Engine Architecture).
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from typing import Any

import httpx
import structlog

from anomalon_kernel.application.services.service_lib.events.sprint_events import (
    EventType,
    InMemoryEventStore,
    SprintEvent,
)
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput

logger = structlog.get_logger(__name__)


# ---------------------------------------------------------------------------
# Keyword sets for heuristic classification
# ---------------------------------------------------------------------------

_CODE_KEYWORDS: frozenset[str] = frozenset(
    {
        "implement",
        "function",
        "class",
        "code",
        "refactor",
        "debug",
        "compile",
        "parse",
        "algorithm",
        "migration",
        "endpoint",
    }
)

_REASONING_KEYWORDS: frozenset[str] = frozenset(
    {
        "analyze",
        "design",
        "architecture",
        "strategy",
        "optimize",
        "evaluate",
        "compare",
        "trade-off",
        "tradeoff",
        "distributed",
    }
)

_CREATIVE_KEYWORDS: frozenset[str] = frozenset(
    {
        "write",
        "generate",
        "create",
        "compose",
        "draft",
        "brainstorm",
    }
)

_SIMPLE_KEYWORDS: frozenset[str] = frozenset(
    {
        "list",
        "show",
        "status",
        "check",
        "count",
        "version",
        "help",
    }
)


# ---------------------------------------------------------------------------
# Tier 0 deterministic patterns -- Sprint 127
# ---------------------------------------------------------------------------

_TIER_0_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bsummarize\s+log\b", re.IGNORECASE), "summarize_log"),
    (re.compile(r"\bextract\s+json\b", re.IGNORECASE), "extract_json"),
    (re.compile(r"\bformat\s+text\b", re.IGNORECASE), "format_text"),
    (re.compile(r"\bcount\s+(lines|words|chars)\b", re.IGNORECASE), "count_text"),
    (re.compile(r"\blist\s+files\b", re.IGNORECASE), "list_files"),
    (re.compile(r"\bvalidate\s+(json|yaml|toml)\b", re.IGNORECASE), "validate_format"),
    (re.compile(r"\bparse\s+(csv|json|yaml|xml)\b", re.IGNORECASE), "parse_format"),
    (re.compile(r"\bregex\s+(match|search|replace)\b", re.IGNORECASE), "regex_op"),
    (re.compile(r"\bsort\s+(lines|list|data)\b", re.IGNORECASE), "sort_data"),
    (re.compile(r"\bdiff\s+(files|text)\b", re.IGNORECASE), "diff_content"),
]


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TaskMetadata:
    """Immutable metadata about a task to be routed."""

    task_description: str
    token_estimate: int = 0
    has_code: bool = False
    risk_level: str = "low"
    domain: str = "general"
    complexity_signals: list[str] = field(default_factory=list)


@dataclass(frozen=True)
class TierRecommendation:
    """Immutable recommendation from the router."""

    recommended_tier: float
    confidence: float
    reasoning: str
    fallback_tier: int


@dataclass(frozen=True)
class TaskRouterConfig:
    """Immutable configuration for the Task Router."""

    ollama_base_url: str = "http://localhost:11434"
    model_name: str = "qwen2.5:0.5b"
    use_model: bool = False
    complexity_threshold: float = 0.6
    risk_escalation: bool = True
    enable_tier_0: bool = True
    # Sprint 132 -- Tier 1.5 pressure valve
    enable_tier_1_5: bool = True
    tier_1_5_context_threshold: int = 10_000
    tier_1_5_gpu_load_threshold: float = 0.8
    tier_1_5_hw_cache_ttl_seconds: float = 2.0


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------


class TaskRouterEngine(Engine):
    """Route tasks to the appropriate inference tier.

    Uses keyword-based heuristics by default. When ``config.use_model`` is
    ``True``, falls back to heuristic on model error.

    Follows ADR-034-001.
    """

    name = "task_router"

    def __init__(
        self,
        config: TaskRouterConfig | None = None,
        event_store: InMemoryEventStore | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or TaskRouterConfig()
        self.event_store = event_store or InMemoryEventStore()
        # Sprint 132: cached hardware snapshot to avoid nvidia-smi per request
        self._hw_snapshot_cache: Any = None
        self._hw_snapshot_ts: float = 0.0

    # -- helpers -------------------------------------------------------------

    def _emit(self, phase: str, event_type: EventType, **metadata: object) -> None:
        self.event_store.append(
            SprintEvent(
                event_type=event_type,
                sprint_id="task_router",
                phase=phase,
                metadata=dict(metadata),
            )
        )

    def _heuristic_classify(self, description: str) -> tuple[float, list[str]]:
        """Score task complexity from keywords.

        Returns:
            (score, signals) where score in [0, 1] and signals lists matched categories.
        """
        words = set(description.lower().split())
        score = 0.0
        signals: list[str] = []

        code_hits = words & _CODE_KEYWORDS
        if code_hits:
            score += 0.25
            signals.append(f"code:{','.join(sorted(code_hits))}")

        reasoning_hits = words & _REASONING_KEYWORDS
        if reasoning_hits:
            score += 0.3
            signals.append(f"reasoning:{','.join(sorted(reasoning_hits))}")

        creative_hits = words & _CREATIVE_KEYWORDS
        if creative_hits:
            score += 0.15
            signals.append(f"creative:{','.join(sorted(creative_hits))}")

        simple_hits = words & _SIMPLE_KEYWORDS
        if simple_hits:
            score -= 0.2
            signals.append(f"simple:{','.join(sorted(simple_hits))}")

        return max(0.0, min(1.0, score)), signals

    @staticmethod
    def _score_to_tier(score: float) -> int:
        if score < 0.3:
            return 1
        if score < 0.6:
            return 2
        return 3

    def _check_tier_0(self, description: str) -> tuple[str, str] | None:
        """Check if the task matches a Tier 0 deterministic pattern.

        Returns:
            (pattern_name, matched_text) if matched, None otherwise.
        """
        for pattern, name in _TIER_0_PATTERNS:
            match = pattern.search(description)
            if match:
                return name, match.group()
        return None

    def _get_hardware_snapshot(self) -> Any:
        """Return a cached HardwareSnapshot, refreshing if stale."""
        now = time.monotonic()
        if self._hw_snapshot_cache is None or (now - self._hw_snapshot_ts) > self.config.tier_1_5_hw_cache_ttl_seconds:
            try:
                from backend.functions.system.hardware_monitor import get_hardware_snapshot

                self._hw_snapshot_cache = get_hardware_snapshot()
            except Exception:
                logger.debug("hardware_monitor_unavailable")
                self._hw_snapshot_cache = None
            self._hw_snapshot_ts = now
        return self._hw_snapshot_cache

    def _check_tier_1_5(
        self,
        context_length: int,
    ) -> tuple[bool, str]:
        """Check whether the task should be routed to Tier 1.5 (Haiku API).

        Tier 1.5 activates when:
        - context_length > threshold (default 10 000 tokens), OR
        - GPU utilization > threshold (default 0.8), OR
        - GPU VRAM is under pressure (>85% used).

        Returns:
            (should_escalate, reason)
        """
        reasons: list[str] = []

        if context_length > self.config.tier_1_5_context_threshold:
            reasons.append(f"context_length={context_length} > {self.config.tier_1_5_context_threshold}")

        snapshot = self._get_hardware_snapshot()
        if snapshot is not None:
            if snapshot.gpu_available and snapshot.gpu_load >= self.config.tier_1_5_gpu_load_threshold:
                reasons.append(f"gpu_load={snapshot.gpu_load:.2f} >= {self.config.tier_1_5_gpu_load_threshold}")
            if snapshot.gpu_available and snapshot.gpu_memory_load >= 0.85:
                reasons.append(f"gpu_vram={snapshot.gpu_memory_load:.2f} >= 0.85")

        if reasons:
            return True, "; ".join(reasons)
        return False, ""

    @staticmethod
    def execute_tier_0(task_type: str, content: str) -> dict[str, Any]:
        """Execute a Tier 0 deterministic task.

        Args:
            task_type: The matched pattern name from _check_tier_0.
            content: The raw input content to process.

        Returns:
            Dict with 'result' key and task-specific output.
        """
        if task_type == "count_text":
            lines = content.count("\n") + (1 if content else 0)
            words = len(content.split())
            chars = len(content)
            return {"result": {"lines": lines, "words": words, "chars": chars}}

        if task_type == "validate_format":
            try:
                json.loads(content)
                return {"result": {"valid": True, "format": "json"}}
            except (json.JSONDecodeError, TypeError):
                return {"result": {"valid": False, "format": "json", "error": "invalid JSON"}}

        if task_type == "sort_data":
            sorted_lines = sorted(content.splitlines())
            return {"result": "\n".join(sorted_lines)}

        # Default: return content unchanged with task_type label
        return {"result": content, "task_type": task_type, "note": "passthrough"}

    async def _try_micro_router(
        self, description: str, context: dict[str, Any] | None = None
    ) -> TierRecommendation | None:
        """Attempt classification via the micro-model router function.

        Falls back to None on any failure (Ollama offline, timeout, parse error).
        """
        try:
            from backend.functions.router_micro import task_router_micro

            result = await task_router_micro(
                description,
                context,
                ollama_base_url=self.config.ollama_base_url,
                model=self.config.model_name,
            )
            if result is None:
                return None
            return TierRecommendation(
                recommended_tier=result.tier,
                confidence=0.75,  # Micro-model gets moderate confidence
                reasoning=f"[micro] {result.reasoning}",
                fallback_tier=min(result.tier + 1, 3),
            )
        except Exception:
            logger.debug("micro_router_unavailable")
            return None

    async def _model_classify(self, description: str) -> TierRecommendation | None:
        """Attempt classification via Ollama micro-model.

        Returns ``None`` on any error so the caller can fall back to heuristic.
        """
        prompt = (
            "Classify this task's complexity as tier 1 (simple), 2 (moderate), "
            'or 3 (complex). Return JSON: {"tier": int, "confidence": float, '
            f'"reasoning": str}}.\n\nTask: {description}'
        )

        try:
            async with httpx.AsyncClient(
                base_url=self.config.ollama_base_url,
                timeout=30.0,
            ) as client:
                resp = await client.post(
                    "/api/generate",
                    json={
                        "model": self.config.model_name,
                        "prompt": prompt,
                        "stream": False,
                    },
                )
                resp.raise_for_status()
                data = resp.json()
                parsed = json.loads(data["response"])
                return TierRecommendation(
                    recommended_tier=int(parsed["tier"]),
                    confidence=float(parsed["confidence"]),
                    reasoning=f"[model] {parsed['reasoning']}",
                    fallback_tier=min(int(parsed["tier"]) + 1, 3),
                )
        except Exception:
            logger.debug("model_classification_failed")
            return None

    # -- Convenience API -----------------------------------------------------

    async def route_task(self, prompt: str, context: dict[str, Any] | None = None) -> dict[str, Any]:
        """Route a task description to the appropriate tier.

        Convenience wrapper around ``process()`` for callers that just want
        a tier recommendation from a plain string.

        Args:
            prompt: The task description to classify.
            context: Optional metadata forwarded to the engine pipeline.

        Returns:
            Dict with ``recommended_tier``, ``confidence``, ``reasoning``, etc.

        Raises:
            RuntimeError: If routing fails (``success=False``).
        """
        engine_input = EngineInput.create(
            content={"task_description": prompt},
            context=context,
        )
        output = await self.process(engine_input)
        if not output.success:
            raise RuntimeError(output.error or "route_task failed")
        return output.result

    # -- Engine interface ----------------------------------------------------

    async def process(self, input: EngineInput) -> EngineOutput:
        """Route a task to a tier.

        ``input.content`` must be a dict with at least ``task_description``.
        Optional keys: ``risk_level``, ``token_estimate``, ``has_code``, ``domain``.
        """
        self._emit("process", EventType.PHASE_START)

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict with 'task_description'")

        description = content.get("task_description", "")
        if not description:
            return EngineOutput.failure(input.request_id, "task_description is empty")

        risk_level = content.get("risk_level", "low")
        token_estimate = content.get("token_estimate", 0)
        has_code = content.get("has_code", False)
        domain = content.get("domain", "general")

        # -- Tier 0: deterministic pattern match (Sprint 127) ----------------
        if self.config.enable_tier_0:
            tier_0_match = self._check_tier_0(description)
            if tier_0_match:
                pattern_name, matched_text = tier_0_match
                self._emit("process", EventType.PHASE_COMPLETE, tier=0, pattern=pattern_name)
                return EngineOutput(
                    request_id=input.request_id,
                    result={
                        "recommended_tier": 0,
                        "confidence": 1.0,
                        "reasoning": f"[tier0] deterministic match: {pattern_name} ({matched_text})",
                        "fallback_tier": 1,
                        "complexity_score": 0.0,
                        "complexity_signals": [f"tier0:{pattern_name}"],
                        "task_description": description,
                        "risk_level": risk_level,
                        "domain": domain,
                        "tier_0_task_type": pattern_name,
                    },
                    success=True,
                    metadata={"engine": self.name},
                )

        # -- Tier 1.5: hardware pressure valve (Sprint 132) ----------------
        if self.config.enable_tier_1_5:
            escalate, tier_1_5_reason = self._check_tier_1_5(token_estimate)
            if escalate:
                self._emit(
                    "process",
                    EventType.PHASE_COMPLETE,
                    tier=1.5,
                    reason=tier_1_5_reason,
                )
                return EngineOutput(
                    request_id=input.request_id,
                    result={
                        "recommended_tier": 1.5,
                        "confidence": 0.95,
                        "reasoning": f"[tier1.5] pressure valve: {tier_1_5_reason}",
                        "fallback_tier": 3,
                        "complexity_score": 0.0,
                        "complexity_signals": ["tier1.5:pressure_valve"],
                        "task_description": description,
                        "risk_level": risk_level,
                        "domain": domain,
                        "tier_1_5_reason": tier_1_5_reason,
                        "model_hint": "claude-3-5-haiku-20241022",
                        "use_prompt_caching": True,
                    },
                    success=True,
                    metadata={"engine": self.name},
                )

        # Try micro-router, then legacy model classification
        recommendation: TierRecommendation | None = None
        if self.config.use_model:
            recommendation = await self._try_micro_router(description, input.context)
            if recommendation is None:
                recommendation = await self._model_classify(description)

        # Fall back to heuristic
        if recommendation is None:
            score, signals = self._heuristic_classify(description)
            if has_code:
                score = min(1.0, score + 0.15)
                signals.append("has_code")
            tier = self._score_to_tier(score)
            confidence = 0.9 - 0.2 * score  # Higher confidence for simpler tasks
            recommendation = TierRecommendation(
                recommended_tier=tier,
                confidence=round(max(0.0, min(1.0, confidence)), 2),
                reasoning=f"[heuristic] signals={signals}, score={score:.2f}",
                fallback_tier=min(tier + 1, 3),
            )
            complexity_signals = signals
        else:
            score = 0.0
            complexity_signals = []

        # Risk escalation
        final_tier = recommendation.recommended_tier
        if self.config.risk_escalation and risk_level == "high":
            final_tier = 3

        # Token budget escalation
        if token_estimate > 2000:
            final_tier = 3

        result = {
            "recommended_tier": final_tier,
            "confidence": recommendation.confidence,
            "reasoning": recommendation.reasoning,
            "fallback_tier": recommendation.fallback_tier,
            "complexity_score": score,
            "complexity_signals": complexity_signals,
            "task_description": description,
            "risk_level": risk_level,
            "domain": domain,
        }

        self._emit("process", EventType.PHASE_COMPLETE, tier=final_tier)

        return EngineOutput(
            request_id=input.request_id,
            result=result,
            success=True,
            metadata={"engine": self.name},
        )
