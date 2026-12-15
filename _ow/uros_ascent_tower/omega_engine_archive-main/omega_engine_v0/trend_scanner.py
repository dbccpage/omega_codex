"""
--- yaml
title: trend_scanner
file_name: trend_scanner.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/trend_scanner.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Trend Scanner Engine -- The Trend Hunter.

Ingests trending keywords from social platforms (X/Reddit) and projects
them into Signifier Space: a vector representation of public demand.

Each SignifierVector has:
    - keyword: The trending term or phrase.
    - demand_score: Normalised popularity (0.0 - 1.0).
    - velocity: Rate of demand increase (positive = accelerating).
    - platform: Source platform identifier.
    - category: Topical bucket (physics, art_history, quantum_biology, ...).

The Trend Scanner emits events to the Event Spine and produces a ranked
list of SignifierVectors for the ArbitrageTrigger to score.

Sprint 133 -- Agent 1: The Trend Hunter.
"""

from __future__ import annotations

import hashlib
import logging
import re
import time
from dataclasses import dataclass
from enum import Enum
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


class Platform(str, Enum):
    """Supported social platforms for trend ingestion."""

    X = "x"
    REDDIT = "reddit"
    YOUTUBE = "youtube"
    TIKTOK = "tiktok"
    MANUAL = "manual"  # Injected by human operator


class Language(str, Enum):
    """Language classification for bilingual (EN/RU) keyword ingestion."""

    EN = "en"
    RU = "ru"
    BILINGUAL = "bilingual"


# Cyrillic Unicode range: U+0400 - U+04FF
_CYRILLIC_RE = re.compile(r"[\u0400-\u04ff]")
_LATIN_RE = re.compile(r"[a-zA-Z]")


def detect_language(text: str) -> Language:
    """Detect language based on script presence.

    Returns Language.RU if Cyrillic characters are found with no Latin,
    Language.BILINGUAL if both scripts are present, Language.EN otherwise.
    """
    has_cyrillic = bool(_CYRILLIC_RE.search(text))
    has_latin = bool(_LATIN_RE.search(text))
    if has_cyrillic and has_latin:
        return Language.BILINGUAL
    if has_cyrillic:
        return Language.RU
    return Language.EN


@dataclass(frozen=True)
class SignifierVector:
    """A point in Signifier Space representing public demand for a topic.

    Attributes:
        keyword: The trending term / phrase.
        demand_score: Normalised popularity in [0.0, 1.0].
        velocity: Rate of demand change. Positive = accelerating trend.
        platform: Source platform.
        category: Topical bucket for routing (e.g. 'physics', 'art_history').
        language: Detected language of the keyword (en, ru, bilingual).
        content_hash: SHA-256 of the normalised keyword (for dedup).
    """

    keyword: str
    demand_score: float
    velocity: float
    platform: str
    category: str
    language: str
    content_hash: str

    @classmethod
    def create(
        cls,
        keyword: str,
        demand_score: float,
        velocity: float = 0.0,
        platform: str = Platform.MANUAL,
        category: str = "general",
        language: str | None = None,
    ) -> SignifierVector:
        """Factory with auto-generated content_hash and language detection."""
        normalised = " ".join(keyword.strip().lower().split())
        content_hash = hashlib.sha256(normalised.encode("utf-8")).hexdigest()
        detected_lang = language if language else detect_language(keyword).value
        return cls(
            keyword=normalised,
            demand_score=max(0.0, min(1.0, demand_score)),
            velocity=velocity,
            platform=platform if isinstance(platform, str) else platform.value,
            category=category,
            language=detected_lang,
            content_hash=content_hash,
        )


# ---------------------------------------------------------------------------
# Category classifier (Tier 0 -- deterministic, zero LLM cost)
# ---------------------------------------------------------------------------

_CATEGORY_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    # -- English patterns --
    (re.compile(r"\b(quantum|qft|qcd|hilbert|entangle|superposition)\b", re.I), "physics"),
    (re.compile(r"\b(spinor|tensor|manifold|topology|riemann|fourier)\b", re.I), "mathematics"),
    (re.compile(r"\b(art\s*history|renaissance|baroque|impressionism|cubism)\b", re.I), "art_history"),
    (re.compile(r"\b(russian|russian\s*art|soviet|constructivism|suprematism)\b", re.I), "russian_culture"),
    (re.compile(r"\b(quantum\s*bio|photosynthesis\s*quantum|enzyme\s*tunnel)\b", re.I), "quantum_biology"),
    (re.compile(r"\b(string\s*theory|ruliad|wolfram|multiverse)\b", re.I), "frontier_physics"),
    (re.compile(r"\b(machine\s*learn|neural\s*net|transformer|llm|diffusion)\b", re.I), "ai_ml"),
    (re.compile(r"\b(scam|fraud|catfish|romance\s*scam|pig\s*butcher)\b", re.I), "scam_detection"),
    # -- Russian physics terms --
    (re.compile(r"(квантовый|суперпозиция|запутанность|поле|частица)", re.I), "physics"),
    # -- Russian math terms --
    (re.compile(r"(тензор|многообразие|топология|группа|алгебра)", re.I), "mathematics"),
    # -- Russian literature / culture --
    (re.compile(r"(Пушкин|Толстой|Достоевский|Чехов|литература|поэзия)", re.I), "russian_culture"),
    # -- Russian art --
    (re.compile(r"(авангард|Кандинский|Малевич|Шагал|иконопись)", re.I), "russian_culture"),
    # -- Russian scam terms --
    (re.compile(r"(мошенничество|обман|развод|лохотрон)", re.I), "scam_detection"),
]


def classify_keyword(keyword: str) -> str:
    """Classify a keyword into a topical category.

    Deterministic regex match (Tier 0). Falls back to 'general'.
    """
    for pattern, category in _CATEGORY_PATTERNS:
        if pattern.search(keyword):
            return category
    return "general"


# ---------------------------------------------------------------------------
# Engine configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrendScannerConfig:
    """Immutable configuration for the Trend Scanner."""

    min_demand_score: float = 0.1
    max_results: int = 50
    dedup_window_hashes: int = 500
    velocity_decay: float = 0.95


# ---------------------------------------------------------------------------
# Engine implementation
# ---------------------------------------------------------------------------


class TrendScannerEngine(Engine):
    """Ingests trending keywords and projects them into Signifier Space.

    Input content format:
        {
            "trends": [
                {"keyword": "quantum biology", "score": 0.85, "platform": "x"},
                {"keyword": "spinors explained", "score": 0.72, "platform": "youtube"},
                ...
            ]
        }

    Output result format:
        {
            "signifiers": [<SignifierVector as dict>, ...],
            "count": int,
            "dropped_count": int,
        }
    """

    name = "trend_scanner"

    def __init__(
        self,
        config: TrendScannerConfig | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or TrendScannerConfig()
        self._seen_hashes: list[str] = []

    async def process(self, input: EngineInput) -> EngineOutput:
        """Ingest raw trend data and produce ranked SignifierVectors."""
        t0 = time.perf_counter()

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict with 'trends' list")

        raw_trends: list[dict[str, Any]] = content.get("trends", [])
        if not raw_trends:
            return EngineOutput.failure(input.request_id, "no trends provided")

        signifiers: list[dict[str, Any]] = []
        dropped = 0

        for item in raw_trends:
            keyword = item.get("keyword", "")
            score = float(item.get("score", 0.0))
            platform = item.get("platform", Platform.MANUAL.value)
            velocity = float(item.get("velocity", 0.0))

            if not keyword.strip():
                dropped += 1
                continue

            if score < self.config.min_demand_score:
                dropped += 1
                continue

            category = item.get("category") or classify_keyword(keyword)

            sv = SignifierVector.create(
                keyword=keyword,
                demand_score=score,
                velocity=velocity,
                platform=platform,
                category=category,
            )

            # Dedup within rolling window
            if sv.content_hash in self._seen_hashes:
                dropped += 1
                continue

            self._seen_hashes.append(sv.content_hash)
            if len(self._seen_hashes) > self.config.dedup_window_hashes:
                self._seen_hashes = self._seen_hashes[-self.config.dedup_window_hashes :]

            signifiers.append(
                {
                    "keyword": sv.keyword,
                    "demand_score": sv.demand_score,
                    "velocity": sv.velocity,
                    "platform": sv.platform,
                    "category": sv.category,
                    "language": sv.language,
                    "content_hash": sv.content_hash,
                }
            )

        # Rank by demand_score descending, then velocity descending
        signifiers.sort(key=lambda s: (-s["demand_score"], -s["velocity"]))
        signifiers = signifiers[: self.config.max_results]

        latency_ms = (time.perf_counter() - t0) * 1000

        return EngineOutput(
            request_id=input.request_id,
            result={
                "signifiers": signifiers,
                "count": len(signifiers),
                "dropped_count": dropped,
            },
            metadata={
                "engine": self.name,
                "latency_ms": round(latency_ms, 2),
                "raw_count": len(raw_trends),
            },
            success=True,
        )
