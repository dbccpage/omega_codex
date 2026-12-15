"""
--- yaml
title: langwire_bridge
file_name: langwire_bridge.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/langwire_bridge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Langwire Bridge -- Measures Signified Truth from the langwire database.

Connects the SAS ArbitrageTrigger to the langwire database to calculate
real supply coverage based on existing key_phrases, documents, and texts.

The bridge provides:
    - Coverage queries against part_of_speech.key_phrases
    - Document density from documents.texts
    - Semantic transparency scoring

Sprint 132 -- The Arbitrageur's database connection.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class LangwireCoverage:
    """Coverage metrics from the langwire database for a single keyword.

    Attributes:
        keyword: The search term.
        phrase_matches: Number of matching key_phrases entries.
        document_count: Number of documents covering this topic.
        avg_semantic_transparency: Average semantic transparency score [0, 1].
        avg_frequency_score: Average frequency_score from key_phrases.
        supply_score: Composite supply coverage score [0, 1].
    """

    keyword: str
    phrase_matches: int
    document_count: int
    avg_semantic_transparency: float
    avg_frequency_score: float
    supply_score: float


def compute_supply_score(
    phrase_matches: int,
    document_count: int,
    avg_semantic_transparency: float,
    avg_frequency_score: float,
) -> float:
    """Compute composite supply coverage score.

    Formula:
        phrase_coverage = min(1.0, phrase_matches / 10)
        doc_coverage = min(1.0, document_count / 20)
        supply = 0.4 * phrase_coverage + 0.3 * doc_coverage +
                 0.2 * avg_semantic_transparency + 0.1 * avg_frequency_score

    Returns:
        Float in [0.0, 1.0]. 0.0 = no supply, 1.0 = fully saturated.
    """
    phrase_coverage = min(1.0, phrase_matches / 10.0) if phrase_matches else 0.0
    doc_coverage = min(1.0, document_count / 20.0) if document_count else 0.0

    supply = (
        0.4 * phrase_coverage
        + 0.3 * doc_coverage
        + 0.2 * min(1.0, avg_semantic_transparency)
        + 0.1 * min(1.0, avg_frequency_score)
    )
    return max(0.0, min(1.0, supply))


# SQL templates for langwire queries (parameterised, injection-safe)
PHRASE_MATCH_SQL = """
SELECT COUNT(*) AS match_count,
       COALESCE(AVG(semantic_transparency), 0) AS avg_transparency,
       COALESCE(AVG(frequency_score), 0) AS avg_frequency
FROM part_of_speech.key_phrases
WHERE original_phrase ILIKE %s
   OR translation ILIKE %s
   OR context ILIKE %s;
"""

DOCUMENT_COUNT_SQL = """
SELECT COUNT(DISTINCT d.id) AS doc_count
FROM documents.documents d
JOIN documents.texts t ON t.document_id = d.id
WHERE t.content ILIKE %s;
"""


class LangwireBridgeEngine(Engine):
    """Queries langwire database to measure Signified Truth (supply coverage).

    This engine does NOT connect to the database directly. Instead, it accepts
    pre-fetched query results in its input and computes supply scores. This
    keeps the engine pure and testable -- the database query layer is handled
    by the API route or orchestrator.

    Input content format:
        {
            "keywords": [
                {
                    "keyword": "quantum biology",
                    "phrase_matches": 7,
                    "document_count": 3,
                    "avg_semantic_transparency": 0.82,
                    "avg_frequency_score": 0.45,
                },
                ...
            ]
        }

    Output result format:
        {
            "coverages": [<LangwireCoverage as dict>, ...],
            "supply_map": {"keyword": supply_score, ...},
        }
    """

    name = "langwire_bridge"

    async def process(self, input: EngineInput) -> EngineOutput:
        """Compute supply coverage for each keyword."""
        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        keywords_data: list[dict[str, Any]] = content.get("keywords", [])
        if not keywords_data:
            return EngineOutput.failure(input.request_id, "no keywords provided")

        coverages: list[dict[str, Any]] = []
        supply_map: dict[str, float] = {}

        for kw_data in keywords_data:
            keyword = kw_data.get("keyword", "")
            phrase_matches = int(kw_data.get("phrase_matches", 0))
            document_count = int(kw_data.get("document_count", 0))
            avg_transparency = float(kw_data.get("avg_semantic_transparency", 0.0))
            avg_frequency = float(kw_data.get("avg_frequency_score", 0.0))

            supply = compute_supply_score(
                phrase_matches=phrase_matches,
                document_count=document_count,
                avg_semantic_transparency=avg_transparency,
                avg_frequency_score=avg_frequency,
            )

            coverage = LangwireCoverage(
                keyword=keyword,
                phrase_matches=phrase_matches,
                document_count=document_count,
                avg_semantic_transparency=avg_transparency,
                avg_frequency_score=avg_frequency,
                supply_score=supply,
            )

            coverages.append(
                {
                    "keyword": coverage.keyword,
                    "phrase_matches": coverage.phrase_matches,
                    "document_count": coverage.document_count,
                    "avg_semantic_transparency": coverage.avg_semantic_transparency,
                    "avg_frequency_score": coverage.avg_frequency_score,
                    "supply_score": round(coverage.supply_score, 4),
                }
            )
            supply_map[keyword] = round(supply, 4)

        return EngineOutput(
            request_id=input.request_id,
            result={
                "coverages": coverages,
                "supply_map": supply_map,
            },
            metadata={"engine": self.name, "keywords_scored": len(coverages)},
            success=True,
        )
