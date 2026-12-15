"""
--- yaml
title: retinue_distillery
file_name: distillery.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Coend Aggregation
substrate: Python
---

DISTILLERY: INVARIANT EXTRACTION + CORPUS RECORDING
=====================================================

Extracts invariant patterns from retinue conversations for
self-distillation. Records each turn as a DistillationRecord
to retinue_corpus.jsonl for later vectorization.

Phase 1 (this sprint): save records.
Phase 2+ (future): analyze corpus, extract invariants, crystallize into Python.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections import Counter
from datetime import datetime
from pathlib import Path
from typing import Any

from .types import CharacterTurn, DistillationRecord

# =============================================================================
# CORPUS PATH
# =============================================================================

_KNOWLEDGE_DIR = Path(__file__).resolve().parents[2] / ".intelligence" / ".knowledge"
_CORPUS_PATH = _KNOWLEDGE_DIR / "retinue_corpus.jsonl"


# =============================================================================
# FINDING TAG EXTRACTION
# =============================================================================

# Common code audit finding patterns
_FINDING_PATTERNS: list[tuple[str, str]] = [
    (r"unused.import", "unused_import"),
    (r"missing.type.hint", "missing_type_hint"),
    (r"hidden.coupling", "hidden_coupling"),
    (r"dead.code", "dead_code"),
    (r"circular.depend", "circular_dependency"),
    (r"security.vulnerab", "security_vulnerability"),
    (r"error.handling", "error_handling"),
    (r"race.condition", "race_condition"),
    (r"memory.leak", "memory_leak"),
    (r"naming.convention", "naming_convention"),
    (r"complexity", "high_complexity"),
    (r"duplication", "code_duplication"),
    (r"test.coverage", "test_coverage"),
    (r"invariant", "invariant_violation"),
    (r"latch.fail", "latch_failure"),
    (r"ESCALAT", "escalation"),
    (r"refactor", "refactor_needed"),
    (r"deprecated", "deprecated_usage"),
    (r"hardcoded", "hardcoded_value"),
    (r"TODO|FIXME|HACK", "technical_debt"),
]


def _extract_finding_tags(text: str) -> tuple[str, ...]:
    """Extract finding tags from a character's response text."""
    tags: list[str] = []
    lower = text.lower()
    for pattern, tag in _FINDING_PATTERNS:
        if re.search(pattern, lower if pattern.islower() else text):
            tags.append(tag)
    return tuple(sorted(set(tags)))


def _extract_confidence(text: str) -> float:
    """Extract a confidence score from the response.

    Looks for explicit confidence markers or estimates from language strength.
    """
    # Look for explicit confidence markers
    match = re.search(r"confidence[:\s]+(\d+(?:\.\d+)?)\s*%?", text, re.IGNORECASE)
    if match:
        val = float(match.group(1))
        return min(val / 100.0 if val > 1.0 else val, 1.0)

    # Estimate from language strength
    strong_markers = ["definitely", "clearly", "certainly", "critical", "must", "always"]
    weak_markers = ["maybe", "possibly", "might", "could", "unclear", "uncertain"]

    lower = text.lower()
    strong_count = sum(1 for m in strong_markers if m in lower)
    weak_count = sum(1 for m in weak_markers if m in lower)

    if strong_count > weak_count:
        return min(0.5 + strong_count * 0.1, 1.0)
    if weak_count > strong_count:
        return max(0.5 - weak_count * 0.1, 0.1)
    return 0.5


def _compute_input_hash(target_content: str, prior_context: str) -> str:
    """SHA-256 hash of (target_content + prior_context)."""
    combined = f"{target_content}\n---\n{prior_context}"
    return hashlib.sha256(combined.encode("utf-8")).hexdigest()


# =============================================================================
# DISTILLERY
# =============================================================================


class Distillery:
    """Extracts invariant patterns from retinue conversations for self-distillation.

    Phase 1: Record turns to corpus JSONL.
    Phase 2+: Analyze corpus for recurring patterns per character.
    """

    def __init__(self, corpus_path: Path | None = None) -> None:
        self._corpus_path = corpus_path or _CORPUS_PATH

    def record_turn(
        self,
        turn: CharacterTurn,
        context_hash: str,
        survived: bool,
        raw_response_path: str = "",
        session_id: str = "",
    ) -> DistillationRecord:
        """Parse a turn into a DistillationRecord and append to corpus.

        Parameters
        ----------
        turn:
            The character's turn.
        context_hash:
            SHA-256 of (target_content + prior_context).
        survived:
            Whether this finding persisted through the full pipeline.
        raw_response_path:
            Path to the per-character .md file.
        session_id:
            Session identifier.
        """
        record = DistillationRecord(
            input_hash=context_hash,
            character=turn.character,
            phase=turn.phase,
            finding_tags=_extract_finding_tags(turn.raw_response),
            confidence=_extract_confidence(turn.raw_response),
            survived=survived,
            raw_response_path=raw_response_path,
            session_id=session_id,
            timestamp=turn.timestamp or datetime.now().isoformat(),
        )

        self._append_to_corpus(record)
        return record

    def _append_to_corpus(self, record: DistillationRecord) -> None:
        """Append a DistillationRecord to the JSONL corpus file."""
        self._corpus_path.parent.mkdir(parents=True, exist_ok=True)

        # Format compatible with crystallize_cognition.py
        entry: dict[str, Any] = {
            "title": f"{record.character} {record.phase} on {record.raw_response_path.split('/')[-1] if '/' in record.raw_response_path else record.raw_response_path}",
            "description": ", ".join(record.finding_tags) if record.finding_tags else "no findings",
            "content": "",  # kept empty to save space; raw content is in the .md file
            "metadata": {
                "source_file": record.raw_response_path,
                "input_hash": record.input_hash,
                "character": record.character,
                "phase": record.phase,
                "finding_tags": list(record.finding_tags),
                "confidence": record.confidence,
                "survived": record.survived,
                "session_id": record.session_id,
                "timestamp": record.timestamp,
            },
        }

        with open(self._corpus_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry, ensure_ascii=False) + "\n")

    def compute_context_hash(self, target_content: str, prior_turns: list[CharacterTurn]) -> str:
        """Compute the input hash for distillation records."""
        prior_context = "\n".join(t.raw_response[:500] for t in prior_turns)
        return _compute_input_hash(target_content, prior_context)

    def analyze_corpus(self, min_runs: int = 10) -> dict[str, list[str]]:
        """Per character, return finding tags that appear in >80% of runs.

        Phase 2 implementation — returns empty if corpus is too small.

        Parameters
        ----------
        min_runs:
            Minimum number of sessions before analysis is meaningful.
        """
        if not self._corpus_path.exists():
            return {}

        # Load corpus
        char_sessions: dict[str, dict[str, set[str]]] = {}
        for line in self._corpus_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            try:
                entry = json.loads(line)
                meta = entry.get("metadata", {})
                char = meta.get("character", "")
                session = meta.get("session_id", "")
                tags = meta.get("finding_tags", [])
                if char and session:
                    char_sessions.setdefault(char, {}).setdefault(session, set()).update(tags)
            except (json.JSONDecodeError, TypeError):
                continue

        result: dict[str, list[str]] = {}
        for char, sessions in char_sessions.items():
            if len(sessions) < min_runs:
                continue
            tag_counter: Counter[str] = Counter()
            for tag_set in sessions.values():
                for tag in tag_set:
                    tag_counter[tag] += 1
            threshold = len(sessions) * 0.8
            invariant_tags = [tag for tag, count in tag_counter.items() if count >= threshold]
            if invariant_tags:
                result[char] = sorted(invariant_tags)

        return result


__all__ = [
    "Distillery",
]
