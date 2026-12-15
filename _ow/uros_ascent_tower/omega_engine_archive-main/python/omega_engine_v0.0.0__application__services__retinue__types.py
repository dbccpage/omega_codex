"""
--- yaml
title: retinue_types
file_name: types.py
file_location: ~/anomalon/anomalon_kernel/engines/retinue/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

RETINUE TYPES: DOMAIN PRIMITIVES FOR ADVERSARIAL CODE AUDIT
=============================================================

Frozen dataclasses for the live adversarial audit pipeline.
AuditTarget, CharacterTurn, Escalation, DistillationRecord,
and AuditSession.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class AuditTarget:
    """A file selected for adversarial audit.

    Attributes
    ----------
    file_path:
        Relative path to the file.
    content:
        Full text content of the file.
    selection_reason:
        Why this file was selected (e.g. 'goo_inventory', 'user_specified', 'glob').
    """

    file_path: str
    content: str
    selection_reason: str


@dataclass(frozen=True, slots=True)
class CharacterTurn:
    """One character's contribution to the audit of a single target.

    Attributes
    ----------
    character:
        Character name (e.g. 'monkey', 'jester').
    tier:
        CosmicTier integer value.
    phase:
        Pipeline phase (e.g. 'EXPAND', 'PRUNE', 'JUDGE').
    raw_response:
        Full text response from the LLM (or local computation).
    structured_output:
        Parsed JSON output if applicable, else None.
    latch_results:
        Latch validation results if applicable (constraint -> 'pass'/'fail').
    token_count:
        Estimated token count for the response.
    duration_ms:
        Wall-clock duration in milliseconds.
    timestamp:
        ISO-format timestamp of turn completion.
    target_file:
        Which file this turn was for.
    error:
        Error message if the LLM call failed, else empty string.
    """

    character: str
    tier: int
    phase: str
    raw_response: str
    structured_output: dict | None = None
    latch_results: dict[str, str] | None = None
    token_count: int = 0
    duration_ms: float = 0.0
    timestamp: str = ""
    target_file: str = ""
    error: str = ""


@dataclass(frozen=True, slots=True)
class Escalation:
    """An unresolved issue escalated to ooutwire / Claude Code Opus.

    Attributes
    ----------
    target_file:
        The file path that triggered escalation.
    question:
        The specific question needing a higher-tier answer.
    context_summary:
        Summary of what the retinue found and where they got stuck.
    prompt_path:
        Path to the generated escalation_prompt.md.
    originating_character:
        Which character triggered the escalation.
    reason:
        Escalation reason: 'latch_failure', 'explicit_escalate', 'unresolved_verification'.
    """

    target_file: str
    question: str
    context_summary: str
    prompt_path: str
    originating_character: str
    reason: str


@dataclass(frozen=True, slots=True)
class DistillationRecord:
    """A single turn record for the distillery corpus.

    Written to retinue_corpus.jsonl for later vectorization and invariant
    extraction.

    Attributes
    ----------
    input_hash:
        SHA-256 of (target_content + prior_context).
    character:
        Character name.
    phase:
        Pipeline phase.
    finding_tags:
        Extracted categories from the character's output.
    confidence:
        How strongly the character asserted the finding (0.0-1.0).
    survived:
        True if finding persisted through the full pipeline.
    raw_response_path:
        Path to the per-character .md file.
    session_id:
        Session identifier.
    timestamp:
        ISO-format timestamp.
    """

    input_hash: str
    character: str
    phase: str
    finding_tags: tuple[str, ...]
    confidence: float
    survived: bool
    raw_response_path: str
    session_id: str
    timestamp: str


@dataclass(frozen=True, slots=True)
class AuditSession:
    """A complete audit session spanning all targets and characters.

    Attributes
    ----------
    session_id:
        Unique session identifier.
    targets:
        Files that were audited.
    turns:
        All character turns across all targets.
    escalations:
        Unresolved issues escalated to ooutwire.
    total_tokens:
        Sum of all token counts.
    total_cost_usd:
        Estimated total cost.
    started_at:
        ISO-format start timestamp.
    finished_at:
        ISO-format end timestamp.
    session_dir:
        Path to the session output directory.
    """

    session_id: str
    targets: tuple[AuditTarget, ...]
    turns: tuple[CharacterTurn, ...]
    escalations: tuple[Escalation, ...] = ()
    total_tokens: int = 0
    total_cost_usd: float = 0.0
    started_at: str = ""
    finished_at: str = ""
    session_dir: str = ""


__all__ = [
    "AuditSession",
    "AuditTarget",
    "CharacterTurn",
    "DistillationRecord",
    "Escalation",
]
