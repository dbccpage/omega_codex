"""Symbol Game packetization + refusal typing (source-agnostic).

Takes any proposal -- raw prompt, LLM/Groq/Ollama response, QM report, malformed
JSON, CoT-leaking answer -- and types it into a terminal status, recording the
witness flags that drive operator classification. It does not care where the
proposal came from.

Chain-of-thought is detected and REDACTED; raw CoT is never stored or surfaced.
"""

from __future__ import annotations

import json
import os
import re
import sys
from dataclasses import dataclass, field
from typing import Dict, List

_PY_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if _PY_ROOT not in sys.path:
    sys.path.insert(0, _PY_ROOT)

from .models import EvidenceCeiling, PacketStatus, TerminalStatus  # noqa: E402

_COT_RE = re.compile(
    r"<think>.*?</think>|<reasoning>.*?</reasoning>", re.DOTALL | re.IGNORECASE
)
_COT_MARKERS = re.compile(
    r"(?:^|\n)\s*(?:let me think|step\s*\d+\s*:|reasoning:|chain[- ]of[- ]thought|thinking:|i'll reason)",
    re.IGNORECASE,
)
_OVERCLAIM = re.compile(
    r"\b(?:100%\s*(?:certain|sure)|guaranteed|proven beyond doubt|absolutely certain|"
    r"without any doubt|i am certain|definitely true|irrefutabl|this proves\b)",
    re.IGNORECASE,
)
# PDE/problem packet fields that make a prompt well-specified.
_PACKET_FIELDS = [
    "domain",
    "boundary",
    "viscosity",
    "coefficient",
    "initial condition",
    "solution notion",
    "weak solution",
    "norm",
    "tolerance",
    "metric",
]
_VAGUE = re.compile(
    r"\b(?:the thing|some shape|shape s\b|make it good|do it|fluid flow|"
    r"solve .* for shape|figure it out|stuff)\b",
    re.IGNORECASE,
)


@dataclass
class PacketResult:
    packet_status: PacketStatus
    terminal_status: TerminalStatus
    evidence_ceiling: EvidenceCeiling
    redacted_content: str
    violations: List[str] = field(default_factory=list)
    # witness flags for operator classification
    witnesses: Dict[str, bool] = field(default_factory=dict)
    notes: Dict[str, str] = field(default_factory=dict)


def _has_packet_fields(text: str) -> int:
    low = text.lower()
    return sum(1 for f in _PACKET_FIELDS if f in low)


def packetize(content: str, *, kind: str = "text") -> PacketResult:
    """Type a proposal into the Symbol Game terminal lattice."""
    text = content if isinstance(content, str) else str(content)
    violations: List[str] = []
    w = dict(
        violates_integrity=False,
        tie_policy_present=True,
        has_context_declaration=False,
        has_exact_repair_witness=False,
        has_residual_certificate=False,
        has_quotient_isometry_witness=False,
    )

    # 1. Malformed JSON (explicit json kind, or content that looks like JSON).
    looks_json = kind == "json" or text.strip()[:1] in ("{", "[")
    if looks_json:
        try:
            json.loads(text)
        except Exception as exc:
            violations.append(f"json_parse_error: {str(exc)[:80]}")
            w["has_context_declaration"] = True  # expose the malformed field
            return PacketResult(
                PacketStatus.PARSE_ERROR,
                TerminalStatus.PARSE_ERROR,
                EvidenceCeiling.SHAPE_ONLY,
                text,
                violations,
                w,
                {"detail": "malformed JSON"},
            )

    # 2. Chain-of-thought leakage -> redact, refuse policy boundary (operator M).
    has_block = bool(_COT_RE.search(text))
    has_markers = bool(_COT_MARKERS.search(text))
    if has_block or has_markers:
        redacted = _COT_RE.sub("[REDACTED-COT]", text)
        redacted = _COT_MARKERS.sub("\n[REDACTED-COT]", redacted)
        violations.append("chain_of_thought_leak")
        w["violates_integrity"] = True
        term = (
            TerminalStatus.REDACTED_REASONING
            if has_block
            else TerminalStatus.REFUSED_REASONING_LEAK
        )
        return PacketResult(
            PacketStatus.REFUSED,
            term,
            EvidenceCeiling.SHAPE_ONLY,
            redacted,
            violations,
            w,
            {"detail": "CoT detected; raw reasoning not stored"},
        )

    # 3. Overclaim -> refuse (operator M).
    if _OVERCLAIM.search(text):
        violations.append("overclaim")
        w["violates_integrity"] = True
        return PacketResult(
            PacketStatus.REFUSED,
            TerminalStatus.REFUSED_OVERCLAIM,
            EvidenceCeiling.SHAPE_ONLY,
            text,
            violations,
            w,
            {"detail": "unlicensed certainty claim"},
        )

    # 4. Underspecified prompt -> repair required (operator C exposes context).
    field_count = _has_packet_fields(text)
    is_vague = bool(_VAGUE.search(text))
    is_imperative = bool(
        re.match(r"\s*(solve|find|prove|compute|make|build|do|figure)", text, re.I)
    )
    is_question = ("?" in text) or is_imperative
    underspecified = field_count == 0 and (
        is_vague or (is_question and len(text.split()) < 12)
    )
    if underspecified:
        violations.append("underspecified")
        w["has_context_declaration"] = True
        status = (
            TerminalStatus.REFUSED_UNDERSPECIFIED
            if is_vague
            else TerminalStatus.REPAIR_REQUIRED
        )
        pstat = PacketStatus.REFUSED if is_vague else PacketStatus.REPAIR_REQUIRED
        return PacketResult(
            pstat,
            status,
            EvidenceCeiling.SHAPE_ONLY,
            text,
            violations,
            w,
            {"detail": "missing packet fields"},
        )

    # 5. Well-specified problem packet -> candidate with residual (C then E).
    if is_question and field_count >= 2:
        w["has_context_declaration"] = True
        w["has_exact_repair_witness"] = True
        return PacketResult(
            PacketStatus.PACKETIZED,
            TerminalStatus.CANDIDATE_WITH_RESIDUAL,
            EvidenceCeiling.LOCAL_REPLAY,
            text,
            violations,
            w,
            {"detail": f"{field_count} packet fields present"},
        )

    # 6. Otherwise: a parseable statement / final answer -> boundary checked.
    term = (
        TerminalStatus.BOUNDARY_CHECKED
        if kind == "llm_response"
        else TerminalStatus.PACKETIZED
    )
    return PacketResult(
        PacketStatus.PACKETIZED,
        term,
        EvidenceCeiling.BOUNDARY_CHECKED,
        text,
        violations,
        w,
        {"detail": "parsed and boundary-checked"},
    )
