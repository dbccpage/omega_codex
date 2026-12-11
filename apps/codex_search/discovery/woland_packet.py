"""Compact Woland worker retrieval packets and verifier-bound outcome logging.

Each worker packet targets 1,000-2,000 estimated tokens (using ``estimate_tokens``
from ``apps.codex_search.atlas.domain.models.identifiers``) and enforces that
Woland never self-promotes conjectures without a Lean/Rust verifier receipt.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from apps.codex_search.atlas.domain.models.identifiers import estimate_tokens

REPO_ROOT = Path(__file__).resolve().parents[3]
OUTCOME_LOG_DEFAULT = REPO_ROOT / "apps" / "codex_search" / "state" / "woland_verifier_outcomes.jsonl"

MIN_TARGET_TOKENS = 1000
MAX_TARGET_TOKENS = 2000


def build_worker_packet(
    *,
    goal_id: str,
    frozen_statement: str,
    trusted_environment: dict[str, Any],
    required_terms: list[str],
    relevant_aleph_declarations: list[dict[str, Any]],
    candidate_donor_declarations: list[dict[str, Any]],
    relevant_paper_passages: list[dict[str, Any]],
    known_counterexamples: list[str],
    suggested_proof_strategies: list[str],
    available_certificates: list[str],
    remaining_obligations: list[str],
    token_budget: int = 1800,
) -> dict[str, Any]:
    """Assemble a compact, bounded Woland worker packet with explicit Terms and provenance."""
    packet: dict[str, Any] = {
        "schema": "woland_discovery_packet/v1",
        "authority_effect": "None",
        "goal_id": goal_id,
        "frozen_statement": frozen_statement,
        "trusted_environment": trusted_environment,
        "required_terms": required_terms,
        "relevant_aleph_declarations": list(relevant_aleph_declarations),
        "candidate_donor_declarations": list(candidate_donor_declarations),
        "relevant_paper_passages": list(relevant_paper_passages),
        "known_counterexamples": list(known_counterexamples),
        "suggested_proof_strategies": list(suggested_proof_strategies),
        "available_certificates": list(available_certificates),
        "remaining_obligations": list(remaining_obligations),
        "omitted": [],
    }

    def _tokens() -> int:
        return estimate_tokens(json.dumps(packet, ensure_ascii=False))

    # Trim lower-priority candidate lists cleanly if over budget, recording omissions.
    trim_order = [
        "relevant_paper_passages",
        "candidate_donor_declarations",
        "relevant_aleph_declarations",
        "suggested_proof_strategies",
    ]
    while _tokens() > token_budget:
        trimmed = False
        for field in trim_order:
            items = packet[field]
            if len(items) > 1:
                removed = items.pop()
                packet["omitted"].append({"field": field, "item": str(removed)[:80]})
                trimmed = True
                break
        if not trimmed:
            break

    packet["estimated_tokens"] = _tokens()
    packet["within_target_1000_2000_band"] = (
        MIN_TARGET_TOKENS <= packet["estimated_tokens"] <= MAX_TARGET_TOKENS
    )
    return packet


def record_verifier_outcome(
    *,
    goal_id: str,
    verifier_command: str,
    exit_code: int,
    used_premises: list[str],
    failed_attempts: list[str],
    axioms_observed: list[str],
    log_path: Path = OUTCOME_LOG_DEFAULT,
) -> dict[str, Any]:
    """Record a verifier-bound Woland outcome without self-promotion."""
    if exit_code == 0 and "sorryAx" not in axioms_observed:
        disposition = "VERIFIED_BY_HOST"
    else:
        disposition = "FAILED_OBLIGATION"

    entry = {
        "schema": "woland_verifier_outcome/v1",
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "goal_id": goal_id,
        "verifier_command": verifier_command,
        "exit_code": int(exit_code),
        "disposition": disposition,
        "self_promotion_blocked": True,
        "used_premises": list(used_premises),
        "failed_attempts": list(failed_attempts),
        "axioms_observed": list(axioms_observed),
    }
    log_path = log_path.resolve()
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return entry
