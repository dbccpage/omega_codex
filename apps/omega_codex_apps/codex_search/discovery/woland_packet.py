"""Compact Woland worker retrieval packets and verifier-bound outcome logging.

Each worker packet targets 1,000-2,000 estimated tokens (using ``estimate_tokens``
from ``omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers``) and enforces that
Woland never self-promotes conjectures or manufactures verification receipts:
``record_verifier_outcome`` accepts only a host-executed ``VerificationReceipt``
validated by ``verify_receipt_binding``.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers import estimate_tokens
from omega_engine_applications.omega_codex_apps.codex_search.discovery.host_verifier import verify_receipt_binding

REPO_ROOT = Path(__file__).resolve().parents[4]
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
    receipt: dict[str, Any],
    used_premises: list[str],
    failed_attempts: list[str],
    expected_goal_id: str | None = None,
    expected_artifact_hash: str | None = None,
    log_path: Path = OUTCOME_LOG_DEFAULT,
) -> dict[str, Any]:
    """Record a host-verified Woland outcome bound to a cryptographic VerificationReceipt.

    Refuses with ``ValueError`` if ``receipt`` is not a genuine host receipt
    (or was tampered with) so workers cannot assert exit codes or axioms directly.
    """
    if not isinstance(receipt, dict) or receipt.get("issued_by") != "host_lean_verifier":
        raise ValueError("Refused: outcome must be bound to a receipt issued by host_lean_verifier.")
    if "receipt_id" not in receipt or "proof_artifact_hash" not in receipt:
        raise ValueError("Refused: receipt missing receipt_id or proof_artifact_hash.")

    bound_valid = verify_receipt_binding(
        receipt,
        expected_goal_id=expected_goal_id,
        expected_artifact_hash=expected_artifact_hash,
    )
    # Distinguish tampered receipts from genuine host REJECTED receipts.
    if not bound_valid and receipt.get("verification_disposition") == "VERIFIED_BY_HOST":
        raise ValueError("Refused: receipt failed cryptographic binding verification.")

    disposition = "VERIFIED_BY_HOST" if bound_valid else "FAILED_OBLIGATION"

    entry = {
        "schema": "woland_verifier_outcome/v2",
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "goal_id": receipt["goal_id"],
        "receipt_id": receipt["receipt_id"],
        "proof_artifact_hash": receipt["proof_artifact_hash"],
        "repository_revision": receipt["repository_revision"],
        "source_blob_hash": receipt["source_blob_hash"],
        "actual_verifier_command": receipt["actual_verifier_command"],
        "actual_exit_code": receipt["actual_exit_code"],
        "disposition": disposition,
        "self_promotion_blocked": True,
        "used_premises": list(used_premises),
        "failed_attempts": list(failed_attempts),
        "axioms_observed": list(receipt.get("transitive_axioms") or []),
        "elaborated_theorem_identities": list(receipt.get("elaborated_theorem_identities") or []),
    }
    log_path = log_path.resolve()
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return entry
