"""Pure domain helpers for deterministic 384-d claim embedding text and cache digests."""

from __future__ import annotations

import hashlib
from typing import Any

CLAIM_EMBEDDING_DIM = 384


def format_claim_embedding_text(card: dict[str, Any]) -> str:
    """Render deterministic semantic text for a ResultCard used for 384-d embeddings."""
    tax = card.get("subject_taxonomy")
    prim = tax.get("primary_subject") if isinstance(tax, dict) else None
    subj_code = str(prim.get("code") or "") if isinstance(prim, dict) else str(card.get("primary_subject_code") or "")
    subj_label = str(prim.get("label") or "") if isinstance(prim, dict) else ""
    slug = str(tax.get("descriptive_slug") or "") if isinstance(tax, dict) else str(card.get("descriptive_slug") or "")
    holds = ", ".join(str(x) for x in (card.get("holds_on") or ()) if x)
    theorems = ", ".join(str(x) for x in (card.get("lean_theorems") or ()) if x)
    lines = [
        f"ID: {card.get('result_id', '')} | Code: {card.get('code', '')} | Subject: {subj_code} {subj_label} | Slug: {slug}",
        f"Title: {card.get('title', '')}",
        f"Status: {card.get('effective_status', '')} | Layer: {card.get('layer', '')}",
        f"Terms: {holds or 'none'}",
        f"Theorems: {theorems or 'none'}",
        f"Statement: {card.get('statement', '')}",
    ]
    return "\n".join(line.strip() for line in lines if line.strip())


def compute_claim_content_sha256(card: dict[str, Any]) -> str:
    """Return the SHA-256 hex digest of a claim card's canonical embedding text."""
    return hashlib.sha256(format_claim_embedding_text(card).encode("utf-8")).hexdigest()
