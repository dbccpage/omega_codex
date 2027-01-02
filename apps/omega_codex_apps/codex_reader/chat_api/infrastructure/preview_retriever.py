"""Snapshot retriever adapter reading the exported preview bundle (or in-memory fixture)."""

from __future__ import annotations

import json
from pathlib import Path
import re

from ..domain.models import ClaimSnippet, GroundedPacket

_ID_TOKEN_RE = re.compile(r"\b(?:DER|OWE|IMG|TFQ|LGGR)-[A-Za-z0-9_\-]+\b", re.I)
_WORD_RE = re.compile(r"[a-z0-9_]{2,}", re.I)


class PreviewJsonSnapshotRetriever:
    """In-memory snapshot retriever backed by exported preview JSON files."""

    def __init__(self, preview_dir: Path) -> None:
        self._dir = preview_dir
        manifest = json.loads((preview_dir / "manifest.json").read_text(encoding="utf-8"))
        self._revision = str(manifest["git_revision"])
        self._total_claims = int(manifest["node_count"])
        self._total_open = int(manifest["open_obligation_count"])
        self._claims = json.loads((preview_dir / "claims.json").read_text(encoding="utf-8"))
        self._claims_by_id = {c["id"].upper(): c for c in self._claims}
        self._sections = json.loads(
            (preview_dir / "atlas_sections.json").read_text(encoding="utf-8")
        )

    def retrieve_packet(
        self, query: str, active_claim_id: str | None = None
    ) -> GroundedPacket:
        matched: list[dict[str, object]] = []
        seen: set[str] = set()

        def add_claim(rec: dict[str, object]) -> None:
            cid = str(rec["id"])
            if cid not in seen:
                seen.add(cid)
                matched.append(rec)

        if active_claim_id:
            hit = self._claims_by_id.get(active_claim_id.upper())
            if hit:
                add_claim(hit)

        for token in _ID_TOKEN_RE.findall(query):
            hit = self._claims_by_id.get(token.upper())
            if hit:
                add_claim(hit)

        words = [w.lower() for w in _WORD_RE.findall(query)]
        if words:
            scored: list[tuple[int, dict[str, object]]] = []
            for rec in self._claims:
                cid = str(rec["id"])
                if cid in seen:
                    continue
                hay_title = f"{cid} {rec.get('code', '')} {rec.get('title', '')}".lower()
                hay_stmt = str(rec.get("statement", "")).lower()
                hay_terms = " ".join(rec.get("holds_on") or []).lower()
                score = 0
                for w in words:
                    if w in hay_title:
                        score += 4
                    if w in hay_terms:
                        score += 3
                    if w in hay_stmt:
                        score += 1
                if "open" in words and rec.get("is_open_obligation"):
                    score += 2
                if score > 0:
                    scored.append((score, rec))
            scored.sort(key=lambda pair: (-pair[0], str(pair[1]["id"])))
            for _, rec in scored[:8]:
                add_claim(rec)
                if len(matched) >= 8:
                    break

        snippets = tuple(
            ClaimSnippet(
                id=str(c["id"]),
                title=str(c["title"]),
                bucket=str(c["bucket"]),
                status_detail=str(c["status_detail"]),
                place=str(c["place"]),
                statement=str(c["statement"]),
                holds_on=tuple(str(t) for t in (c.get("holds_on") or [])),
            )
            for c in matched[:8]
        )

        atlas_hits: list[tuple[str, str]] = []
        if words:
            sec_scored: list[tuple[int, dict[str, object]]] = []
            for sec in self._sections:
                h = str(sec.get("heading", "")).lower()
                b = str(sec.get("body", "")).lower()
                s = sum(3 for w in words if w in h) + sum(1 for w in words if w in b)
                if s > 0:
                    sec_scored.append((s, sec))
            sec_scored.sort(key=lambda pair: (-pair[0], int(pair[1]["ordinal"])))
            for _, sec in sec_scored[:3]:
                atlas_hits.append(
                    (str(sec["heading"]), str(sec["body"])[:360].replace("\n", " "))
                )

        followups: list[str] = []
        if snippets:
            first = snippets[0]
            followups.append(f"What terms does {first.id} hold on, and what stays open?")
            if len(snippets) > 1:
                followups.append(f"Compare the statuses of {snippets[0].id} and {snippets[1].id}.")
            followups.append("List the open obligations on spine rungs R1 through R7.")
        else:
            followups = [
                "Summarize DER-52 and its recorded obligations.",
                "What is OWE-05 on rung R1?",
                "Explain the terms supplied by OWE-203.",
            ]

        return GroundedPacket(
            snapshot_revision=self._revision,
            total_claims=self._total_claims,
            total_open_obligations=self._total_open,
            claims=snippets,
            atlas_excerpts=tuple(atlas_hits),
            suggested_followups=tuple(followups[:3]),
        )
