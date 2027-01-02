"""Use case for assembling bounded source-pinned evidence packets."""

from __future__ import annotations

import re
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import EvidencePacket, TokenBudget
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import ResearchMemoryStorePort
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Err, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import assemble_evidence_packet


class BuildPacketUseCase:
    """Resolve candidate cards and assemble a strictly budgeted EvidencePacket."""

    def __init__(self, store: ResearchMemoryStorePort) -> None:
        self._store = store

    def execute(
        self,
        question: str,
        token_budget: int = 3000,
        snapshot: str | None = None,
        include_historical: bool = False,
        max_budget: int | None = None,
        subject: str | None = None,
    ) -> Result[EvidencePacket, Refusal]:
        budget_res = TokenBudget.create(token_budget, max_budget=max_budget)
        if budget_res.is_err:
            return Err(budget_res.unwrap_err())
        budget = budget_res.unwrap()

        snap_res = self._store.resolve_snapshot(snapshot)
        if snap_res.is_err:
            return Err(snap_res.unwrap_err())
        snap = snap_res.unwrap()

        search_res_wrapped = self._store.search(
            question,
            limit=8,
            snapshot=snap,
            include_historical=include_historical,
            subject=subject,
        )
        if search_res_wrapped.is_err:
            return Err(search_res_wrapped.unwrap_err())
        search_res = search_res_wrapped.unwrap()

        candidate_cards: list[tuple[dict[str, Any], str]] = []
        seen_rids: set[str] = set()

        def enqueue_card(c: dict[str, Any], reason: str) -> None:
            rid = c["result_id"]
            if rid not in seen_rids:
                seen_rids.add(rid)
                candidate_cards.append((c, reason))

        for em in search_res["exact_matches"]:
            enqueue_card(em["result_card"], f"exact_match ({em['matched_via']})")
        for em in search_res["exact_matches"]:
            for dc in em.get("discharging_results", []):
                enqueue_card(dc, f"discharges {em['result_card']['result_id']}")

        for h in search_res["result_card_hits"][:6]:
            card_res = self._store.get_card_by_id(snap, h["result_id"])
            if card_res.is_err:
                return Err(card_res.unwrap_err())
            c = card_res.unwrap()
            if c:
                rank = "rrf" if h.get("ranking_method") == "RRF" else "bm25"
                enqueue_card(c, f"fts_card_hit ({rank}={h['bm25_score']:.2f})")
                for did in c.get("discharged_by", []):
                    d_res = self._store.get_card_by_id(snap, did)
                    if d_res.is_err:
                        return Err(d_res.unwrap_err())
                    dc = d_res.unwrap()
                    if dc:
                        enqueue_card(dc, f"discharges {c['result_id']}")

        for ch in search_res["chunk_hits"][:5]:
            for cid in ch.get("asserted_claims", []):
                card_res = self._store.get_card_by_id(snap, cid)
                if card_res.is_err:
                    return Err(card_res.unwrap_err())
                c = card_res.unwrap()
                if c:
                    enqueue_card(c, f"asserted_in_chunk ({ch['chunk_id']})")
                    for did in c.get("discharged_by", []):
                        d_res = self._store.get_card_by_id(snap, did)
                        if d_res.is_err:
                            return Err(d_res.unwrap_err())
                        dc = d_res.unwrap()
                        if dc:
                            enqueue_card(dc, f"discharges {c['result_id']}")

        exact_ids_only = bool(search_res["exact_matches"]) and all(
            re.fullmatch(r"(?:DER|OWE|TFQ|IMG)[-_]\d{1,5}", token, re.IGNORECASE) for token in question.split()
        )
        if exact_ids_only:
            candidate_cards = [
                (card, reason) for card, reason in candidate_cards if reason.startswith(("exact_match", "discharges "))
            ]
        requested_docs = {
            path
            for match in search_res["exact_matches"]
            for path in (
                *(match["result_card"].get("doc_refs") or ()),
                *((match["result_card"].get("evidence_state") or {}).get("existing_doc_refs") or ()),
            )
        }
        requested_ids = {match["result_card"]["result_id"] for match in search_res["exact_matches"]}

        def lookup_section(section_id: str) -> dict[str, Any] | None:
            res = self._store.get_section_by_id(snap, section_id)
            return res.unwrap() if res.is_ok else None

        return assemble_evidence_packet(
            question=question,
            snap=snap,
            budget=budget,
            candidate_cards=candidate_cards,
            chunk_hits=search_res["chunk_hits"],
            exact_ids_only=exact_ids_only,
            requested_docs=requested_docs,
            requested_ids=requested_ids,
            section_lookup=lookup_section,
        )
