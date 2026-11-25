"""Pure domain services for FTS query sanitization, bounded packet assembly, and term clustering."""

from __future__ import annotations

import json
import re
from typing import Any, Callable

from ..models import (
    TOKEN_ESTIMATE_METHOD,
    BudgetStatus,
    EvidencePacket,
    ResultCard,
    SubjectClassification,
    TokenBudget,
    estimate_tokens,
    packet_wire_size,
)
from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result


def sanitize_fts_query(q: str) -> str:
    tokens = re.findall(r"[A-Za-z0-9_]+", q)
    if not tokens:
        return '""'
    stop = {
        "the", "a", "an", "of", "to", "in", "on", "for", "and", "or", "is", "are",
        "can", "our", "under", "with", "by", "from", "that", "this", "what", "when", "does", "do",
    }
    kept = [t for t in tokens if t.lower() not in stop] or tokens
    return " OR ".join(f'"{t}"' for t in kept[:16])


def assemble_evidence_packet(
    question: str,
    snap: str,
    budget: TokenBudget,
    candidate_cards: list[tuple[dict[str, Any], str]],
    chunk_hits: list[dict[str, Any]],
    exact_ids_only: bool,
    requested_docs: set[str],
    requested_ids: set[str],
    section_lookup: Callable[[str], dict[str, Any] | None],
) -> Result[EvidencePacket, Refusal]:
    """Assemble an atomic-bundle bounded EvidencePacket strictly within `budget.limit`."""
    token_budget = budget.limit
    included_cards: list[dict[str, Any]] = []
    included_terms: dict[str, Any] = {}
    included_dependencies: list[dict[str, Any]] = []
    included_passages: list[dict[str, Any]] = []
    omitted_by_budget: list[dict[str, Any]] = []
    omitted_count = 0
    missing_evidence_warnings: list[str] = []
    minimum_required_tokens_for_first_bundle: int | None = None

    def render_packet(
        cards_list: list[dict[str, Any]],
        terms_dict: dict[str, Any],
        deps_list: list[dict[str, Any]],
        passages_list: list[dict[str, Any]],
        warnings_list: list[str],
        omitted_list: list[dict[str, Any]],
        status_str: str,
        est_toks: int,
    ) -> dict[str, Any]:
        pkt: dict[str, Any] = {
            "question": question,
            "snapshot_revision": snap,
            "token_budget": token_budget,
            "token_estimate_method": TOKEN_ESTIMATE_METHOD,
            "estimated_tokens_used": est_toks,
            "budget_status": status_str,
            "included_result_cards": cards_list,
            "included_term_definitions": terms_dict,
            "included_dependencies": deps_list,
            "included_passages": passages_list,
            "missing_evidence_warnings": warnings_list,
            "omitted_count": omitted_count,
            "omitted_by_budget": omitted_list,
        }
        if minimum_required_tokens_for_first_bundle is not None:
            pkt["minimum_required_tokens_for_first_bundle"] = minimum_required_tokens_for_first_bundle
        return pkt

    def packet_tokens(
        cards_list: list[dict[str, Any]],
        terms_dict: dict[str, Any],
        deps_list: list[dict[str, Any]],
        passages_list: list[dict[str, Any]],
        warnings_list: list[str],
        omitted_list: list[dict[str, Any]],
    ) -> int:
        draft = render_packet(
            cards_list,
            terms_dict,
            deps_list,
            passages_list,
            warnings_list,
            omitted_list,
            BudgetStatus.PARTIAL_BUDGET_TRUNCATED.value,
            token_budget,
        )
        return packet_wire_size(draft)

    for c, reason in candidate_cards:
        rid = c["result_id"]
        card_warnings = ResultCard.from_dict(c).missing_evidence_warnings()
        new_warnings = list(missing_evidence_warnings)
        for w in card_warnings:
            if w not in new_warnings:
                new_warnings.append(w)

        compact_card: dict[str, Any] = {
            "result_id": rid,
            "claim_version": c.get("claim_version", snap),
            "inclusion_reason": reason,
            "code": c["code"],
            "title": c["title"],
            "bucket": c["bucket"],
            "status_detail": c["status_detail"],
            "effective_status": c["effective_status"],
            "verification_types": c.get("verification_types", []),
            "tripartite_classification": c.get("tripartite_classification", "UNCLASSIFIED"),
            "human_reviewed": c.get("human_reviewed", False),
            "statement": c["statement"],
            "holds_on": c["holds_on"],
            "defines_terms": c["defines_terms"],
            "discharged_by": c["discharged_by"],
            "inference_steps": c.get("inference_steps", []),
            "motivation_links": c.get("motivation_links", []),
            "lean_module": c["lean_module"],
            "lean_file": c["lean_file"],
            "lean_theorems": c["lean_theorems"][:12],
            "lean_receipt": c["lean_receipt"],
            "rust_checks": c["rust_checks"],
            "verification_mode": c["verification_mode"],
            "receipt_binding_scope": c["receipt_binding_scope"],
            "evidence_state": {
                key: c.get("evidence_state", {}).get(key)
                for key in (
                    "lean_source_present",
                    "lean_receipt_present",
                    "lean_receipt_verified",
                    "missing_registered_rust_paths",
                    "gated_execution_summary",
                    "rust_current_receipt",
                )
            },
            "source_spans": c.get("source_spans", []),
            "negative_witnesses": c.get("negative_witnesses", []),
            "counterexamples_and_excluded_scope": c["counterexamples_and_excluded_scope"],
        }
        raw_tax = c.get("subject_taxonomy")
        compact_tax = SubjectClassification.from_dict(raw_tax).compact_dict() if isinstance(raw_tax, dict) else None
        if compact_tax is not None:
            compact_card["subject_taxonomy"] = compact_tax

        new_terms = dict(included_terms)
        for t, defs in c.get("holds_on_definitions", {}).items():
            if t not in new_terms:
                new_terms[t] = defs

        new_deps = list(included_dependencies)
        for inc in c.get("incoming_dependencies", [])[:6]:
            dep_entry = {"from": inc["from"], "to": rid, "kind": inc["kind"], "note": inc.get("note", "")}
            if dep_entry not in new_deps:
                new_deps.append(dep_entry)

        new_cards = included_cards + [compact_card]
        cand_total_toks = packet_tokens(
            new_cards,
            new_terms,
            new_deps,
            included_passages,
            new_warnings,
            omitted_by_budget,
        )

        budget_headroom = 12
        if reason.startswith("exact_match") and cand_total_toks + budget_headroom > token_budget:
            compact_card = {
                key: compact_card[key]
                for key in (
                    "result_id",
                    "title",
                    "bucket",
                    "effective_status",
                    "statement",
                    "holds_on",
                    "discharged_by",
                    "evidence_state",
                    "counterexamples_and_excluded_scope",
                    "negative_witnesses",
                    "source_spans",
                    "lean_file",
                    "lean_receipt",
                    "rust_checks",
                )
            }
            compact_card["source_spans"] = compact_card["source_spans"][:1]
            compact_card["packet_detail"] = "claim_terms_and_typed_links"
            if compact_tax is not None:
                minimal_tax = {
                    k: compact_tax[k]
                    for k in ("topic_review", "claim_role", "descriptive_slug", "primary")
                    if k in compact_tax
                }
                if minimal_tax:
                    compact_card["subject_taxonomy"] = minimal_tax
            new_terms = dict(included_terms)
            for term, definitions in c.get("holds_on_definitions", {}).items():
                if term in new_terms:
                    continue
                suppliers = []
                for definition in definitions:
                    supplier: dict[str, Any] = {
                        "supplier_id": definition["supplier_id"],
                        "status_detail": definition.get("status_detail", ""),
                    }
                    if definition["supplier_id"] == rid and definition.get("statement") == c["statement"]:
                        supplier["statement_from_result"] = rid
                    else:
                        supplier["statement"] = definition.get("statement", "")
                    suppliers.append(supplier)
                new_terms[term] = suppliers
            new_deps = list(included_dependencies)
            basis = (
                link
                for link in c.get("incoming_dependencies", [])
                if link["kind"] in {"supplies_terms", "derives", "extends_to", "discharges"}
            )
            for link in list(basis)[:6]:
                entry = {"from": link["from"], "to": rid, "kind": link["kind"]}
                if entry not in new_deps:
                    new_deps.append(entry)
            new_cards = included_cards + [compact_card]
            cand_total_toks = packet_tokens(
                new_cards,
                new_terms,
                new_deps,
                included_passages,
                new_warnings,
                omitted_by_budget,
            )

        bundle_only_toks = estimate_tokens(
            json.dumps(
                {
                    "card": compact_card,
                    "required_terms": {t: new_terms.get(t, []) for t in c.get("holds_on", [])},
                },
                ensure_ascii=False,
            )
        )

        if cand_total_toks + budget_headroom <= token_budget:
            included_cards = new_cards
            included_terms = new_terms
            included_dependencies = new_deps
            missing_evidence_warnings = new_warnings
        else:
            if not included_cards and minimum_required_tokens_for_first_bundle is None:
                minimum_required_tokens_for_first_bundle = cand_total_toks
            omitted_count += 1
            omit_entry = {
                "kind": "applicability_bundle",
                "id": rid,
                "reason": reason,
                "estimated_bundle_tokens": bundle_only_toks,
                "holds_on": c["holds_on"],
            }
            cand_omitted = omitted_by_budget + [omit_entry]
            if (
                packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    included_passages,
                    new_warnings,
                    cand_omitted,
                )
                <= token_budget
            ):
                omitted_by_budget = cand_omitted
                missing_evidence_warnings = new_warnings
            elif not omitted_by_budget:
                brief = [{"kind": "applicability_bundle", "id": rid}]
                if (
                    packet_tokens(
                        included_cards,
                        included_terms,
                        included_dependencies,
                        included_passages,
                        missing_evidence_warnings,
                        brief,
                    )
                    <= token_budget
                ):
                    omitted_by_budget = brief

    seen_sections: set[str] = set()
    for ch in chunk_hits:
        if (
            exact_ids_only
            and ch["source_path"] not in requested_docs
            and not requested_ids.intersection(ch["asserted_claims"])
        ):
            continue
        psec_id = ch["parent_section_id"]
        if psec_id in seen_sections:
            continue
        parent_sec = section_lookup(psec_id)

        if parent_sec:
            p_toks = estimate_tokens(parent_sec["text"])
            cand_passages = included_passages + [
                {
                    "passage_kind": "expanded_parent_section",
                    "section_id": psec_id,
                    "selected_via_chunk_id": ch["chunk_id"],
                    "source_path": parent_sec["source_path"],
                    "line_span": parent_sec["line_span"],
                    "source_blob_sha256": parent_sec["source_blob_sha256"],
                    "edition": parent_sec["edition"],
                    "section_status": parent_sec["section_status"],
                    "asserted_claims": parent_sec["asserted_claims"],
                    "holds_on": parent_sec["holds_on"],
                    "estimated_tokens": p_toks,
                    "text": parent_sec["text"],
                }
            ]
            if (
                packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    cand_passages,
                    missing_evidence_warnings,
                    omitted_by_budget,
                )
                + 25
                <= token_budget
            ):
                seen_sections.add(psec_id)
                included_passages = cand_passages
                continue

        c_toks = estimate_tokens(ch["text"])
        cand_passages = included_passages + [
            {
                "passage_kind": "bounded_chunk",
                "chunk_id": ch["chunk_id"],
                "parent_section_id": psec_id,
                "source_path": ch["source_path"],
                "line_span": ch["line_span"],
                "source_blob_sha256": ch["source_blob_sha256"],
                "edition": ch["edition"],
                "section_status": ch["section_status"],
                "asserted_claims": ch["asserted_claims"],
                "holds_on": ch["holds_on"],
                "estimated_tokens": c_toks,
                "text": ch["text"],
            }
        ]
        if (
            packet_tokens(
                included_cards,
                included_terms,
                included_dependencies,
                cand_passages,
                missing_evidence_warnings,
                omitted_by_budget,
            )
            + 25
            <= token_budget
        ):
            seen_sections.add(psec_id)
            included_passages = cand_passages
        else:
            omitted_count += 1
            omit_p = {
                "kind": "passage",
                "id": ch["chunk_id"],
                "parent_section_id": psec_id,
                "source_path": ch["source_path"],
                "estimated_tokens": c_toks,
                "holds_on": ch["holds_on"],
            }
            cand_omitted = omitted_by_budget + [omit_p]
            if (
                packet_tokens(
                    included_cards,
                    included_terms,
                    included_dependencies,
                    included_passages,
                    missing_evidence_warnings,
                    cand_omitted,
                )
                <= token_budget
            ):
                omitted_by_budget = cand_omitted

    prelim_status = (
        BudgetStatus.INSUFFICIENT_CONTEXT_BUDGET
        if (omitted_count and not included_cards)
        else (BudgetStatus.PARTIAL_BUDGET_TRUNCATED if omitted_count else BudgetStatus.COMPLETE_WITHIN_BUDGET)
    )
    final_pkt = render_packet(
        included_cards,
        included_terms,
        included_dependencies,
        included_passages,
        missing_evidence_warnings,
        omitted_by_budget,
        prelim_status.value,
        token_budget,
    )
    final_tokens = packet_wire_size(final_pkt)

    while final_tokens > token_budget and omitted_by_budget:
        omitted_by_budget.pop()
        final_pkt = render_packet(
            included_cards,
            included_terms,
            included_dependencies,
            included_passages,
            missing_evidence_warnings,
            omitted_by_budget,
            prelim_status.value,
            token_budget,
        )
        final_tokens = packet_wire_size(final_pkt)

    while final_tokens > token_budget and included_passages:
        p_dropped = included_passages.pop()
        omitted_count += 1
        if not omitted_by_budget:
            omitted_by_budget.append(
                {
                    "kind": "passage",
                    "id": p_dropped.get("chunk_id") or p_dropped.get("section_id"),
                    "estimated_tokens": p_dropped.get("estimated_tokens", 0),
                }
            )
        prelim_status = (
            BudgetStatus.PARTIAL_BUDGET_TRUNCATED if included_cards else BudgetStatus.INSUFFICIENT_CONTEXT_BUDGET
        )
        final_pkt = render_packet(
            included_cards,
            included_terms,
            included_dependencies,
            included_passages,
            missing_evidence_warnings,
            omitted_by_budget,
            prelim_status.value,
            token_budget,
        )
        final_tokens = packet_wire_size(final_pkt)

    if final_tokens <= token_budget:
        final_pkt = render_packet(
            included_cards,
            included_terms,
            included_dependencies,
            included_passages,
            missing_evidence_warnings,
            omitted_by_budget,
            prelim_status.value,
            final_tokens,
        )
        final_tokens = packet_wire_size(final_pkt)

    if final_tokens > token_budget:
        final_pkt = render_packet([], {}, [], [], [], [], BudgetStatus.INSUFFICIENT_CONTEXT_BUDGET.value, token_budget)
        final_tokens = packet_wire_size(final_pkt)
        final_pkt = render_packet([], {}, [], [], [], [], BudgetStatus.INSUFFICIENT_CONTEXT_BUDGET.value, final_tokens)
        final_tokens = packet_wire_size(final_pkt)
        if final_tokens > token_budget:
            return Err(
                Refusal(
                    AtlasErrorCode.INSUFFICIENT_PACKET_BUDGET,
                    f"Packet envelope requires at least {final_tokens} estimated tokens",
                )
            )
        prelim_status = BudgetStatus.INSUFFICIENT_CONTEXT_BUDGET

    return Ok(
        EvidencePacket(
            question=question,
            snapshot_revision=snap,
            token_budget=token_budget,
            estimated_tokens_used=final_tokens,
            budget_status=prelim_status,
            included_result_cards=tuple(final_pkt["included_result_cards"]),
            included_term_definitions=dict(final_pkt["included_term_definitions"]),
            included_dependencies=tuple(final_pkt["included_dependencies"]),
            included_passages=tuple(final_pkt["included_passages"]),
            missing_evidence_warnings=tuple(final_pkt["missing_evidence_warnings"]),
            omitted_count=final_pkt["omitted_count"],
            omitted_by_budget=tuple(final_pkt["omitted_by_budget"]),
            minimum_required_tokens_for_first_bundle=minimum_required_tokens_for_first_bundle,
        )
    )


def compute_term_cluster(
    cone: dict[str, Any],
    root_card: dict[str, Any],
    result_id: str,
    depth: int,
    terms: list[str],
) -> Result[dict[str, Any], Refusal]:
    """Select up to ten claims sharing maximal or requested `holds_on` terms."""
    nodes = cone["nodes"]
    root_id = result_id.upper()
    if root_id not in nodes:
        return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"Unknown result: {result_id}"))
    root_terms = set(nodes[root_id]["holds_on"])
    required = set(terms)
    if not required <= root_terms:
        return Err(
            Refusal(
                AtlasErrorCode.MISSING_ROOT_TERMS,
                f"Terms absent from {root_id}: {sorted(required - root_terms)}",
            )
        )
    others = {rid: root_terms.intersection(node["holds_on"]) for rid, node in nodes.items() if rid != root_id}
    if not required:
        overlaps = {frozenset(value) for value in others.values() if value}
        if overlaps:
            required = min(
                overlaps,
                key=lambda value: (-len(value), -sum(value <= overlap for overlap in others.values()), sorted(value)),
            )
    members = sorted(rid for rid, overlap in others.items() if required and required <= overlap)
    selected = [root_id, *members[:9]]
    shared = root_terms.intersection(*(set(nodes[rid]["holds_on"]) for rid in selected)) if members else set()
    return Ok(
        {
            "snapshot_revision": cone["snapshot_revision"],
            "root_result_id": root_id,
            "depth": depth,
            "cone_node_count": len(nodes),
            "matching_node_count": len(members) + 1,
            "shared_terms": sorted(shared),
            "term_definitions": {term: root_card.get("holds_on_definitions", {}).get(term, []) for term in sorted(shared)},
            "nodes": [nodes[rid] for rid in selected],
            "edges": [edge for edge in cone["edges"] if edge["from"] in selected and edge["to"] in selected],
        }
    )
