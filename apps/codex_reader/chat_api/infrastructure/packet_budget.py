"""Token-budget packet assembly and omission-manifest storage for the v2 reader.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    ContextPacketRequest,
    ContextPacketResult,
    Err,
    HybridSearchRequest,
    Ok,
    Result,
    estimate_tokens,
    serialize_canonical_json,
)


def resolve_term_definitions(reader: Any, holds_on: list[Any]) -> dict[str, list[dict[str, object]]]:
    term_defs: dict[str, list[dict[str, object]]] = {}
    for term in holds_on:
        tname = str(term).strip()
        if not tname or tname in term_defs:
            continue
        entries: list[dict[str, object]] = []
        cat_val = reader._terms_catalog.get(tname)
        supplier_ids: list[str] = []
        if isinstance(cat_val, str) and cat_val.strip():
            supplier_ids.append(cat_val.strip())
        elif isinstance(cat_val, list):
            supplier_ids.extend(str(x).strip() for x in cat_val if str(x).strip())
        for cand_n in reader._nodes.values():
            if tname in (cand_n.get("defines_terms") or []) and str(cand_n["id"]) not in supplier_ids:
                supplier_ids.append(str(cand_n["id"]))
        for sid in supplier_ids:
            sup = reader._nodes.get(sid)
            entries.append(
                {
                    "supplier_id": sid,
                    "status_detail": sup.get("status_detail", "SUPPLIED_HOST_TERMS") if sup else "SUPPLIED_HOST_TERMS",
                    "statement": str(sup.get("statement", "")) if sup else "",
                }
            )
        if not entries:
            entries.append({"supplier_id": "", "status_detail": "DECLARED_TERM", "statement": ""})
        term_defs[tname] = entries
    return term_defs

def fetch_omission_manifest_record(
    reader: Any,
    handle: str,
    *,
    expected_snapshot_revision: str | None = None,
) -> Result[tuple[dict[str, Any], ...], ApiError]:
    reader._ensure_loaded()
    stored = reader._omission_manifests.get(handle)
    if stored is None:
        return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown omission manifest handle: {handle!r}", 404))
    bound_rev, items = stored
    target_rev = expected_snapshot_revision or reader._snapshot_version
    if bound_rev != target_rev:
        return Err(
            ApiError(
                ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                f"Stale omission handle {handle!r} bound to {bound_rev!r}, expected {target_rev!r}",
                409,
            )
        )
    return Ok(items)

def assemble_context_packet(reader: Any, req: ContextPacketRequest) -> Result[ContextPacketResult, ApiError]:
    search_res = reader.search_hybrid(
        HybridSearchRequest(
            query=req.question,
            snapshot_revision=req.snapshot_revision,
            subject_filter=req.subject_filter,
            limit=16,
        )
    )
    if search_res.is_err():
        return Err(search_res.error)

    hits = search_res.value.hits
    included_nodes: list[dict[str, Any]] = []
    included_edges: list[dict[str, Any]] = []
    included_docs: list[dict[str, Any]] = []
    included_terms: dict[str, list[dict[str, object]]] = {}
    seen_edge_ids: set[str] = set()
    seen_doc_ids: set[str] = set()
    omitted_by_budget: list[dict[str, Any]] = []
    full_omission_manifest: list[dict[str, Any]] = []
    omitted_count = 0

    def _make_handle(items: list[dict[str, Any]]) -> str | None:
        if not items:
            return None
        digest = hashlib.sha256(
            json.dumps(items, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        ).hexdigest()[:16]
        return f"omit::{reader._snapshot_version}::{digest}"

    def _serialize_tokens(
        nodes_l: list[dict[str, Any]],
        edges_l: list[dict[str, Any]],
        docs_l: list[dict[str, Any]],
        terms_d: dict[str, list[dict[str, object]]],
        omit_l: list[dict[str, Any]],
        status_s: str,
        est_toks: int,
        handle_s: str | None,
    ) -> int:
        env: dict[str, Any] = {
            "snapshot_seq": reader._snapshot_seq,
            "snapshot_revision": reader._snapshot_version,
            "question": req.question,
            "token_budget": req.token_budget,
            "estimated_tokens_used": est_toks,
            "token_estimate_method": "max_words_x1.35_and_utf8_bytes_div4",
            "budget_status": status_s,
            "included_nodes": nodes_l,
            "included_edges": edges_l,
            "included_terms_docs": docs_l,
            "included_term_definitions": terms_d,
            "omitted_count": omitted_count,
            "omitted_by_budget": omit_l,
            "omission_manifest_handle": handle_s,
        }
        return estimate_tokens(serialize_canonical_json(env))

    for hit in hits:
        node = reader._nodes.get(str(hit["id"]))
        if node is None:
            continue
        compact_node = {
            "id": node["id"],
            "title": node.get("title", ""),
            "bucket": node.get("bucket", ""),
            "status_detail": node.get("status_detail", ""),
            "gate_status": node.get("gate_status", ""),
            "holds_on": list(node.get("holds_on") or []),
            "statement": str(node.get("statement", "")),
        }
        cand_edges: list[dict[str, Any]] = []
        cand_docs: list[dict[str, Any]] = []
        for eid in (node.get("incoming_edge_ids") or [])[:4]:
            if eid in reader._edges and eid not in seen_edge_ids:
                e = reader._edges[eid]
                cand_edges.append(
                    {
                        "edge_id": e["edge_id"],
                        "from_id": e["from_id"],
                        "to_id": e["to_id"],
                        "kind": e["kind"],
                        "gate_status": e.get("gate_status", ""),
                    }
                )
                for d in reader._resolve_edge_docs(e):
                    if d["doc_id"] not in seen_doc_ids:
                        cand_docs.append(d)

        cand_terms = dict(included_terms)
        for tname, tdefs in resolve_term_definitions(reader, compact_node["holds_on"]).items():
            if tname not in cand_terms:
                cand_terms[tname] = tdefs

        cand_nodes_all = included_nodes + [compact_node]
        cand_edges_all = included_edges + cand_edges
        cand_docs_all = included_docs + cand_docs
        cur_handle = _make_handle(full_omission_manifest)
        cand_total = _serialize_tokens(
            cand_nodes_all,
            cand_edges_all,
            cand_docs_all,
            cand_terms,
            omitted_by_budget,
            "PARTIAL_BUDGET_TRUNCATED",
            req.token_budget,
            cur_handle,
        )

        if cand_total <= req.token_budget:
            included_nodes = cand_nodes_all
            included_edges = cand_edges_all
            included_docs = cand_docs_all
            included_terms = cand_terms
            for ce in cand_edges:
                seen_edge_ids.add(str(ce["edge_id"]))
            for cd in cand_docs:
                seen_doc_ids.add(str(cd["doc_id"]))
        else:
            omitted_count += 1
            bundle_cost = estimate_tokens(
                json.dumps(
                    {"node": compact_node, "edges": cand_edges, "docs": cand_docs, "terms": cand_terms},
                    sort_keys=True,
                    separators=(",", ":"),
                    ensure_ascii=False,
                )
            )
            omit_entry = {"id": node["id"], "estimated_tokens": bundle_cost, "holds_on": compact_node["holds_on"]}
            full_omission_manifest.append(omit_entry)
            next_handle = _make_handle(full_omission_manifest)
            cand_omit = omitted_by_budget + [omit_entry]
            if (
                _serialize_tokens(
                    included_nodes,
                    included_edges,
                    included_docs,
                    included_terms,
                    cand_omit,
                    "PARTIAL_BUDGET_TRUNCATED",
                    req.token_budget,
                    next_handle,
                )
                <= req.token_budget
            ):
                omitted_by_budget = cand_omit

    if omitted_count == 0:
        budget_status = "COMPLETE_WITHIN_BUDGET"
    elif included_nodes:
        budget_status = "PARTIAL_BUDGET_TRUNCATED"
    else:
        budget_status = "INSUFFICIENT_CONTEXT_BUDGET"

    manifest_handle = _make_handle(full_omission_manifest)
    final_tokens = _serialize_tokens(
        included_nodes,
        included_edges,
        included_docs,
        included_terms,
        omitted_by_budget,
        budget_status,
        req.token_budget,
        manifest_handle,
    )
    while final_tokens > req.token_budget and omitted_by_budget:
        omitted_by_budget.pop()
        final_tokens = _serialize_tokens(
            included_nodes,
            included_edges,
            included_docs,
            included_terms,
            omitted_by_budget,
            budget_status,
            req.token_budget,
            manifest_handle,
        )

    if final_tokens <= req.token_budget:
        for _ in range(3):
            nxt = _serialize_tokens(
                included_nodes,
                included_edges,
                included_docs,
                included_terms,
                omitted_by_budget,
                budget_status,
                final_tokens,
                manifest_handle,
            )
            if nxt == final_tokens:
                break
            final_tokens = nxt

    if final_tokens > req.token_budget:
        for dropped_node in included_nodes:
            omitted_count += 1
            full_omission_manifest.append(
                {
                    "id": dropped_node["id"],
                    "estimated_tokens": estimate_tokens(serialize_canonical_json(dropped_node)),
                    "holds_on": dropped_node.get("holds_on", []),
                }
            )
        manifest_handle = _make_handle(full_omission_manifest)
        budget_status = "INSUFFICIENT_CONTEXT_BUDGET"
        included_nodes = []
        included_edges = []
        included_docs = []
        included_terms = {}
        omitted_by_budget = []
        final_tokens = _serialize_tokens([], [], [], {}, [], budget_status, req.token_budget, manifest_handle)
        if final_tokens <= req.token_budget:
            for _ in range(3):
                nxt = _serialize_tokens([], [], [], {}, [], budget_status, final_tokens, manifest_handle)
                if nxt == final_tokens:
                    break
                final_tokens = nxt
        if final_tokens > req.token_budget:
            return Err(
                ApiError(
                    ApiErrorCode.VALIDATION_ERROR,
                    f"Packet envelope requires at least {final_tokens} estimated tokens (budget={req.token_budget})",
                    422,
                    details={"minimum_required_tokens": final_tokens},
                )
            )

    if manifest_handle is not None:
        reader._omission_manifests[manifest_handle] = (reader._snapshot_version, tuple(full_omission_manifest))

    return Ok(
        ContextPacketResult(
            snapshot_seq=reader._snapshot_seq,
            question=req.question,
            token_budget=req.token_budget,
            estimated_tokens_used=final_tokens,
            token_estimate_method="max_words_x1.35_and_utf8_bytes_div4",
            budget_status=budget_status,
            included_nodes=tuple(included_nodes),
            included_edges=tuple(included_edges),
            included_terms_docs=tuple(included_docs),
            omitted_count=omitted_count,
            omitted_by_budget=tuple(omitted_by_budget),
            snapshot_revision=reader._snapshot_version,
            included_term_definitions=included_terms,
            omission_manifest_handle=manifest_handle,
        )
    )
