"""Sharded DAG v2 read adapter + SnapshotRetrieverPort adapter for /api/v2/* endpoints."""

from __future__ import annotations

from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import threading
from typing import Any

from ..domain.models import ClaimSnippet, GroundedPacket
from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    ContextPacketRequest,
    ContextPacketResult,
    EdgeDetailV2,
    Err,
    GapsReport,
    GraphOverview,
    HybridSearchRequest,
    HybridSearchResult,
    NodeDetailV2,
    Ok,
    PrerequisiteChainResult,
    Result,
    estimate_tokens,
    serialize_canonical_json,
)


def _node_matches_subject(node: dict[str, Any], subject_filter: str | None) -> bool:
    if not subject_filter or not subject_filter.strip():
        return True
    needle = subject_filter.strip().lower()
    tax_rev = node.get("taxonomy_review") or {}
    if isinstance(tax_rev, dict) and str(tax_rev.get("slug", "")).lower() == needle:
        return True
    for subj in node.get("subjects") or []:
        if not isinstance(subj, dict):
            continue
        sys_s = str(subj.get("system", "")).lower()
        code_s = str(subj.get("code", "")).lower()
        key_s = str(subj.get("key", "")).lower()
        label_s = str(subj.get("label", "")).lower()
        if (
            key_s == needle
            or sys_s == needle
            or code_s == needle
            or f"{sys_s} {code_s}" == needle
            or f"{sys_s}:{code_s}" == needle
            or needle in label_s
            or (sys_s == "msc2020" and len(needle) >= 2 and needle[0].isdigit() and code_s.startswith(needle))
            or (sys_s == "acm_ccs" and len(needle) >= 4 and needle.isdigit() and code_s.startswith(needle))
            or (sys_s == "mesh" and len(needle) >= 3 and code_s.startswith(needle))
        ):
            return True
    return False


class ShardedDagV2ReadAdapter:
    """In-memory indexed reader over sharded `dag/v2/` + `dag/taxonomy/`."""

    def __init__(
        self,
        v2_root: Path,
        taxonomy_dir: Path | None = None,
        repo_root: Path | None = None,
    ) -> None:
        self._v2_root = Path(v2_root)
        self._taxonomy_dir = Path(taxonomy_dir) if taxonomy_dir else self._v2_root.parent / "taxonomy"
        self._repo_root = Path(repo_root) if repo_root else self._v2_root.parents[1]
        self._load_lock = threading.Lock()
        self._loaded = False
        self._snapshot_seq = 1
        self._snapshot_version = "v2_seq_1"
        self._schema_version = "2.0.0"
        self._nodes: dict[str, dict[str, Any]] = {}
        self._edges: dict[str, dict[str, Any]] = {}
        self._terms_docs: dict[str, dict[str, Any]] = {}
        self._receipts_by_target: dict[tuple[str, str], dict[str, Any]] = {}
        self._subject_systems: list[dict[str, Any]] = []
        self._terms_catalog: dict[str, Any] = {}
        self._omission_manifests: dict[str, tuple[str, tuple[dict[str, Any], ...]]] = {}

    def _ensure_loaded(self) -> None:
        if self._loaded:
            return
        with self._load_lock:
            if self._loaded:
                return
            self._load_unlocked()

    def _load_unlocked(self) -> None:
        manifest_path = self._v2_root / "manifest.json"
        if manifest_path.is_file():
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            self._snapshot_seq = int(manifest.get("snapshot_seq", 1))
            self._schema_version = str(manifest.get("schema_version", "2.0.0"))
            raw_sv = manifest.get("snapshot_revision")
            self._snapshot_version = (
                str(raw_sv).strip()
                if isinstance(raw_sv, str) and raw_sv.strip()
                else f"v2_seq_{self._snapshot_seq}"
            )

        terms_path = self._v2_root / "indexes" / "terms_catalog.json"
        if terms_path.is_file():
            raw_tc = json.loads(terms_path.read_text(encoding="utf-8"))
            if isinstance(raw_tc, dict):
                self._terms_catalog = raw_tc

        sys_path = self._taxonomy_dir / "subject_systems.json"
        if sys_path.is_file():
            raw_sys = json.loads(sys_path.read_text(encoding="utf-8"))
            if isinstance(raw_sys, list):
                self._subject_systems = [s for s in raw_sys if isinstance(s, dict)]

        def _scan_json_files(root: Path) -> list[Path]:
            if not root.is_dir():
                return []
            found: list[Path] = []
            stack: list[Path] = [root]
            while stack:
                cur = stack.pop()
                try:
                    with os.scandir(cur) as entries:
                        for entry in entries:
                            if entry.is_dir(follow_symlinks=True):
                                stack.append(Path(entry.path))
                            elif entry.is_file(follow_symlinks=True) and entry.name.endswith(".json"):
                                found.append(Path(entry.path))
                except OSError:
                    continue
            found.sort()
            return found

        def _read_json_file(fpath: Path) -> Any:
            return json.loads(fpath.read_bytes())

        buckets_to_scan: list[tuple[list[Path], dict[Any, dict[str, Any]], str]] = []
        all_paths: list[Path] = []
        for folder, target_map, id_key in (
            ("nodes", self._nodes, "id"),
            ("edges", self._edges, "edge_id"),
            ("terms_docs", self._terms_docs, "doc_id"),
        ):
            paths = _scan_json_files(self._v2_root / folder)
            if paths:
                buckets_to_scan.append((paths, target_map, id_key))
                all_paths.extend(paths)

        rec_paths = _scan_json_files(self._v2_root / "receipts" / "gates")
        all_paths.extend(rec_paths)

        if all_paths:
            worker_count = min(16, max(4, (os.cpu_count() or 4) * 2))
            with ThreadPoolExecutor(max_workers=worker_count) as pool:
                parsed_objs = list(pool.map(_read_json_file, all_paths))

            offset = 0
            for paths, target_map, id_key in buckets_to_scan:
                count = len(paths)
                for obj in parsed_objs[offset : offset + count]:
                    if isinstance(obj, dict) and obj.get(id_key):
                        target_map[str(obj[id_key])] = obj
                offset += count

            for obj in parsed_objs[offset:]:
                if isinstance(obj, dict) and obj.get("target_id"):
                    key = (str(obj.get("target_kind", "node")), str(obj["target_id"]))
                    self._receipts_by_target[key] = obj

        self._loaded = True

    def current_snapshot_seq(self) -> int:
        self._ensure_loaded()
        return self._snapshot_seq

    def current_snapshot_version(self) -> str:
        self._ensure_loaded()
        return self._snapshot_version

    def _resolve_edge_docs(self, edge: dict[str, Any]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for entry in edge.get("edge_terms_docs") or []:
            if isinstance(entry, dict):
                out.append(entry)
            elif isinstance(entry, str) and entry in self._terms_docs:
                out.append(self._terms_docs[entry])
        return out

    def get_overview(
        self,
        limit: int = 200,
        subject_filter: str | None = None,
        bucket_filter: str | None = None,
    ) -> Result[GraphOverview, ApiError]:
        self._ensure_loaded()
        bkt_norm = bucket_filter.strip().upper() if bucket_filter else None
        filtered_nodes = [
            n
            for n in self._nodes.values()
            if (not bkt_norm or str(n.get("bucket", "")).upper() == bkt_norm)
            and _node_matches_subject(n, subject_filter)
        ]
        filtered_nodes.sort(key=lambda x: str(x.get("id", "")))
        sliced_nodes = filtered_nodes[:limit]
        included_ids = {str(n["id"]) for n in sliced_nodes}
        sliced_edges = [
            e
            for e in self._edges.values()
            if str(e.get("from_id")) in included_ids and str(e.get("to_id")) in included_ids
        ]
        sliced_edges.sort(key=lambda x: str(x.get("edge_id", "")))

        buckets = dict(Counter(str(n.get("bucket", "")) for n in self._nodes.values()))
        gate_statuses = dict(Counter(str(n.get("gate_status", "")) for n in self._nodes.values()))
        return Ok(
            GraphOverview(
                schema_version=self._schema_version,
                snapshot_seq=self._snapshot_seq,
                total_nodes=len(self._nodes),
                total_edges=len(self._edges),
                buckets=buckets,
                gate_statuses=gate_statuses,
                subject_systems=tuple(self._subject_systems),
                nodes=tuple(sliced_nodes),
                edges=tuple(sliced_edges),
            )
        )

    def get_node(self, node_id: str) -> Result[NodeDetailV2, ApiError]:
        self._ensure_loaded()
        node = self._nodes.get(node_id)
        if node is None:
            return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown DAG v2 node: {node_id}", 404))
        out_edges = [
            {**self._edges[eid], "resolved_terms_docs": self._resolve_edge_docs(self._edges[eid])}
            for eid in node.get("outgoing_edge_ids") or []
            if eid in self._edges
        ]
        in_edges = [
            {**self._edges[eid], "resolved_terms_docs": self._resolve_edge_docs(self._edges[eid])}
            for eid in node.get("incoming_edge_ids") or []
            if eid in self._edges
        ]
        receipt = self._receipts_by_target.get(("node", node_id))
        return Ok(
            NodeDetailV2(
                snapshot_seq=self._snapshot_seq,
                node=dict(node),
                outgoing_edges=tuple(out_edges),
                incoming_edges=tuple(in_edges),
                gate_receipt=dict(receipt) if receipt else None,
            )
        )

    def get_edge(self, edge_id: str) -> Result[EdgeDetailV2, ApiError]:
        self._ensure_loaded()
        edge = self._edges.get(edge_id)
        if edge is None:
            return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown DAG v2 edge: {edge_id}", 404))
        docs = self._resolve_edge_docs(edge)
        from_node = self._nodes.get(str(edge.get("from_id", "")))
        to_node = self._nodes.get(str(edge.get("to_id", "")))
        receipt = self._receipts_by_target.get(("edge", edge_id))
        return Ok(
            EdgeDetailV2(
                snapshot_seq=self._snapshot_seq,
                edge=dict(edge),
                edge_terms_docs=tuple(docs),
                from_node=dict(from_node) if from_node else None,
                to_node=dict(to_node) if to_node else None,
                gate_receipt=dict(receipt) if receipt else None,
            )
        )

    def get_prerequisite_chain(
        self, node_id: str, include_non_deductive: bool = False
    ) -> Result[PrerequisiteChainResult, ApiError]:
        self._ensure_loaded()
        if node_id not in self._nodes:
            return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown DAG v2 node: {node_id}", 404))

        requires: list[str] = []
        enables: list[str] = []
        motivates_bridges: list[dict[str, Any]] = []
        for eid in self._nodes[node_id].get("incoming_edge_ids") or []:
            e = self._edges.get(eid)
            if not e:
                continue
            if not e.get("is_deductive", True):
                motivates_bridges.append(dict(e))
                if not include_non_deductive:
                    continue
            requires.append(str(e["from_id"]))
        for eid in self._nodes[node_id].get("outgoing_edge_ids") or []:
            e = self._edges.get(eid)
            if not e:
                continue
            if not e.get("is_deductive", True):
                motivates_bridges.append(dict(e))
                if not include_non_deductive:
                    continue
            enables.append(str(e["to_id"]))

        # Backward BFS across incoming edges to gather ancestor subgraph
        ancestors: set[str] = set()
        queue: deque[str] = deque([node_id])
        collected_edges: dict[str, dict[str, Any]] = {}
        while queue:
            cur = queue.popleft()
            cur_node = self._nodes.get(cur)
            if not cur_node:
                continue
            for eid in cur_node.get("incoming_edge_ids") or []:
                e = self._edges.get(eid)
                if not e:
                    continue
                if not include_non_deductive and not e.get("is_deductive", True):
                    continue
                collected_edges[eid] = dict(e)
                src = str(e["from_id"])
                if src not in ancestors and src != node_id and src in self._nodes:
                    ancestors.add(src)
                    queue.append(src)

        sub_nodes = ancestors | {node_id}
        indegree: dict[str, int] = {nid: 0 for nid in sub_nodes}
        adj: dict[str, list[str]] = {nid: [] for nid in sub_nodes}
        for e in collected_edges.values():
            src, dst = str(e["from_id"]), str(e["to_id"])
            if src in sub_nodes and dst in sub_nodes and src != dst:
                adj[src].append(dst)
                indegree[dst] += 1

        ready = sorted(nid for nid, deg in indegree.items() if deg == 0)
        topo: list[str] = []
        while ready:
            cur = ready.pop(0)
            topo.append(cur)
            for nxt in sorted(adj[cur]):
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    ready.append(nxt)
                    ready.sort()
        for rem in sorted(sub_nodes - set(topo)):
            topo.append(rem)

        return Ok(
            PrerequisiteChainResult(
                snapshot_seq=self._snapshot_seq,
                node_id=node_id,
                include_non_deductive=include_non_deductive,
                prerequisite_chain=tuple(topo),
                requires=tuple(sorted(set(requires))),
                enables=tuple(sorted(set(enables))),
                edges=tuple(collected_edges[k] for k in sorted(collected_edges)),
                motivates_bridges=tuple(motivates_bridges),
            )
        )

    def search_hybrid(self, req: HybridSearchRequest) -> Result[HybridSearchResult, ApiError]:
        self._ensure_loaded()
        if req.snapshot_revision is not None and req.snapshot_revision != self._snapshot_seq:
            return Err(
                ApiError(
                    ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                    f"Requested snapshot_revision {req.snapshot_revision} != current snapshot_seq {self._snapshot_seq}",
                    409,
                )
            )
        bkt_norm = req.bucket_filter.strip().upper() if req.bucket_filter else None
        eligible = [
            n
            for n in self._nodes.values()
            if (not bkt_norm or str(n.get("bucket", "")).upper() == bkt_norm)
            and _node_matches_subject(n, req.subject_filter)
        ]

        q = req.query.strip()
        q_low = q.lower()
        q_tokens = [tok for tok in q_low.split() if tok]
        scored: list[tuple[float, str, dict[str, Any]]] = []
        for n in eligible:
            nid = str(n.get("id", ""))
            code = str(n.get("code", ""))
            title = str(n.get("title", ""))
            stmt = str(n.get("statement", ""))
            if not q_tokens:
                scored.append((1.0, nid, n))
                continue
            score = 0.0
            if nid.lower() == q_low or code.lower() == q_low:
                score += 100.0
            hay_title = f"{nid} {code} {title}".lower()
            hay_stmt = stmt.lower()
            for tok in q_tokens:
                if tok in hay_title:
                    score += 5.0
                if tok in hay_stmt:
                    score += 1.5
            if score > 0:
                scored.append((score, nid, n))

        scored.sort(key=lambda item: (-item[0], item[1]))
        hits = []
        for score, _, n in scored[: req.limit]:
            flat_subjects: list[str] = []
            for subj in n.get("subjects") or []:
                if isinstance(subj, str) and subj.strip():
                    flat_subjects.append(subj.strip())
                elif isinstance(subj, dict):
                    code_s = str(subj.get("code", "")).strip()
                    sys_s = str(subj.get("system", "")).strip()
                    key_s = str(subj.get("key", "")).strip()
                    if code_s:
                        flat_subjects.append(code_s)
                    if sys_s and code_s:
                        flat_subjects.append(f"{sys_s}:{code_s}")
                    if key_s:
                        flat_subjects.append(key_s)
            hits.append(
                {
                    "id": n["id"],
                    "claim_id": n["id"],
                    "snapshot_version": self._snapshot_version,
                    "code": n.get("code", ""),
                    "title": n.get("title", ""),
                    "bucket": n.get("bucket", ""),
                    "status_detail": n.get("status_detail", ""),
                    "gate_status": n.get("gate_status", ""),
                    "holds_on": n.get("holds_on", []),
                    "subjects": list(dict.fromkeys(flat_subjects)),
                    "subject_refs": n.get("subjects", []),
                    "score": round(score, 4),
                }
            )
        return Ok(
            HybridSearchResult(
                snapshot_seq=self._snapshot_seq,
                query=req.query,
                subject_filter=req.subject_filter,
                bucket_filter=req.bucket_filter,
                hits=tuple(hits),
                snapshot_version=self._snapshot_version,
            )
        )

    def _resolve_term_definitions(self, holds_on: list[Any]) -> dict[str, list[dict[str, object]]]:
        term_defs: dict[str, list[dict[str, object]]] = {}
        for term in holds_on:
            tname = str(term).strip()
            if not tname or tname in term_defs:
                continue
            entries: list[dict[str, object]] = []
            cat_val = self._terms_catalog.get(tname)
            supplier_ids: list[str] = []
            if isinstance(cat_val, str) and cat_val.strip():
                supplier_ids.append(cat_val.strip())
            elif isinstance(cat_val, list):
                supplier_ids.extend(str(x).strip() for x in cat_val if str(x).strip())
            for cand_n in self._nodes.values():
                if tname in (cand_n.get("defines_terms") or []) and str(cand_n["id"]) not in supplier_ids:
                    supplier_ids.append(str(cand_n["id"]))
            for sid in supplier_ids:
                sup = self._nodes.get(sid)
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

    def fetch_omission_manifest(
        self,
        handle: str,
        *,
        expected_snapshot_revision: str | None = None,
    ) -> Result[tuple[dict[str, Any], ...], ApiError]:
        self._ensure_loaded()
        stored = self._omission_manifests.get(handle)
        if stored is None:
            return Err(ApiError(ApiErrorCode.NOT_FOUND, f"Unknown omission manifest handle: {handle!r}", 404))
        bound_rev, items = stored
        target_rev = expected_snapshot_revision or self._snapshot_version
        if bound_rev != target_rev:
            return Err(
                ApiError(
                    ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                    f"Stale omission handle {handle!r} bound to {bound_rev!r}, expected {target_rev!r}",
                    409,
                )
            )
        return Ok(items)

    def build_context_packet(self, req: ContextPacketRequest) -> Result[ContextPacketResult, ApiError]:
        search_res = self.search_hybrid(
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
            return f"omit::{self._snapshot_version}::{digest}"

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
                "snapshot_seq": self._snapshot_seq,
                "snapshot_revision": self._snapshot_version,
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
            node = self._nodes.get(str(hit["id"]))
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
                if eid in self._edges and eid not in seen_edge_ids:
                    e = self._edges[eid]
                    cand_edges.append(
                        {
                            "edge_id": e["edge_id"],
                            "from_id": e["from_id"],
                            "to_id": e["to_id"],
                            "kind": e["kind"],
                            "gate_status": e.get("gate_status", ""),
                        }
                    )
                    for d in self._resolve_edge_docs(e):
                        if d["doc_id"] not in seen_doc_ids:
                            cand_docs.append(d)

            cand_terms = dict(included_terms)
            for tname, tdefs in self._resolve_term_definitions(compact_node["holds_on"]).items():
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
            self._omission_manifests[manifest_handle] = (self._snapshot_version, tuple(full_omission_manifest))

        return Ok(
            ContextPacketResult(
                snapshot_seq=self._snapshot_seq,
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
                snapshot_revision=self._snapshot_version,
                included_term_definitions=included_terms,
                omission_manifest_handle=manifest_handle,
            )
        )

    def _resolve_contained_path(self, raw_path: object) -> Path | None:
        if not isinstance(raw_path, str):
            return None
        cleaned = raw_path.strip()
        if not cleaned or "\x00" in cleaned:
            return None
        if len(cleaned) >= 2 and cleaned[1] == ":":
            return None
        if cleaned.startswith(("\\\\", "//")):
            return None
        p = Path(cleaned)
        if p.is_absolute():
            return None
        repo_resolved = self._repo_root.resolve()
        try:
            resolved = (repo_resolved / p).resolve()
        except OSError:
            return None
        if resolved == repo_resolved or not resolved.is_relative_to(repo_resolved):
            return None
        return resolved

    def _check_disk_locator_target(
        self,
        target_meta: dict[str, Any],
        kind: str,
        raw_path: object,
        expected_sha: str | None,
        broken_locators: list[dict[str, Any]],
        file_cache: dict[Path, tuple[int, str] | None] | None = None,
    ) -> None:
        full = self._resolve_contained_path(raw_path)
        if full is None:
            broken_locators.append(
                {
                    **target_meta,
                    "kind": kind,
                    "path": raw_path,
                    "health_status": "MISSING",
                    "reason": "PATH_OUTSIDE_REPO_ROOT",
                }
            )
            return
        cached_info: tuple[int, str] | None = None
        if file_cache is not None and full in file_cache:
            cached_info = file_cache[full]
        else:
            if not full.is_file():
                if file_cache is not None:
                    file_cache[full] = None
                cached_info = None
            else:
                raw = full.read_bytes()
                cached_info = (len(raw), hashlib.sha256(raw).hexdigest())
                if file_cache is not None:
                    file_cache[full] = cached_info
        if cached_info is None:
            broken_locators.append(
                {**target_meta, "kind": kind, "path": raw_path, "health_status": "MISSING"}
            )
            return
        byte_len, actual_sha = cached_info
        if byte_len > 262_144:
            broken_locators.append(
                {**target_meta, "kind": kind, "path": raw_path, "health_status": "TRUNCATED"}
            )
            return
        if expected_sha and actual_sha != expected_sha:
            broken_locators.append(
                {**target_meta, "kind": kind, "path": raw_path, "health_status": "HASH_MISMATCH"}
            )

    def _inspect_locator_for_gaps(
        self,
        target_meta: dict[str, Any],
        loc: dict[str, Any],
        broken_locators: list[dict[str, Any]],
        file_cache: dict[Path, tuple[int, str] | None] | None = None,
    ) -> None:
        lkind = loc.get("kind")
        if lkind == "local_disk":
            raw_path = loc.get("path")
            if raw_path is not None:
                self._check_disk_locator_target(
                    target_meta, "local_disk", raw_path, loc.get("content_sha256"), broken_locators, file_cache
                )
        elif lkind == "git_blob":
            raw_path = loc.get("path")
            if raw_path is not None:
                self._check_disk_locator_target(
                    target_meta, "git_blob", raw_path, None, broken_locators, file_cache
                )
        elif lkind == "lean_decl":
            raw_file = loc.get("file")
            if raw_file is not None:
                self._check_disk_locator_target(
                    target_meta, "lean_decl", raw_file, loc.get("source_sha256"), broken_locators, file_cache
                )
            raw_receipt = loc.get("receipt_path")
            if raw_receipt is not None:
                self._check_disk_locator_target(
                    target_meta, "lean_decl", raw_receipt, None, broken_locators, file_cache
                )
        elif lkind == "rust_check":
            raw_file = loc.get("file")
            raw_receipt = loc.get("receipt_path")
            if raw_file is not None:
                self._check_disk_locator_target(
                    target_meta,
                    "rust_check",
                    raw_file,
                    loc.get("bound_sha256") if not raw_receipt else None,
                    broken_locators,
                    file_cache,
                )
            if raw_receipt is not None:
                self._check_disk_locator_target(
                    target_meta,
                    "rust_check",
                    raw_receipt,
                    loc.get("bound_sha256"),
                    broken_locators,
                    file_cache,
                )

    def get_gaps(
        self,
        kind: str | None = None,
        subject_filter: str | None = None,
        limit: int = 100,
    ) -> Result[GapsReport, ApiError]:
        self._ensure_loaded()
        owed: list[dict[str, Any]] = []
        legacy_nodes: list[dict[str, Any]] = []
        unapproved_edges: list[dict[str, Any]] = []
        broken_locators: list[dict[str, Any]] = []
        stale_reviews: list[dict[str, Any]] = []
        file_cache: dict[Path, tuple[int, str] | None] = {}

        for nid in sorted(self._nodes):
            n = self._nodes[nid]
            if not _node_matches_subject(n, subject_filter):
                continue
            if n.get("bucket") == "OWED" and n.get("status_detail") != "DISCHARGED_PROOF_OBLIGATION":
                owed.append({"id": nid, "title": n.get("title", ""), "status_detail": n.get("status_detail", "")})
            if n.get("gate_status") == "LEGACY_UNATTESTED":
                legacy_nodes.append({"id": nid, "title": n.get("title", ""), "bucket": n.get("bucket", "")})
            tax_rev = n.get("taxonomy_review") or {}
            rev_sha = tax_rev.get("reviewed_statement_sha256") if isinstance(tax_rev, dict) else None
            stmt_sha = n.get("statement_sha256")
            actual_stmt_sha = hashlib.sha256(
                str(n.get("statement", "")).replace("\r\n", "\n").encode("utf-8")
            ).hexdigest()
            stmt_sha_stale = bool(stmt_sha and actual_stmt_sha != stmt_sha)
            review_sha_stale = bool(rev_sha and stmt_sha and rev_sha != stmt_sha)
            if stmt_sha_stale or review_sha_stale or n.get("gate_status") == "NEEDS_RE_REVIEW":
                stale_reviews.append(
                    {
                        "id": nid,
                        "reviewed_statement_sha256": rev_sha,
                        "statement_sha256": stmt_sha,
                        "computed_statement_sha256": actual_stmt_sha,
                    }
                )
            for loc in n.get("artifacts") or []:
                if not isinstance(loc, dict):
                    continue
                self._inspect_locator_for_gaps({"node_id": nid}, loc, broken_locators, file_cache)

        for eid in sorted(self._edges):
            e = self._edges[eid]
            from_node = self._nodes.get(str(e.get("from_id", "")))
            to_node = self._nodes.get(str(e.get("to_id", "")))
            if subject_filter and subject_filter.strip():
                matches_subj = (from_node is not None and _node_matches_subject(from_node, subject_filter)) or (
                    to_node is not None and _node_matches_subject(to_node, subject_filter)
                )
                if not matches_subj:
                    continue
            if e.get("is_deductive", True) and e.get("gate_status") != "APPROVED":
                unapproved_edges.append(
                    {
                        "edge_id": eid,
                        "from_id": e.get("from_id"),
                        "to_id": e.get("to_id"),
                        "gate_status": e.get("gate_status"),
                    }
                )
            for doc in self._resolve_edge_docs(e):
                for w_loc in doc.get("witness_locators") or []:
                    if isinstance(w_loc, dict):
                        self._inspect_locator_for_gaps(
                            {"edge_id": eid, "doc_id": doc.get("doc_id")},
                            w_loc,
                            broken_locators,
                            file_cache,
                        )

        counts = {
            "owed_nodes": len(owed),
            "legacy_unattested_nodes": len(legacy_nodes),
            "unapproved_edges": len(unapproved_edges),
            "broken_locators": len(broken_locators),
            "stale_statement_reviews": len(stale_reviews),
        }
        k_norm = kind.strip().lower() if kind else None
        owed_out = tuple(owed[:limit]) if k_norm in {None, "owed"} else ()
        legacy_out = tuple(legacy_nodes[:limit]) if k_norm in {None, "legacy_unattested"} else ()
        edges_out = tuple(unapproved_edges[:limit]) if k_norm in {None, "unapproved_edges"} else ()
        loc_out = tuple(broken_locators[:limit]) if k_norm in {None, "broken_locators"} else ()
        stale_out = tuple(stale_reviews[:limit]) if k_norm in {None, "stale_reviews"} else ()

        gaps_flat: list[dict[str, object]] = []
        for item in owed_out:
            gaps_flat.append(
                {
                    "gap_kind": "OWED",
                    "target_id": str(item["id"]),
                    "detail": f"{item.get('status_detail') or 'OWED'}: {item.get('title') or item['id']}",
                }
            )
        for item in legacy_out:
            gaps_flat.append(
                {
                    "gap_kind": "LEGACY_UNATTESTED",
                    "target_id": str(item["id"]),
                    "detail": f"LEGACY_UNATTESTED ({item.get('bucket') or 'NODE'}): {item.get('title') or item['id']}",
                }
            )
        for item in edges_out:
            gaps_flat.append(
                {
                    "gap_kind": "UNAPPROVED_EDGE_DOC",
                    "target_id": str(item["edge_id"]),
                    "detail": f"Unapproved deductive edge ({item.get('gate_status') or 'UNAPPROVED'})",
                }
            )
        for item in loc_out:
            gk = "HASH_MISMATCH" if item.get("health_status") == "HASH_MISMATCH" else "MISSING_LOCATOR"
            tid = str(item.get("node_id") or item.get("edge_id") or item.get("doc_id") or "unknown")
            reason = str(item.get("reason") or item.get("health_status") or "MISSING")
            det = f"{item.get('kind', 'locator')} {item.get('path', '')} ({reason})".strip()
            gaps_flat.append({"gap_kind": gk, "target_id": tid, "detail": det})
        for item in stale_out:
            gaps_flat.append(
                {
                    "gap_kind": "STALE_STATEMENT_SHA",
                    "target_id": str(item["id"]),
                    "detail": f"Stale statement or taxonomy review SHA on {item['id']}",
                }
            )

        return Ok(
            GapsReport(
                snapshot_seq=self._snapshot_seq,
                owed_nodes=owed_out,
                legacy_unattested_nodes=legacy_out,
                unapproved_edges=edges_out,
                broken_locators=loc_out,
                stale_statement_reviews=stale_out,
                counts=counts,
                snapshot_version=self._snapshot_version,
                gaps=tuple(gaps_flat[:limit]),
            )
        )


class DagV2SnapshotRetriever:
    """Implements SnapshotRetrieverPort over ShardedDagV2ReadAdapter for POST /api/v2/chat."""

    def __init__(self, read_adapter: ShardedDagV2ReadAdapter) -> None:
        self._read = read_adapter

    def retrieve_packet(self, query: str, active_claim_id: str | None = None) -> GroundedPacket:
        overview_res = self._read.get_overview(limit=1)
        snap_seq = self._read.current_snapshot_seq()
        total_claims = overview_res.value.total_nodes if overview_res.is_ok() else 0
        total_owed = overview_res.value.buckets.get("OWED", 0) if overview_res.is_ok() else 0

        search_q = f"{active_claim_id} {query}".strip() if active_claim_id else query
        s_res = self._read.search_hybrid(HybridSearchRequest(query=search_q, limit=8))
        claims: list[ClaimSnippet] = []
        if s_res.is_ok():
            for hit in s_res.value.hits:
                node_res = self._read.get_node(str(hit["id"]))
                if node_res.is_err():
                    continue
                n = node_res.value.node
                claims.append(
                    ClaimSnippet(
                        id=str(n["id"]),
                        title=str(n.get("title", "")),
                        bucket=str(n.get("bucket", "")),
                        status_detail=str(n.get("status_detail", "")),
                        place=str(n.get("layer", "DAG_V2")),
                        statement=str(n.get("statement", "")),
                        holds_on=tuple(str(t) for t in (n.get("holds_on") or ())),
                    )
                )

        followups = (
            f"Inspect prerequisite chain for {claims[0].id}" if claims else "Search DAG v2 gaps via /api/v2/gaps",
            "Check edge-terms-evidence documents linking these nodes",
        )
        return GroundedPacket(
            snapshot_revision=f"v2_seq_{snap_seq}",
            total_claims=total_claims,
            total_open_obligations=total_owed,
            claims=tuple(claims),
            atlas_excerpts=(),
            suggested_followups=followups,
        )
