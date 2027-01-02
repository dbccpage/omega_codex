"""Concrete GraphStorePort adapters: ShardedDagV2GraphAdapter (zero-cost local) & PostgresGraphStoreAdapter."""

from __future__ import annotations

from collections import deque
import hashlib
import json
from pathlib import Path
from typing import Any, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import EdgeTermsDoc, EdgeTransitionV2, GraphDbLocator
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


def _shard_dir(base: Path, raw_id: str) -> Path:
    digest = hashlib.sha256(raw_id.encode("utf-8")).hexdigest()[:2]
    return base / digest


def _slug_filename(raw_id: str) -> str:
    safe = raw_id.replace("::", "__").replace(":", "__").replace("/", "__").lower()
    return f"{safe[:80]}.json"


class ShardedDagV2GraphAdapter:
    """Zero-cost GraphStorePort operating directly over sharded `dag/v2/` JSON files + JSON-LD export."""

    def __init__(self, v2_root: Path) -> None:
        self._v2_root = Path(v2_root)

    def _load_all_nodes(self) -> dict[str, dict[str, Any]]:
        nodes: dict[str, dict[str, Any]] = {}
        nodes_dir = self._v2_root / "nodes"
        if not nodes_dir.is_dir():
            return nodes
        for fpath in sorted(nodes_dir.rglob("*.json")):
            obj = json.loads(fpath.read_text(encoding="utf-8"))
            if isinstance(obj, dict) and obj.get("id"):
                nodes[str(obj["id"])] = obj
        return nodes

    def _load_all_edges(self) -> dict[str, dict[str, Any]]:
        edges: dict[str, dict[str, Any]] = {}
        edges_dir = self._v2_root / "edges"
        if not edges_dir.is_dir():
            return edges
        for fpath in sorted(edges_dir.rglob("*.json")):
            obj = json.loads(fpath.read_text(encoding="utf-8"))
            if isinstance(obj, dict) and obj.get("edge_id"):
                edges[str(obj["edge_id"])] = obj
        return edges

    def _load_terms_doc(self, ref: Any) -> dict[str, Any] | None:
        if isinstance(ref, dict):
            return ref
        if isinstance(ref, str) and ref.strip():
            doc_id = ref.strip()
            candidate = _shard_dir(self._v2_root / "terms_docs", doc_id) / _slug_filename(doc_id)
            if candidate.is_file():
                return json.loads(candidate.read_text(encoding="utf-8"))
            for fpath in (self._v2_root / "terms_docs").rglob("*.json"):
                obj = json.loads(fpath.read_text(encoding="utf-8"))
                if isinstance(obj, dict) and obj.get("doc_id") == doc_id:
                    return obj
        return None

    def upsert_subgraph(
        self,
        snapshot_revision: str,
        nodes: Sequence[dict[str, Any]],
        edges: Sequence[EdgeTransitionV2],
        terms_docs: Sequence[EdgeTermsDoc],
    ) -> Result[dict[str, Any], Refusal]:
        del snapshot_revision
        try:
            for doc in terms_docs:
                d_dir = _shard_dir(self._v2_root / "terms_docs", doc.doc_id)
                d_dir.mkdir(parents=True, exist_ok=True)
                (d_dir / _slug_filename(doc.doc_id)).write_text(
                    json.dumps(doc.to_dict(), indent=2, sort_keys=True) + "\n",
                    encoding="utf-8",
                )
            for edge in edges:
                e_dir = _shard_dir(self._v2_root / "edges", edge.edge_id)
                e_dir.mkdir(parents=True, exist_ok=True)
                (e_dir / _slug_filename(edge.edge_id)).write_text(
                    json.dumps(edge.to_dict(), indent=2, sort_keys=True) + "\n",
                    encoding="utf-8",
                )
            for node in nodes:
                nid = str(node["id"])
                n_dir = _shard_dir(self._v2_root / "nodes", nid)
                n_dir.mkdir(parents=True, exist_ok=True)
                (n_dir / _slug_filename(nid)).write_text(
                    json.dumps(node, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8",
                )
            return Ok({"nodes_upserted": len(nodes), "edges_upserted": len(edges), "terms_docs_upserted": len(terms_docs)})
        except (OSError, KeyError, TypeError) as exc:
            return Err(Refusal(AtlasErrorCode.IO_ERROR, f"ShardedDagV2GraphAdapter upsert_subgraph failed: {exc}"))

    def query_neighborhood(
        self,
        node_id: str,
        depth: int = 2,
        include_non_deductive: bool = False,
        snapshot_revision: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        if depth < 0:
            return Err(Refusal(AtlasErrorCode.INVALID_DEPTH, "depth must be non-negative"))
        nodes = self._load_all_nodes()
        if node_id not in nodes:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"Unknown DAG v2 node: {node_id}"))
        edges = self._load_all_edges()

        visited_nodes: set[str] = {node_id}
        collected_edges: dict[str, dict[str, Any]] = {}
        queue: deque[tuple[str, int]] = deque([(node_id, 0)])
        while queue:
            cur_id, cur_depth = queue.popleft()
            if cur_depth >= depth:
                continue
            cur_node = nodes.get(cur_id, {})
            for eid in list(cur_node.get("incoming_edge_ids") or ()) + list(cur_node.get("outgoing_edge_ids") or ()):
                e_obj = edges.get(eid)
                if e_obj is None:
                    continue
                if not include_non_deductive and not e_obj.get("is_deductive", True):
                    continue
                resolved_docs = [
                    d for ref in (e_obj.get("edge_terms_docs") or ()) if (d := self._load_terms_doc(ref)) is not None
                ]
                collected_edges[eid] = {**e_obj, "resolved_terms_docs": resolved_docs}
                neighbor = e_obj["from_id"] if e_obj["to_id"] == cur_id else e_obj["to_id"]
                if neighbor not in visited_nodes and neighbor in nodes:
                    visited_nodes.add(neighbor)
                    queue.append((neighbor, cur_depth + 1))

        return Ok(
            {
                "root_node_id": node_id,
                "snapshot_revision": snapshot_revision,
                "depth": depth,
                "nodes": {nid: nodes[nid] for nid in sorted(visited_nodes)},
                "edges": [collected_edges[eid] for eid in sorted(collected_edges)],
            }
        )

    def resolve_locator(self, locator: GraphDbLocator) -> Result[dict[str, Any], Refusal]:
        node_id = locator.node_uri.rsplit("/", 1)[-1].split("#")[-1]
        nodes = self._load_all_nodes()
        if node_id not in nodes:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_RESULT, f"GraphDbLocator target not found: {locator.node_uri}"))
        node = nodes[node_id]
        return Ok(
            {
                "@context": "https://omega-codex.local/contexts/dag_v2.jsonld",
                "@id": locator.node_uri,
                "engine": locator.engine,
                "node": node,
            }
        )


class PostgresGraphStoreAdapter:
    """GraphStorePort backed by recursive CTE traversal over `omega_memory.edge_transitions`."""

    def __init__(self, dsn: str) -> None:
        self._dsn = dsn

    def upsert_subgraph(
        self,
        snapshot_revision: str,
        nodes: Sequence[dict[str, Any]],
        edges: Sequence[EdgeTransitionV2],
        terms_docs: Sequence[EdgeTermsDoc],
    ) -> Result[dict[str, Any], Refusal]:
        if not self._dsn.strip():
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, "Postgres DSN is required for PostgresGraphStoreAdapter"))
        try:
            import psycopg

            with psycopg.connect(self._dsn) as conn:
                with conn.transaction():
                    for e in edges:
                        conn.execute(
                            """
                            INSERT INTO omega_memory.edge_transitions (
                                edge_id, snapshot_revision, from_id, to_id, kind, is_deductive,
                                premise_group_ids, terms_applied, gate_status, gate_receipt_sha256,
                                note, note_sha256
                            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                            ON CONFLICT (edge_id, snapshot_revision) DO UPDATE SET
                                gate_status = EXCLUDED.gate_status,
                                terms_applied = EXCLUDED.terms_applied,
                                note = EXCLUDED.note
                            """,
                            (
                                e.edge_id,
                                snapshot_revision,
                                e.from_id,
                                e.to_id,
                                e.kind,
                                e.is_deductive,
                                list(e.premise_group_ids),
                                list(e.terms_applied),
                                e.gate_status,
                                e.gate_receipt_sha256,
                                e.note,
                                e.note_sha256,
                            ),
                        )
                    for d in terms_docs:
                        for e in edges:
                            if any(
                                (isinstance(ref, EdgeTermsDoc) and ref.doc_id == d.doc_id) or ref == d.doc_id
                                for ref in e.edge_terms_docs
                            ):
                                conn.execute(
                                    """
                                    INSERT INTO omega_memory.edge_terms_docs (
                                        doc_id, edge_id, snapshot_revision, title, rule_ids, terms_applied,
                                        rationale, countermodels_and_excluded_scope, witness_locators,
                                        approval_status, doc_sha256, reviewer_ref
                                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s::jsonb, %s, %s, %s)
                                    ON CONFLICT (doc_id, edge_id, snapshot_revision) DO UPDATE SET
                                        approval_status = EXCLUDED.approval_status,
                                        doc_sha256 = EXCLUDED.doc_sha256
                                    """,
                                    (
                                        d.doc_id,
                                        e.edge_id,
                                        snapshot_revision,
                                        d.title,
                                        list(d.rule_ids),
                                        list(d.terms_applied),
                                        d.rationale,
                                        list(d.countermodels_and_excluded_scope),
                                        json.dumps([w.to_dict() for w in d.witness_locators]),
                                        d.approval_status,
                                        d.doc_sha256,
                                        d.reviewer_ref,
                                    ),
                                )
            return Ok({"nodes_upserted": len(nodes), "edges_upserted": len(edges), "terms_docs_upserted": len(terms_docs)})
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"PostgresGraphStoreAdapter upsert_subgraph failed: {exc}"))

    def query_neighborhood(
        self,
        node_id: str,
        depth: int = 2,
        include_non_deductive: bool = False,
        snapshot_revision: str | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        if not self._dsn.strip():
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, "Postgres DSN is required for PostgresGraphStoreAdapter"))
        try:
            import psycopg

            with psycopg.connect(self._dsn) as conn:
                snap = snapshot_revision
                if snap is None:
                    row = conn.execute(
                        """
                        SELECT snapshot_revision
                        FROM omega_memory.snapshots
                        WHERE is_published = TRUE
                        ORDER BY created_at DESC, snapshot_seq DESC, snapshot_revision DESC
                        LIMIT 1
                        """
                    ).fetchone()
                    if not row:
                        return Err(Refusal(AtlasErrorCode.NO_SNAPSHOTS, "No published snapshots in omega_memory"))
                    snap = str(row[0])

                rows = conn.execute(
                    """
                    WITH RECURSIVE walk AS (
                        SELECT %s::text AS nid, 0 AS hop
                        UNION
                        SELECT
                            CASE WHEN et.from_id = w.nid THEN et.to_id ELSE et.from_id END AS nid,
                            w.hop + 1
                        FROM walk w
                        JOIN omega_memory.edge_transitions et
                          ON et.snapshot_revision = %s
                         AND (et.from_id = w.nid OR et.to_id = w.nid)
                        WHERE w.hop < %s
                          AND (%s OR et.is_deductive = TRUE)
                    )
                    SELECT DISTINCT et.edge_id, et.from_id, et.to_id, et.kind, et.is_deductive,
                                    et.terms_applied, et.gate_status, et.note
                    FROM omega_memory.edge_transitions et
                    JOIN walk w1 ON et.from_id = w1.nid
                    JOIN walk w2 ON et.to_id = w2.nid
                    WHERE et.snapshot_revision = %s
                      AND (%s OR et.is_deductive = TRUE)
                    ORDER BY et.edge_id ASC
                    """,
                    (node_id, snap, depth, include_non_deductive, snap, include_non_deductive),
                ).fetchall()
                edges = [
                    {
                        "edge_id": r[0],
                        "from_id": r[1],
                        "to_id": r[2],
                        "kind": r[3],
                        "is_deductive": bool(r[4]),
                        "terms_applied": list(r[5] or ()),
                        "gate_status": r[6],
                        "note": r[7],
                    }
                    for r in rows
                ]
                return Ok({"root_node_id": node_id, "snapshot_revision": snap, "depth": depth, "edges": edges})
        except Exception as exc:
            return Err(Refusal(AtlasErrorCode.STORAGE_ERROR, f"PostgresGraphStoreAdapter query_neighborhood failed: {exc}"))

    def resolve_locator(self, locator: GraphDbLocator) -> Result[dict[str, Any], Refusal]:
        node_id = locator.node_uri.rsplit("/", 1)[-1].split("#")[-1]
        return self.query_neighborhood(node_id=node_id, depth=1, include_non_deductive=True)
