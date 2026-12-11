"""SQLite store for OEARS math skeletons with FTS5 search.

Fail-closed on empty query. Content-bound package rows via tree_sha256.
AuthorityEffect: None. 
"""

from __future__ import annotations

import sqlite3
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional, Sequence

from omega_engine_woland.domain.research.math_skeleton import (
    SkeletonNode,
    extract_package_skeleton,
    skeleton_summary,
)
from omega_engine_woland.infrastructure.research.tree_hash import tree_sha256


class SkeletonDbError(ValueError):
    """Skeleton DB failure."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass
class SkeletonDb:
    """Process-local SQLite skeleton index."""

    path: Path

    def __post_init__(self) -> None:
        self.path = Path(self.path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._init_schema()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.path))
        conn.row_factory = sqlite3.Row
        return conn

    def _init_schema(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS packages (
                  package_id TEXT PRIMARY KEY,
                  paper_stem TEXT NOT NULL,
                  paper_root TEXT NOT NULL,
                  tree_sha256 TEXT NOT NULL,
                  node_count INTEGER NOT NULL DEFAULT 0,
                  indexed_at_utc TEXT NOT NULL,
                  authority_effect TEXT NOT NULL DEFAULT 'None',
                  schema_version TEXT NOT NULL DEFAULT 'omega.oears.skeleton.v0'
                );

                CREATE TABLE IF NOT EXISTS skeleton_nodes (
                  id INTEGER PRIMARY KEY AUTOINCREMENT,
                  package_id TEXT NOT NULL,
                  kind TEXT NOT NULL,
                  text TEXT NOT NULL,
                  path TEXT NOT NULL,
                  line_start INTEGER NOT NULL,
                  line_end INTEGER NOT NULL,
                  order_index INTEGER NOT NULL,
                  FOREIGN KEY(package_id) REFERENCES packages(package_id)
                    ON DELETE CASCADE
                );

                CREATE INDEX IF NOT EXISTS idx_skel_pkg
                  ON skeleton_nodes(package_id);
                CREATE INDEX IF NOT EXISTS idx_skel_kind
                  ON skeleton_nodes(kind);

                CREATE VIRTUAL TABLE IF NOT EXISTS skeleton_fts USING fts5(
                  package_id UNINDEXED,
                  kind UNINDEXED,
                  path UNINDEXED,
                  text,
                  line_start UNINDEXED,
                  line_end UNINDEXED,
                  order_index UNINDEXED,
                  tokenize = 'unicode61'
                );
                """
            )

    def index_package(
        self,
        *,
        package_id: str,
        paper_root: Path | str,
        paper_stem: str = "",
        nodes: Optional[Sequence[SkeletonNode]] = None,
    ) -> dict[str, Any]:
        """Replace index for package_id from paper_root (or precomputed nodes)."""
        if not package_id.strip():
            raise SkeletonDbError("package_id required")
        root = Path(paper_root).resolve()
        if not root.is_dir():
            raise SkeletonDbError(f"paper_root not a directory: {root}")
        stem = paper_stem.strip() or root.name
        if nodes is None:
            nodes = extract_package_skeleton(root)
        th = tree_sha256(root)
        now = _utc_now()
        with self._connect() as conn:
            conn.execute("DELETE FROM skeleton_fts WHERE package_id = ?", (package_id,))
            conn.execute(
                "DELETE FROM skeleton_nodes WHERE package_id = ?", (package_id,)
            )
            conn.execute("DELETE FROM packages WHERE package_id = ?", (package_id,))
            conn.execute(
                """
                INSERT INTO packages(
                  package_id, paper_stem, paper_root, tree_sha256,
                  node_count, indexed_at_utc, authority_effect
                ) VALUES (?, ?, ?, ?, ?, ?, 'None')
                """,
                (package_id, stem, str(root), th, len(nodes), now),
            )
            for n in nodes:
                conn.execute(
                    """
                    INSERT INTO skeleton_nodes(
                      package_id, kind, text, path,
                      line_start, line_end, order_index
                    ) VALUES (?, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        package_id,
                        n.kind,
                        n.text,
                        n.path,
                        n.line_start,
                        n.line_end,
                        n.order_index,
                    ),
                )
                conn.execute(
                    """
                    INSERT INTO skeleton_fts(
                      package_id, kind, path, text,
                      line_start, line_end, order_index
                    ) VALUES (?, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        package_id,
                        n.kind,
                        n.path,
                        n.text,
                        n.line_start,
                        n.line_end,
                        n.order_index,
                    ),
                )
            conn.commit()
        summary = skeleton_summary(nodes)
        return {
            "package_id": package_id,
            "paper_stem": stem,
            "paper_root": str(root),
            "tree_sha256": th,
            "node_count": len(nodes),
            "indexed_at_utc": now,
            "summary": summary,
            "authority_effect": "None",
        }

    def search(
        self,
        query: str,
        *,
        package_id: Optional[str] = None,
        limit: int = 20,
    ) -> list[dict[str, Any]]:
        """
        FTS5 search. Empty query refused.
        Not a ranking claim — BM25 order is transport only.
        """
        q = (query or "").strip()
        if not q:
            raise SkeletonDbError("query required (empty search refused)")
        if limit < 1 or limit > 200:
            raise SkeletonDbError("limit must be in 1..200")
        # Escape FTS special chars lightly: quote as phrase if has spaces
        fts_q = q
        if any(c in q for c in '"*'):
            fts_q = q.replace('"', '""')
        sql = """
            SELECT package_id, kind, path, text, line_start, line_end, order_index
            FROM skeleton_fts
            WHERE skeleton_fts MATCH ?
        """
        params: list[Any] = [fts_q]
        if package_id:
            sql += " AND package_id = ?"
            params.append(package_id)
        sql += " LIMIT ?"
        params.append(limit)
        with self._connect() as conn:
            try:
                rows = conn.execute(sql, params).fetchall()
            except sqlite3.OperationalError as e:
                raise SkeletonDbError(f"fts search failed: {e}") from e
        return [
            {
                "package_id": r["package_id"],
                "kind": r["kind"],
                "path": r["path"],
                "text": r["text"],
                "line_start": r["line_start"],
                "line_end": r["line_end"],
                "order_index": r["order_index"],
                "authority_effect": "None",
            }
            for r in rows
        ]

    def list_nodes(self, package_id: str, *, limit: int = 500) -> list[dict[str, Any]]:
        if not package_id.strip():
            raise SkeletonDbError("package_id required")
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT package_id, kind, path, text, line_start, line_end, order_index
                FROM skeleton_nodes
                WHERE package_id = ?
                ORDER BY order_index ASC
                LIMIT ?
                """,
                (package_id, limit),
            ).fetchall()
        return [dict(r) | {"authority_effect": "None"} for r in rows]

    def get_package(self, package_id: str) -> Optional[dict[str, Any]]:
        with self._connect() as conn:
            row = conn.execute(
                "SELECT * FROM packages WHERE package_id = ?",
                (package_id,),
            ).fetchone()
        return dict(row) if row else None
