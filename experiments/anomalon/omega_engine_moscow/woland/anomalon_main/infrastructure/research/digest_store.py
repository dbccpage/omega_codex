"""OEARS S5 digest SQLite store. AuthorityEffect: None."""

from __future__ import annotations

import json
import sqlite3
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from omega_engine_woland.use_cases.research.package_digest import (
    PackageDigest,
    build_package_digest,
)


class DigestStoreError(ValueError):
    """Digest store failure."""


@dataclass
class DigestStore:
    path: Path

    def __post_init__(self) -> None:
        self.path = Path(self.path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS package_digests (
                  package_id TEXT PRIMARY KEY,
                  paper_stem TEXT NOT NULL,
                  paper_root TEXT NOT NULL,
                  tree_sha256 TEXT NOT NULL,
                  digest_sha256 TEXT NOT NULL,
                  total_chars INTEGER NOT NULL,
                  max_total_chars INTEGER NOT NULL,
                  truncated INTEGER NOT NULL,
                  payload_json TEXT NOT NULL,
                  authority_effect TEXT NOT NULL DEFAULT 'None'
                );
                """
            )

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.path))
        conn.row_factory = sqlite3.Row
        return conn

    def put(self, dig: PackageDigest) -> dict[str, Any]:
        payload = dig.to_dict()
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO package_digests(
                  package_id, paper_stem, paper_root, tree_sha256, digest_sha256,
                  total_chars, max_total_chars, truncated, payload_json, authority_effect
                ) VALUES (?,?,?,?,?,?,?,?,?,'None')
                ON CONFLICT(package_id) DO UPDATE SET
                  paper_stem=excluded.paper_stem, paper_root=excluded.paper_root,
                  tree_sha256=excluded.tree_sha256, digest_sha256=excluded.digest_sha256,
                  total_chars=excluded.total_chars, max_total_chars=excluded.max_total_chars,
                  truncated=excluded.truncated, payload_json=excluded.payload_json,
                  authority_effect='None'
                """,
                (
                    dig.package_id,
                    dig.paper_stem,
                    dig.paper_root,
                    dig.tree_sha256,
                    dig.digest_sha256,
                    dig.total_chars,
                    dig.max_total_chars,
                    1 if dig.truncated else 0,
                    json.dumps(payload, sort_keys=True),
                ),
            )
            conn.commit()
        return payload

    def get(self, package_id: str) -> Optional[dict[str, Any]]:
        with self._connect() as conn:
            row = conn.execute(
                "SELECT payload_json FROM package_digests WHERE package_id=?",
                (package_id,),
            ).fetchone()
        return json.loads(row["payload_json"]) if row else None

    def index_package(
        self,
        *,
        package_id: str,
        paper_root: Path | str,
        paper_stem: str = "",
        max_total_chars: int = 12_000,
    ) -> dict[str, Any]:
        dig = build_package_digest(
            package_id=package_id,
            paper_root=paper_root,
            paper_stem=paper_stem,
            max_total_chars=max_total_chars,
        )
        return self.put(dig)
