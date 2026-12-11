"""SQLite persistence for research literature receipts. AuthorityEffect: None.

The persisted v0 schema and per-package citation-key replacement semantics are
unchanged. This adapter is not an append-only publication or authority ledger.
"""

from __future__ import annotations

import json
import sqlite3
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from omega_engine_woland.domain.research.literature_receipt import (
    LiteratureError,
    LiteratureReceipt,
)


@dataclass
class LiteratureStore:
    path: Path

    def __post_init__(self) -> None:
        self.path = Path(self.path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS literature_receipts (
                  receipt_id TEXT PRIMARY KEY,
                  package_id TEXT NOT NULL,
                  cite_key TEXT NOT NULL,
                  title TEXT NOT NULL,
                  authors TEXT NOT NULL DEFAULT '',
                  year TEXT NOT NULL DEFAULT '',
                  venue TEXT NOT NULL DEFAULT '',
                  arxiv_id TEXT NOT NULL DEFAULT '',
                  doi TEXT NOT NULL DEFAULT '',
                  url TEXT NOT NULL DEFAULT '',
                  binding_note TEXT NOT NULL DEFAULT '',
                  source_kind TEXT NOT NULL,
                  bound_at_utc TEXT NOT NULL,
                  content_fingerprint TEXT NOT NULL,
                  authority_effect TEXT NOT NULL DEFAULT 'None',
                  claims_global_green INTEGER NOT NULL DEFAULT 0,
                  schema_version TEXT NOT NULL,
                  UNIQUE(package_id, cite_key)
                );
                CREATE INDEX IF NOT EXISTS idx_lit_pkg ON literature_receipts(package_id);
                """
            )

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.path))
        conn.row_factory = sqlite3.Row
        return conn

    def put(self, rec: LiteratureReceipt) -> LiteratureReceipt:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO literature_receipts(
                  receipt_id, package_id, cite_key, title, authors, year, venue,
                  arxiv_id, doi, url, binding_note, source_kind, bound_at_utc,
                  content_fingerprint, authority_effect, claims_global_green, schema_version
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                ON CONFLICT(package_id, cite_key) DO UPDATE SET
                  receipt_id=excluded.receipt_id, title=excluded.title,
                  authors=excluded.authors, year=excluded.year, venue=excluded.venue,
                  arxiv_id=excluded.arxiv_id, doi=excluded.doi, url=excluded.url,
                  binding_note=excluded.binding_note, source_kind=excluded.source_kind,
                  bound_at_utc=excluded.bound_at_utc,
                  content_fingerprint=excluded.content_fingerprint,
                  authority_effect='None', claims_global_green=0,
                  schema_version=excluded.schema_version
                """,
                (
                    rec.receipt_id,
                    rec.package_id,
                    rec.cite_key,
                    rec.title,
                    rec.authors,
                    rec.year,
                    rec.venue,
                    rec.arxiv_id,
                    rec.doi,
                    rec.url,
                    rec.binding_note,
                    rec.source_kind,
                    rec.bound_at_utc,
                    rec.content_fingerprint,
                    "None",
                    0,
                    rec.schema_version,
                ),
            )
            conn.commit()
        return rec

    def list_for_package(self, package_id: str) -> list[dict[str, Any]]:
        if not package_id.strip():
            raise LiteratureError("package_id required")
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT * FROM literature_receipts WHERE package_id=? ORDER BY cite_key",
                (package_id,),
            ).fetchall()
        out = []
        for r in rows:
            d = dict(r)
            d["claims_global_green"] = bool(d.get("claims_global_green"))
            out.append(d)
        return out

    def write_jsonl(self, package_id: str, dest: Path | str) -> Path:
        # Validate/read the package before creating or truncating the output.
        rows = self.list_for_package(package_id)
        path = Path(dest)
        # Lexical/resolved aliases and distinct hard-link names must not turn
        # an export into a successful overwrite of its own SQLite source.
        if path.resolve() == self.path.resolve() or (
            path.exists() and path.samefile(self.path)
        ):
            raise LiteratureError("literature export destination aliases its database")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("w", encoding="utf-8") as f:
            for r in rows:
                f.write(json.dumps(r, sort_keys=True) + "\n")
        return path
