"""Disk-backed scratch tables (implements the ``Scratch`` port).

Cross-shard questions (exact duplicates, renames, import resolution, reverse imports)
need every path at once. Holding 350,000 paths and hashes in Python dicts is avoidable:
SQLite keeps them on disk in a temporary file and answers with indexed queries, so the
Python process stays bounded. The scratch database is deleted when closed.
"""
from __future__ import annotations

import json
import os
import sqlite3
import tempfile


class SqliteScratch:
    def __init__(self, directory: str | None = None):
        fd, self.path = tempfile.mkstemp(prefix="lean_inventory_", suffix=".sqlite", dir=directory)
        os.close(fd)
        self.db = sqlite3.connect(self.path)
        self.db.executescript(
            """
            PRAGMA journal_mode=OFF;
            PRAGMA synchronous=OFF;
            PRAGMA cache_size=-20000;
            CREATE TABLE prev(path TEXT PRIMARY KEY, sha TEXT NOT NULL);
            CREATE TABLE cur(path TEXT PRIMARY KEY, sha TEXT NOT NULL, bytes INTEGER NOT NULL,
                             module TEXT NOT NULL, module_root TEXT NOT NULL, collection TEXT NOT NULL);
            CREATE TABLE imp(path TEXT NOT NULL, target TEXT NOT NULL);
            """
        )
        self._pending = 0

    def _tick(self):
        self._pending += 1
        if self._pending >= 20000:
            self.db.commit()
            self._pending = 0

    def add_previous(self, path: str, sha256: str) -> None:
        self.db.execute("INSERT OR REPLACE INTO prev VALUES (?, ?)", (path, sha256))
        self._tick()

    def add_current(self, record) -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO cur VALUES (?, ?, ?, ?, ?, ?)",
            (record.path, record.sha256, record.bytes, record.module, record.module_root, record.collection),
        )
        if isinstance(record.imports, list):
            self.db.executemany("INSERT INTO imp VALUES (?, ?)", [(record.path, t) for t in record.imports])
        self._tick()

    def finish_loading(self) -> None:
        self.db.commit()
        self.db.executescript(
            """
            CREATE INDEX IF NOT EXISTS cur_sha ON cur(sha);
            CREATE INDEX IF NOT EXISTS cur_module ON cur(module);
            CREATE INDEX IF NOT EXISTS prev_sha ON prev(sha);
            CREATE INDEX IF NOT EXISTS imp_target ON imp(target);
            CREATE INDEX IF NOT EXISTS imp_path ON imp(path);
            """
        )

    def changes(self, sample: int) -> dict:
        q = self.db.execute
        has_prev = q("SELECT COUNT(*) FROM prev").fetchone()[0]
        modified = q("SELECT c.path FROM cur c JOIN prev p ON p.path = c.path WHERE p.sha <> c.sha ORDER BY c.path").fetchall()
        unchanged = q("SELECT COUNT(*) FROM cur c JOIN prev p ON p.path = c.path AND p.sha = c.sha").fetchone()[0]
        q("CREATE TEMP TABLE added AS SELECT path, sha FROM cur WHERE path NOT IN (SELECT path FROM prev)")
        q("CREATE TEMP TABLE gone AS SELECT path, sha FROM prev WHERE path NOT IN (SELECT path FROM cur)")
        # One-to-one rename pairing: the k-th vanished path with a hash pairs with the k-th new path with it.
        renames = q(
            """
            WITH a AS (SELECT path, sha, ROW_NUMBER() OVER (PARTITION BY sha ORDER BY path) AS k FROM added),
                 g AS (SELECT path, sha, ROW_NUMBER() OVER (PARTITION BY sha ORDER BY path) AS k FROM gone)
            SELECT g.path, a.path, a.sha FROM a JOIN g ON a.sha = g.sha AND a.k = g.k ORDER BY g.path
            """
        ).fetchall()
        renamed_from = {r[0] for r in renames}
        renamed_to = {r[1] for r in renames}
        added = [r[0] for r in q("SELECT path FROM added ORDER BY path") if r[0] not in renamed_to]
        deleted = [r[0] for r in q("SELECT path FROM gone ORDER BY path") if r[0] not in renamed_from]
        q("DROP TABLE added")
        q("DROP TABLE gone")
        return {
            "previous_files": has_prev if has_prev else None,
            "added": added,
            "modified": [m[0] for m in modified],
            "deleted": deleted,
            "renames": [{"from": r[0], "to": r[1], "sha256": r[2]} for r in renames],
            "unchanged": unchanged,
        }

    def duplicate_groups(self):
        """Exact byte duplicates: groups of two or more paths sharing a SHA-256, largest waste first."""
        rows = self.db.execute(
            """
            SELECT sha, bytes, COUNT(*) AS n, json_group_array(json_array(path, collection, module))
            FROM (SELECT * FROM cur ORDER BY path)
            GROUP BY sha HAVING n > 1
            ORDER BY bytes * (n - 1) DESC, sha
            """
        )
        for sha, size, n, members in rows:
            items = json.loads(members)
            yield {
                "sha256": sha,
                "bytes": size,
                "copies": n,
                "redundant_bytes": size * (n - 1),
                "collections": sorted({m[1] for m in items}),
                "paths": [m[0] for m in items],
                "modules": [m[2] for m in items],
            }

    def module_index_ready(self) -> None:
        return None

    def resolve(self, module: str, module_root: str) -> list[str]:
        same = [r[0] for r in self.db.execute(
            "SELECT path FROM cur WHERE module = ? AND module_root = ? ORDER BY path", (module, module_root))]
        if same:
            return same
        return [r[0] for r in self.db.execute("SELECT path FROM cur WHERE module = ? ORDER BY path", (module,))]

    def importers_of(self, module: str) -> int:
        return self.db.execute("SELECT COUNT(DISTINCT path) FROM imp WHERE target = ?", (module,)).fetchone()[0]

    def imports_of(self, path: str) -> list[str]:
        return [r[0] for r in self.db.execute("SELECT target FROM imp WHERE path = ? ORDER BY rowid", (path,))]

    def record_of(self, path: str):
        return self.db.execute("SELECT path, sha, bytes, module, module_root, collection FROM cur WHERE path = ?", (path,)).fetchone()

    def paths_with_prefix(self, prefix: str) -> list[tuple]:
        return self.db.execute(
            "SELECT path, sha, bytes, module, module_root, collection FROM cur WHERE path >= ? AND path < ? ORDER BY path",
            (prefix, prefix + "\uffff"),
        ).fetchall()

    def close(self) -> None:
        self.db.close()
        if os.path.exists(self.path):
            os.remove(self.path)
