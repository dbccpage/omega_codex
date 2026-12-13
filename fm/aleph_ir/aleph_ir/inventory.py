"""Incremental source inventory: streaming walk, digests, resume/invalidate.

Design target ~185k files: os.walk generator, one file in memory at a time,
state in SQLite, bounded batches. Classification: ok | missing |
unsupported | unscanned (known but not yet processed in this pass).
Pinned toolchain (what the source declares) and checked toolchain (what we
actually ran) are distinct fields; mismatch => unsupported, never silently ok.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, sqlite3, sys, time
from dataclasses import dataclass, field, asdict
from typing import Iterator, Optional

_IMPORT = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.M)

@dataclass
class SourceRecord:
    path: str                      # relative to root
    repo_revision: str = ""
    git_blob: str = ""             # sha1 blob id, as git computes it
    sha256: str = ""
    package: str = ""
    module: str = ""
    pinned_toolchain: str = ""
    checked_toolchain: str = ""
    imports: list = field(default_factory=list)
    import_closure_digest: str = ""
    compile_status: str = "not_attempted"     # ok|failed|not_attempted
    extraction_status: str = "not_attempted"  # ok|failed|not_attempted
    classification: str = "unscanned"         # ok|missing|unsupported|unscanned
    size: int = 0

def git_blob_digest(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def module_of(relpath: str) -> str:
    p = relpath[:-5] if relpath.endswith(".lean") else relpath
    return p.replace(os.sep, ".").replace("/", ".")

def parse_imports(text: str) -> list:
    return sorted(set(_IMPORT.findall(text)))

class Inventory:
    def __init__(self, db_path: str):
        self.db_path = os.path.abspath(db_path)
        self.conn = sqlite3.connect(db_path)
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS inventory_state(
            path TEXT PRIMARY KEY, sha256 TEXT, classification TEXT,
            record_json TEXT, updated REAL)""")
        self.conn.commit()

    def close(self):
        self.conn.close()

    def _known(self, path: str):
        return self.conn.execute(
            "SELECT sha256, classification FROM inventory_state WHERE path=?",
            (path,)).fetchone()

    def _store(self, rec: SourceRecord):
        self.conn.execute(
            "INSERT INTO inventory_state VALUES(?,?,?,?,?) "
            "ON CONFLICT(path) DO UPDATE SET sha256=excluded.sha256,"
            "classification=excluded.classification,"
            "record_json=excluded.record_json,updated=excluded.updated",
            (rec.path, rec.sha256, rec.classification,
             json.dumps(asdict(rec)), time.time()))

    def mark(self, path: str, compile_status=None, extraction_status=None):
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = SourceRecord(**json.loads(row[0]))
        if compile_status: rec.compile_status = compile_status
        if extraction_status: rec.extraction_status = extraction_status
        self._store(rec)
        self.conn.commit()

    def get(self, path: str) -> Optional[SourceRecord]:
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        return SourceRecord(**json.loads(row[0])) if row else None

    def counts(self) -> dict:
        return dict(self.conn.execute(
            "SELECT classification, COUNT(*) FROM inventory_state GROUP BY 1"))

    def _closure_digest(self, imports: list) -> str:
        """Transitive import digest via state DB (bounded, cycle-safe).
        Unknown imports contribute their name only (marked '?')."""
        seen, frontier, parts = set(), list(imports), []
        while frontier and len(seen) < 100000:
            mod = frontier.pop()
            if mod in seen:
                continue
            seen.add(mod)
            row = self.conn.execute(
                "SELECT sha256, record_json FROM inventory_state "
                "WHERE json_extract(record_json,'$.module')=? LIMIT 1", (mod,)).fetchone()
            if row:
                parts.append(f"{mod}={row[0]}")
                frontier.extend(json.loads(row[1]).get("imports", []))
            else:
                parts.append(f"{mod}=?")
        return hashlib.sha256("\n".join(sorted(parts)).encode()).hexdigest()

    def scan(self, root: str, *, repo_revision="", package="",
             pinned_toolchain="", checked_toolchain="",
             batch: Optional[int] = None, expected: Optional[list] = None) -> dict:
        """One bounded pass. Idempotent: unchanged done files are skipped;
        a changed digest invalidates (record rewritten, statuses reset).
        Returns stats; call again to resume after interruption/batch limit."""
        stats = dict(seen=0, processed=0, skipped=0, invalidated=0,
                     missing=0, unsupported=0, remaining_estimate=None)
        toolchain_mismatch = bool(pinned_toolchain and checked_toolchain
                                  and pinned_toolchain != checked_toolchain)
        seen_paths = set()
        for rel in self._walk(root):
            if os.path.abspath(os.path.join(root, rel)) in (
                    self.db_path, self.db_path + "-wal", self.db_path + "-shm"):
                continue  # never inventory our own state DB
            stats["seen"] += 1
            seen_paths.add(rel)
            full = os.path.join(root, rel)
            with open(full, "rb") as fh:
                data = fh.read()
            sha = hashlib.sha256(data).hexdigest()
            known = self._known(rel)
            if known and known[0] == sha and known[1] in ("ok", "unsupported"):
                stats["skipped"] += 1
                continue
            if batch is not None and stats["processed"] >= batch:
                continue  # leave unscanned; resume picks it up
            if known and known[0] != sha:
                stats["invalidated"] += 1
            rec = SourceRecord(
                path=rel, repo_revision=repo_revision,
                git_blob=git_blob_digest(data), sha256=sha, package=package,
                module=module_of(rel), pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain,
                imports=parse_imports(data.decode("utf-8", "replace")),
                size=len(data))
            if not rel.endswith(".lean") or toolchain_mismatch:
                rec.classification = "unsupported"
                stats["unsupported"] += 1
            else:
                rec.classification = "ok"
            rec.import_closure_digest = self._closure_digest(rec.imports)
            self._store(rec)
            stats["processed"] += 1
            if stats["processed"] % 500 == 0:
                self.conn.commit()
        # expected-but-absent => missing
        for rel in (expected or []):
            if rel not in seen_paths and not os.path.exists(os.path.join(root, rel)):
                rec = SourceRecord(path=rel, repo_revision=repo_revision,
                                   package=package, module=module_of(rel),
                                   pinned_toolchain=pinned_toolchain,
                                   checked_toolchain=checked_toolchain,
                                   classification="missing")
                self._store(rec)
                stats["missing"] += 1
        self.conn.commit()
        return stats

    @staticmethod
    def _walk(root: str) -> Iterator[str]:
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames.sort()
            for fn in sorted(filenames):
                yield os.path.relpath(os.path.join(dirpath, fn), root)

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.inventory")
    ap.add_argument("root"); ap.add_argument("--db", required=True)
    ap.add_argument("--batch", type=int, default=None)
    ap.add_argument("--revision", default=""); ap.add_argument("--package", default="")
    ap.add_argument("--pinned-toolchain", default="")
    ap.add_argument("--checked-toolchain", default="")
    a = ap.parse_args(argv)
    inv = Inventory(a.db)
    stats = inv.scan(a.root, repo_revision=a.revision, package=a.package,
                     pinned_toolchain=a.pinned_toolchain,
                     checked_toolchain=a.checked_toolchain, batch=a.batch)
    print(json.dumps({"stats": stats, "counts": inv.counts()}, sort_keys=True))
    inv.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
