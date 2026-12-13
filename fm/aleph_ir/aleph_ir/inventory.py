"""Incremental source inventory: streaming walk, digests, resume/invalidate.

Design target ~185k files: os.walk generator, one file in memory at a time,
state in SQLite, bounded batches. Classification: ok | missing |
unsupported | unscanned (known but not yet processed in this pass).
Pinned toolchain (what the source declares) and checked toolchain (what we
actually ran) are distinct fields; mismatch => unsupported, never silently ok.

Scan is two-pass, separating discovery from resolution/classification:
  pass 1 (discovery): walk every source, record path/digest/module/imports
    in a temp table. No classification decisions are made here.
  pass 2 (resolve+classify): for each discovered source, resolve its
    transitive import closure against the *complete* discovery set (so the
    closure digest is independent of walk/scan order and of batch limits),
    then apply the resume key.

Resume key: a stored record is skipped only if ALL of source sha256,
repository revision, package, pinned toolchain, checked toolchain, parsed
imports, and import closure digest match the current scan, and its
classification is terminal (ok|unsupported). Any difference invalidates:
the record is rewritten, classification recomputed, and compile/extraction
statuses reset. In particular a toolchain change or a dependency source
change (which changes importers' closure digests) never leaves a stale ok.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, sqlite3, sys, time
from dataclasses import dataclass, field, asdict
from typing import Iterator, Optional

# A module-name component is either a plain identifier or a quoted
# identifier «...» (Lean allows e.g. import Aleph.«foo-bar»).
_COMPONENT = r"(?:«[^»\n]+»|[\w']+)"
_IMPORT = re.compile(
    r"^\s*(?:public\s+|private\s+)?import\s+("
    + _COMPONENT + r"(?:\." + _COMPONENT + r")*)",
    re.M)
_COMPONENT_SPLIT = re.compile(r"«([^»]*)»|([^.]+)")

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
    """Imported module names as written, quoted components preserved,
    e.g. 'Aleph.«foo-bar»', '«my-mod».Foo'."""
    return sorted(set(_IMPORT.findall(text)))

def canon_module(name: str) -> str:
    """Canonical form for matching imports to discovered modules and for
    closure digests: quoted components unquoted, so import
    Aleph.«foo-bar» matches the module derived from Aleph/foo-bar.lean
    ('Aleph.foo-bar'), and the digest is quoting-style independent."""
    parts = []
    for quoted, plain in _COMPONENT_SPLIT.findall(name):
        parts.append(quoted if quoted else plain)
    return ".".join(parts)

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

    def _known_record(self, path: str) -> Optional[dict]:
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?",
            (path,)).fetchone()
        if not row:
            return None
        try:
            return json.loads(row[0])
        except (ValueError, TypeError):
            return {}  # corrupt/legacy record: matches nothing, reprocessed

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

    def _discover(self, root: str) -> int:
        """Pass 1: record every source's digest/module/imports in a temp
        table. Makes no classification or resume decisions, so pass 2 sees
        the complete dependency graph regardless of walk order or batch."""
        self.conn.execute("DROP TABLE IF EXISTS temp.discovery")
        self.conn.execute("""CREATE TEMP TABLE discovery(
            path TEXT PRIMARY KEY, sha256 TEXT, git_blob TEXT, module TEXT,
            module_canon TEXT, imports_json TEXT, size INTEGER)""")
        seen = 0
        for rel in self._walk(root):
            if os.path.abspath(os.path.join(root, rel)) in (
                    self.db_path, self.db_path + "-wal", self.db_path + "-shm"):
                continue  # never inventory our own state DB
            with open(os.path.join(root, rel), "rb") as fh:
                data = fh.read()
            module = module_of(rel)
            self.conn.execute(
                "INSERT INTO discovery VALUES(?,?,?,?,?,?,?)",
                (rel, hashlib.sha256(data).hexdigest(), git_blob_digest(data),
                 module, canon_module(module),
                 json.dumps(parse_imports(data.decode("utf-8", "replace"))),
                 len(data)))
            seen += 1
        self.conn.execute(
            "CREATE INDEX discovery_module ON discovery(module_canon)")
        self.conn.commit()
        return seen

    def _closure_digest(self, imports: list) -> str:
        """Transitive import digest resolved against the complete pass-1
        discovery set (bounded, cycle-safe). Unknown/external imports
        contribute their canonical name only (marked '?'); if such a
        dependency later appears in the tree, the digest changes and the
        importer is invalidated."""
        seen, frontier, parts = set(), [canon_module(m) for m in imports], []
        while frontier and len(seen) < 100000:
            mod = frontier.pop()
            if mod in seen:
                continue
            seen.add(mod)
            row = self.conn.execute(
                "SELECT sha256, imports_json FROM discovery "
                "WHERE module_canon=? ORDER BY path LIMIT 1", (mod,)).fetchone()
            if row:
                parts.append(f"{mod}={row[0]}")
                frontier.extend(canon_module(m) for m in json.loads(row[1]))
            else:
                parts.append(f"{mod}=?")
        return hashlib.sha256("\n".join(sorted(parts)).encode()).hexdigest()

    @staticmethod
    def _resume_key_matches(known: Optional[dict], *, sha256, repo_revision,
                            package, pinned_toolchain, checked_toolchain,
                            imports, closure_digest) -> bool:
        """Skip only when every input to classification is unchanged."""
        if not known:
            return False
        return (
            known.get("classification") in ("ok", "unsupported")
            and known.get("sha256") == sha256
            and known.get("repo_revision", "") == repo_revision
            and known.get("package", "") == package
            and known.get("pinned_toolchain", "") == pinned_toolchain
            and known.get("checked_toolchain", "") == checked_toolchain
            and known.get("imports", []) == imports
            and known.get("import_closure_digest", "") == closure_digest)

    def scan(self, root: str, *, repo_revision="", package="",
             pinned_toolchain="", checked_toolchain="",
             batch: Optional[int] = None, expected: Optional[list] = None) -> dict:
        """One bounded pass. Idempotent: records whose full resume key
        (source digest, revision, package, pinned+checked toolchain,
        imports, dependency closure digest) is unchanged are skipped; any
        difference invalidates (record rewritten, classification recomputed,
        statuses reset). Batch bounds records (re)classified this pass;
        discovery always covers the whole tree so closures are complete
        even in a partial pass. Returns stats; call again to resume after
        interruption/batch limit."""
        stats = dict(seen=0, processed=0, skipped=0, invalidated=0,
                     missing=0, unsupported=0, remaining_estimate=None)
        toolchain_mismatch = bool(pinned_toolchain and checked_toolchain
                                  and pinned_toolchain != checked_toolchain)
        stats["seen"] = self._discover(root)
        pending = 0
        rows = self.conn.execute(
            "SELECT path, sha256, git_blob, module, imports_json, size "
            "FROM discovery ORDER BY path")
        for rel, sha, blob, module, imports_json, size in rows:
            imports = json.loads(imports_json)
            closure = self._closure_digest(imports)
            known = self._known_record(rel)
            if self._resume_key_matches(
                    known, sha256=sha, repo_revision=repo_revision,
                    package=package, pinned_toolchain=pinned_toolchain,
                    checked_toolchain=checked_toolchain, imports=imports,
                    closure_digest=closure):
                stats["skipped"] += 1
                continue
            if batch is not None and stats["processed"] >= batch:
                pending += 1  # leave for resume; not classified this pass
                continue
            if known:
                stats["invalidated"] += 1
            rec = SourceRecord(
                path=rel, repo_revision=repo_revision, git_blob=blob,
                sha256=sha, package=package, module=module,
                pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain, imports=imports,
                import_closure_digest=closure, size=size)
            if not rel.endswith(".lean") or toolchain_mismatch:
                rec.classification = "unsupported"
                stats["unsupported"] += 1
            else:
                rec.classification = "ok"
            self._store(rec)
            stats["processed"] += 1
            if stats["processed"] % 500 == 0:
                self.conn.commit()
        stats["remaining_estimate"] = pending
        # expected-but-absent => missing
        for rel in (expected or []):
            if not self.conn.execute(
                    "SELECT 1 FROM discovery WHERE path=?", (rel,)).fetchone() \
                    and not os.path.exists(os.path.join(root, rel)):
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
