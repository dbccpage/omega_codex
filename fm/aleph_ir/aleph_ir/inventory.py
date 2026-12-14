"""Incremental source inventory: streaming walk, digests, resume/invalidate.

Design target ~185k files: os.walk generator, one file in memory at a time,
state in SQLite, bounded batches. Classification: ok | missing |
unsupported | unscanned (known but not yet processed in this pass).
Pinned toolchain (what the source declares) and checked toolchain (what we
actually ran) are distinct fields; mismatch => unsupported, never silently ok.

Scan separates discovery, immediate invalidation, and bounded reprocessing:
  pass 1 (discovery): walk every source under the root, record
    path/digest/module/imports in a temp table. Discovery always covers
    the whole root -- ``batch`` never limits it -- so a scan that returns
    holds a complete snapshot for that root. A scan that cannot complete
    discovery (root missing/not a directory, walk or read error) raises
    before touching stored records, so unscanned paths are never falsely
    deleted. (The snapshot is not atomic against concurrent mutation of
    the tree during the walk; each digest is as read.)
  pass 2 (immediate invalidation + deletion reconciliation, unbounded):
    every discovered record whose resume key mismatches the current
    environment is demoted in the stored record at once -- classification
    ``unscanned``, ``stale=True`` with a ``stale_reason``, compile and
    extraction statuses reset -- however small ``batch`` is. Previously
    known paths absent from the complete snapshot become ``missing`` /
    stale (deleted sources are never retained as valid, with or without
    an explicit ``expected`` list). New paths beyond the batch get an
    ``unscanned``/stale placeholder record. This pass commits before
    reprocessing, so a crash during reprocessing cannot resurrect stale
    evidence as current.
  pass 3 (bounded reprocessing): at most ``batch`` pending records are
    (re)classified this pass, clearing ``stale``; call again to converge.
    ``batch`` bounds only this pass (and the compile/extraction work it
    gates), never invalidation or reconciliation.

The inventory DB is scoped to one root, identified by ``root_id`` (hash of
the canonical root path) on each record. Deletion reconciliation applies
only to absent records of the scanned root (legacy records without a
``root_id`` are treated as in scope); absent records from another root
are out of scope and left untouched for the index layer to distinguish
by ``root_id``. Do not share one DB across roots: paths are root-relative.

The scan root is the tree that is walked. The Lean module root may be an
ancestor of that tree. Module identity is the path from the module root,
with each directory and the filename stem as one component. A stem that
contains ``.`` stays one component (``Aleph/0.8.1.0.0.FiniteReportIR.lean``
is ``Aleph.«0.8.1.0.0.FiniteReportIR»``). ``package`` is resume-key
metadata. It is not a module prefix. ``component_boundary.display`` still
joins component text and drops quoting; closure lookup does not use that
display. An import is resolved only when exactly one discovered ``.lean``
file has that identity. A unique path suffix is not a match. Ambiguous,
external, missing, and unsupported imports leave the closure incomplete.
``closure_certificate`` is empty unless ``closure_status`` is ``complete``.

Resume key: a stored record is skipped only if ALL of source sha256,
repository revision, package, pinned toolchain, checked toolchain, parsed
imports, import closure digest, module, and root match the current scan,
its classification is terminal (ok|unsupported), and it is not stale.
Any difference invalidates as in pass 2. In particular a toolchain change
or a dependency source change (which changes importers' closure digests)
never leaves a stale ok, and reverting the environment before
reprocessing does not silently restore ok -- the record stays stale
until pass 3 reclassifies it. Demoted/missing records retain their last
known module/digest/imports so the index layer can invalidate derived
evidence; inventory itself is standalone and does not touch the index.
"""
from __future__ import annotations
import argparse, hashlib, json, os, re, sqlite3, sys, time
from dataclasses import dataclass, field, asdict, fields
from typing import Iterator, Optional

# A module-name component is either a plain identifier or a quoted
# identifier «...» (Lean allows e.g. import Aleph.«foo-bar»).
_COMPONENT = r"(?:«[^»\n]+»|[\w']+)"
_IMPORT = re.compile(
    r"^\s*(?:public\s+|private\s+)?import\s+("
    + _COMPONENT + r"(?:\." + _COMPONENT + r")*)",
    re.M)
_TERMINAL = ("ok", "unsupported")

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
    import_closure_digest: str = ""   # invalidation fingerprint, not a certificate
    closure_certificate: str = ""     # fingerprint only when closure_status is complete
    closure_status: str = ""          # complete | incomplete
    compile_status: str = "not_attempted"     # ok|failed|not_attempted
    extraction_status: str = "not_attempted"  # ok|failed|not_attempted
    classification: str = "unscanned"         # ok|missing|unsupported|unscanned
    size: int = 0
    root_id: str = ""              # scope: hash of canonical root path
    # Derived-evidence status for the index layer: stale=True means the
    # record (and anything derived from it) must not be treated as
    # current -- pending reprocessing, deleted/missing, or unprocessed.
    stale: bool = False
    stale_reason: str = ""         # e.g. deleted, resume_key_mismatch:...

def git_blob_digest(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

_PLAIN_COMPONENT = re.compile(r"[\w']+\Z")

def components_from_relpath(relpath: str) -> tuple:
    """Path components of a module file. Dots inside a filename stay in
    that component. Only a trailing ``.lean`` suffix is removed."""
    norm = relpath.replace("\\", "/")
    if norm.endswith(".lean"):
        norm = norm[:-5]
    return tuple(part for part in norm.split("/") if part not in ("", "."))

def module_components(name: str) -> tuple:
    """Split a Lean module name on dots outside «quoted» components.

    ``A.«B.C»`` is ``("A", "B.C")``. ``A.B.C`` is ``("A", "B", "C")``.
    Optional quotes around a plain identifier are not a separate component.
    """
    parts, current, quoted = [], [], False
    for char in name:
        if char == "«" and not quoted:
            quoted = True
            continue
        if char == "»" and quoted:
            quoted = False
            continue
        if char == "." and not quoted:
            if current:
                parts.append("".join(current))
            current = []
            continue
        current.append(char)
    if current:
        parts.append("".join(current))
    return tuple(parts)

def display_module(components: tuple) -> str:
    """Canonical display. Plain identifiers stay bare. Any other component
    is quoted, so the display parses back to the same components."""
    shown = []
    for part in components:
        if _PLAIN_COMPONENT.fullmatch(part):
            shown.append(part)
        else:
            shown.append("«" + part + "»")
    return ".".join(shown)

def module_of(relpath: str) -> str:
    """Module display for a path relative to the Lean module root."""
    return display_module(components_from_relpath(relpath))

def parse_imports(text: str) -> list:
    """Imported module names as written, quoted components preserved,
    e.g. 'Aleph.«foo-bar»', '«my-mod».Foo'."""
    return sorted(set(_IMPORT.findall(text)))

def canon_module(name: str) -> str:
    """Identity key for closure lookup. This is the canonical display of
    structured components, not a flatten-and-unquote. ``A.«B.C»`` and
    ``A.B.C`` stay distinct. ``A.«B»`` and ``A.B`` are the same name.
    ``Aleph.«foo-bar»`` matches ``Aleph/foo-bar.lean``."""
    return display_module(module_components(name))

def module_root_pair(scan_root: str, module_root: str = "") -> tuple:
    """Real paths ``(scan_root, module_root)``. The module root contains
    the scan root. An empty module root means the scan root itself."""
    scan_real = os.path.realpath(scan_root)
    mod_real = os.path.realpath(module_root) if module_root else scan_real
    try:
        common = os.path.normcase(os.path.commonpath([
            os.path.normcase(scan_real), os.path.normcase(mod_real)]))
    except ValueError as exc:
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}") from exc
    if common != os.path.normcase(mod_real):
        raise ValueError(
            "module_root must contain the scan root; "
            f"{scan_real} is not under {mod_real}")
    return scan_real, mod_real

def root_id_of(root: str) -> str:
    return hashlib.sha256(os.path.realpath(root).encode()).hexdigest()

_RECORD_FIELDS = {f.name for f in fields(SourceRecord)}

def _record_from_dict(data: dict, path: Optional[str] = None) -> SourceRecord:
    """Build a record from stored JSON, tolerating legacy records that
    predate newer fields and ignoring unknown fields."""
    kw = {k: v for k, v in data.items() if k in _RECORD_FIELDS}
    if path is not None:
        kw["path"] = path
    kw.setdefault("path", "")
    if not isinstance(kw.get("imports", []), list):
        kw["imports"] = []
    if not isinstance(kw.get("size", 0), int):
        kw["size"] = 0
    kw["stale"] = bool(kw.get(
        "stale", kw.get("classification") not in _TERMINAL))
    return SourceRecord(**kw)

class Inventory:
    def __init__(self, db_path: str):
        self.db_path = os.path.abspath(db_path)
        self.conn = sqlite3.connect(db_path)
        self._mod_real = ""
        self._hit_cache = {}
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS inventory_state(
            path TEXT PRIMARY KEY, sha256 TEXT, classification TEXT,
            record_json TEXT, updated REAL,
            stale INTEGER NOT NULL DEFAULT 0)""")
        cols = {r[1] for r in
                self.conn.execute("PRAGMA table_info(inventory_state)")}
        if "stale" not in cols:  # pre-IR003 DB: add queryable stale flag
            self.conn.execute(
                "ALTER TABLE inventory_state "
                "ADD COLUMN stale INTEGER NOT NULL DEFAULT 0")
        self.conn.commit()

    def close(self):
        self.conn.close()

    def _known(self, path: str):
        """(record dict | None if unknown | {} if corrupt/legacy-broken,
        classification column | None, needs_backfill). Legacy dicts are
        normalized with stale/stale_reason/root_id defaults."""
        row = self.conn.execute(
            "SELECT classification, record_json FROM inventory_state "
            "WHERE path=?", (path,)).fetchone()
        if not row:
            return None, None, False
        try:
            data = json.loads(row[1])
        except (ValueError, TypeError):
            return {}, row[0], False  # corrupt: matches nothing
        if not isinstance(data, dict):
            return {}, row[0], False
        backfill = any(k not in data
                       for k in ("stale", "stale_reason", "root_id"))
        data.setdefault("stale",
                        data.get("classification") not in _TERMINAL)
        data.setdefault("stale_reason", "")
        data.setdefault("root_id", "")
        return data, row[0], backfill or not data["root_id"]

    def _known_record(self, path: str) -> Optional[dict]:
        return self._known(path)[0]

    def _store(self, rec: SourceRecord):
        self.conn.execute(
            "INSERT INTO inventory_state"
            "(path,sha256,classification,record_json,updated,stale) "
            "VALUES(?,?,?,?,?,?) "
            "ON CONFLICT(path) DO UPDATE SET sha256=excluded.sha256,"
            "classification=excluded.classification,"
            "record_json=excluded.record_json,updated=excluded.updated,"
            "stale=excluded.stale",
            (rec.path, rec.sha256, rec.classification,
             json.dumps(asdict(rec)), time.time(), int(rec.stale)))

    def mark(self, path: str, compile_status=None, extraction_status=None):
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        if not row:
            raise KeyError(path)
        rec = _record_from_dict(json.loads(row[0]), path)
        if "ok" in (compile_status, extraction_status) and (
                rec.stale or rec.classification != "ok"):
            raise ValueError(
                f"refusing to mark {path} ok: classification="
                f"{rec.classification} stale={rec.stale} "
                f"({rec.stale_reason or 'not current'}); reprocess first")
        if compile_status: rec.compile_status = compile_status
        if extraction_status: rec.extraction_status = extraction_status
        self._store(rec)
        self.conn.commit()

    def get(self, path: str) -> Optional[SourceRecord]:
        row = self.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?", (path,)).fetchone()
        return _record_from_dict(json.loads(row[0]), path) if row else None

    def counts(self) -> dict:
        return dict(self.conn.execute(
            "SELECT classification, COUNT(*) FROM inventory_state GROUP BY 1"))

    def _identity_paths(self, key: str) -> list:
        cached = self._hit_cache.get(key)
        if cached is not None:
            return cached
        hits = [row[0] for row in self.conn.execute(
            "SELECT path FROM discovery WHERE module_canon=? ORDER BY path",
            (key,))]
        self._hit_cache[key] = hits
        return hits

    def _import_status(self, raw: str) -> str:
        """Classify one import against discovery.

        ``resolved`` is exactly one ``.lean`` path with that identity.
        ``ambiguous`` is more than one path. ``unsupported`` is a unique
        non-``.lean`` path. Otherwise the name denotes one path under the
        module root: a present file outside this scan is ``external``, a
        hole in an owned first-component directory is ``missing``, and
        every other miss is ``external``. No path suffix is consulted.
        """
        key = canon_module(raw)
        hits = self._identity_paths(key)
        if len(hits) > 1:
            return "ambiguous"
        if len(hits) == 1:
            if hits[0].lower().endswith(".lean"):
                return "resolved"
            return "unsupported"
        comps = module_components(key)
        if not comps or not self._mod_real:
            return "unsupported" if not comps else "external"
        denoted = os.path.join(self._mod_real, *comps) + ".lean"
        if os.path.isfile(denoted):
            return "external"
        owned = os.path.isdir(os.path.join(self._mod_real, comps[0]))
        return "missing" if owned else "external"

    def resolution_counts(self) -> dict:
        """Import edges against the latest discovery snapshot.

        ``package`` is not consulted. A unique path suffix is not a hit.
        Requires ``scan`` to have completed discovery on this connection.
        """
        buckets = {
            "resolved": 0, "ambiguous": 0, "external": 0,
            "missing": 0, "unsupported": 0,
        }
        unresolved_names = set()
        for path, imports_json in self.conn.execute(
                "SELECT path, imports_json FROM discovery"):
            imports = json.loads(imports_json)
            if not str(path).lower().endswith(".lean"):
                for raw in imports:
                    buckets["unsupported"] += 1
                    unresolved_names.add(canon_module(raw))
                continue
            for raw in imports:
                status = self._import_status(raw)
                buckets[status] += 1
                if status != "resolved":
                    unresolved_names.add(canon_module(raw))
        duplicates = self.conn.execute(
            "SELECT COUNT(*) FROM ("
            "SELECT module_canon FROM discovery GROUP BY module_canon "
            "HAVING COUNT(*) > 1)").fetchone()[0]
        certificates = 0
        for (blob,) in self.conn.execute(
                "SELECT record_json FROM inventory_state"):
            try:
                rec = json.loads(blob)
            except (ValueError, TypeError):
                continue
            if not isinstance(rec, dict):
                continue
            certified = bool(rec.get("closure_certificate"))
            complete = rec.get("closure_status") == "complete"
            if certified and not complete:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if complete and certified:
                certificates += 1
        unresolved = (buckets["ambiguous"] + buckets["external"]
                      + buckets["missing"] + buckets["unsupported"])
        return {
            "resolved_import_edges": buckets["resolved"],
            "ambiguous_import_edges": buckets["ambiguous"],
            "external_import_edges": buckets["external"],
            "missing_import_edges": buckets["missing"],
            "unsupported_import_edges": buckets["unsupported"],
            "unresolved_import_edges": unresolved,
            "unresolved_module_names": len(unresolved_names),
            "duplicate_module_identities": duplicates,
            "complete_closure_certificates": certificates,
        }

    def _discover(self, root: str, module_root: str = "") -> int:
        """Pass 1: record every source's digest/module/imports in a temp
        table. Makes no classification or resume decisions, so later
        passes see the complete dependency graph and the complete path
        set regardless of walk order or batch. Raises on any walk/read
        error: an incomplete snapshot must never reconcile deletions.

        ``module`` is the path from ``module_root`` (default: the scan
        root), not a prefix taken from ``package``."""
        self.conn.execute("DROP TABLE IF EXISTS temp.discovery")
        self.conn.execute("""CREATE TEMP TABLE discovery(
            path TEXT PRIMARY KEY, sha256 TEXT, git_blob TEXT, module TEXT,
            module_canon TEXT, imports_json TEXT, size INTEGER)""")
        seen = 0
        scan_real, mod_real = module_root_pair(root, module_root)
        self._mod_real = mod_real
        self._hit_cache = {}
        db_real = os.path.realpath(self.db_path)
        own_state = {db_real, db_real + "-wal", db_real + "-shm"}
        for rel in self._walk(root):
            if os.path.join(scan_real, rel) in own_state:
                continue  # never inventory our own state DB
            with open(os.path.join(root, rel), "rb") as fh:
                data = fh.read()
            mod_rel = os.path.relpath(os.path.join(scan_real, rel), mod_real)
            module = module_of(mod_rel)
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

    def _closure_report(self, imports: list) -> tuple:
        """Return ``(fingerprint, certificate, status)``.

        The fingerprint covers every reached name. A resolved name
        contributes its source sha256 and its imports. An ambiguous name
        contributes no source sha256. External, missing, and unsupported
        names contribute ``?``. The certificate equals the fingerprint
        only when every reached name is resolved and the walk is not
        truncated. Otherwise the certificate is empty.
        """
        seen, frontier, parts = set(), [canon_module(m) for m in imports], []
        incomplete = False
        while frontier and len(seen) < 100000:
            mod = frontier.pop()
            if mod in seen:
                continue
            seen.add(mod)
            status = self._import_status(mod)
            if status != "resolved":
                incomplete = True
                mark = "ambiguous" if status == "ambiguous" else (
                    "unsupported" if status == "unsupported" else "?")
                parts.append(f"{mod}={mark}")
                continue
            rows = self.conn.execute(
                "SELECT sha256, imports_json FROM discovery "
                "WHERE module_canon=? ORDER BY path", (mod,)).fetchall()
            if len(rows) != 1:
                incomplete = True
                parts.append(f"{mod}=ambiguous")
                continue
            parts.append(f"{mod}={rows[0][0]}")
            frontier.extend(
                canon_module(m) for m in json.loads(rows[0][1]))
        if any(mod not in seen for mod in frontier):
            incomplete = True
            parts.append("truncated")
        fingerprint = hashlib.sha256(
            "\n".join(sorted(parts)).encode()).hexdigest()
        if incomplete:
            return fingerprint, "", "incomplete"
        return fingerprint, fingerprint, "complete"

    def _stored_closure(self, rel: str, imports: list) -> tuple:
        """Closure written on a record. Non-Lean files are not certified."""
        fingerprint, certificate, status = self._closure_report(imports)
        if not str(rel).lower().endswith(".lean"):
            return fingerprint, "", "incomplete"
        return fingerprint, certificate, status

    def _closure_digest(self, imports: list) -> str:
        """Invalidation fingerprint. Not a complete-closure certificate."""
        return self._closure_report(imports)[0]

    @staticmethod
    def _mismatch_reasons(known: Optional[dict], *, sha256, repo_revision,
                          package, pinned_toolchain, checked_toolchain,
                          imports, closure_digest, module=None,
                          root_id="", closure_status=None,
                          closure_certificate=None) -> list:
        """Resume-key components that differ from the current scan.
        Empty means the stored record may be skipped as current."""
        if not known:
            return ["corrupt_record"] if known is not None else ["unprocessed"]
        reasons = []
        for name, current in (
                ("sha256", sha256), ("repo_revision", repo_revision),
                ("package", package),
                ("pinned_toolchain", pinned_toolchain),
                ("checked_toolchain", checked_toolchain),
                ("imports", imports),
                ("import_closure_digest", closure_digest),
                ("closure_status", closure_status),
                ("closure_certificate", closure_certificate),
                ("module", module)):
            if current is not None and known.get(name, "" if name != "imports"
                                                else []) != current:
                reasons.append(name)
        if root_id and known.get("root_id", "") not in ("", root_id):
            reasons.append("root_id")
        if known.get("classification") not in _TERMINAL:
            reasons.append("classification:" + str(known.get("classification")))
        if known.get("stale", known.get("classification") not in _TERMINAL):
            reasons.append("stale")
        return reasons

    @staticmethod
    def _resume_key_matches(known: Optional[dict], *, sha256, repo_revision,
                            package, pinned_toolchain, checked_toolchain,
                            imports, closure_digest, module=None,
                            root_id="", closure_status=None,
                            closure_certificate=None) -> bool:
        """Skip only when every input to classification is unchanged."""
        return bool(known) and not Inventory._mismatch_reasons(
            known, sha256=sha256, repo_revision=repo_revision,
            package=package, pinned_toolchain=pinned_toolchain,
            checked_toolchain=checked_toolchain, imports=imports,
            closure_digest=closure_digest, module=module, root_id=root_id,
            closure_status=closure_status,
            closure_certificate=closure_certificate)

    @staticmethod
    def _was_current(known: Optional[dict], classification_col) -> bool:
        """Was this record exposed as current evidence before this scan?
        A terminal classification counts even if a stale flag was also
        set inconsistently; corrupt JSON counts by its column."""
        if known is None:
            return False
        if not known:
            return classification_col in _TERMINAL
        return known.get("classification") in _TERMINAL

    def scan(self, root: str, *, repo_revision="", package="",
             pinned_toolchain="", checked_toolchain="",
             module_root: str = "",
             batch: Optional[int] = None, expected: Optional[list] = None) -> dict:
        """One pass: complete discovery, unbounded immediate invalidation
        and deletion reconciliation, then at most ``batch`` records
        reprocessed (``batch=None``: all; ``batch=0``: none, but stale
        marking and deletion reconciliation still happen). Idempotent:
        records whose full resume key is unchanged are skipped. Returns
        per-scan stats: seen/processed/skipped/invalidated (records that
        stopped being current this scan)/missing (absent known or
        expected paths observed)/deleted (newly missing)/unsupported
        (processed this scan)/stale_pending == remaining_estimate
        (discovered records still awaiting reprocessing)/
        discovery_complete/root_id. Call again to resume after a batch
        limit; scans converge. Raises if discovery cannot complete."""
        if batch is not None and (isinstance(batch, bool)
                                  or not isinstance(batch, int)
                                  or batch < 0):
            raise ValueError("batch must be an int >= 0 or None")
        if not os.path.exists(root):
            raise FileNotFoundError(root)
        if not os.path.isdir(root):
            raise NotADirectoryError(root)
        scan_real, mod_real = module_root_pair(root, module_root)

        def module_at(rel: str) -> str:
            return module_of(os.path.relpath(
                os.path.join(scan_real, rel), mod_real))

        rid = root_id_of(root)
        stats = dict(seen=0, processed=0, skipped=0, invalidated=0,
                     missing=0, deleted=0, unsupported=0,
                     stale_pending=0, remaining_estimate=None,
                     discovery_complete=True, root_id=rid)
        toolchain_mismatch = bool(pinned_toolchain and checked_toolchain
                                  and pinned_toolchain != checked_toolchain)
        stats["seen"] = self._discover(root, module_root)

        def snapshot(rel, sha, blob, module, imports, closure, size,
                     classification, stale, reason, certificate, cstatus):
            if cstatus != "complete" and certificate:
                raise ValueError(
                    "incomplete closure cannot receive a "
                    "complete-closure certificate")
            if cstatus == "complete" and certificate != closure:
                raise ValueError(
                    "complete-closure certificate must equal its fingerprint")
            return SourceRecord(
                path=rel, repo_revision=repo_revision, git_blob=blob,
                sha256=sha, package=package, module=module,
                pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain, imports=imports,
                import_closure_digest=closure,
                closure_certificate=certificate, closure_status=cstatus,
                classification=classification,
                size=size, root_id=rid, stale=stale, stale_reason=reason)

        # Pass 2a: immediate invalidation sweep over the complete
        # snapshot. Every mismatched/new record is stored stale now;
        # batch does not apply here.
        self.conn.execute("DROP TABLE IF EXISTS temp.pending")
        self.conn.execute("""CREATE TEMP TABLE pending(
            path TEXT PRIMARY KEY, closure_digest TEXT)""")
        writes = 0
        rows = self.conn.execute(
            "SELECT path, sha256, git_blob, module, imports_json, size "
            "FROM discovery ORDER BY path")
        for rel, sha, blob, module, imports_json, size in rows:
            imports = json.loads(imports_json)
            closure, certificate, cstatus = self._stored_closure(rel, imports)
            known, col_class, backfill = self._known(rel)
            if known is None:
                self._store(snapshot(rel, sha, blob, module, imports,
                                     closure, size, "unscanned", True,
                                     "unprocessed", "", "incomplete"))
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                writes += 1
            else:
                reasons = self._mismatch_reasons(
                    known, sha256=sha, repo_revision=repo_revision,
                    package=package, pinned_toolchain=pinned_toolchain,
                    checked_toolchain=checked_toolchain, imports=imports,
                    closure_digest=closure, module=module, root_id=rid,
                    closure_status=cstatus,
                    closure_certificate=certificate)
                if not reasons:
                    stats["skipped"] += 1
                    if backfill:  # legacy record: fill root_id/stale fields
                        rec = _record_from_dict(known, rel)
                        rec.root_id = rid
                        self._store(rec)
                        writes += 1
                    continue
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
                self.conn.execute("INSERT INTO pending VALUES(?,?)",
                                  (rel, closure))
                if not known:  # corrupt record: no identity to retain
                    self._store(snapshot(rel, sha, blob, module, imports,
                                         closure, size, "unscanned", True,
                                         "corrupt_record", "", "incomplete"))
                else:
                    # Demote, retaining last-known identity/environment
                    # for derived-evidence invalidation downstream.
                    rec = _record_from_dict(known, rel)
                    substantive = [r for r in reasons
                                   if r != "stale"
                                   and not r.startswith("classification:")]
                    if substantive:
                        rec.stale_reason = ("resume_key_mismatch:"
                                            + ",".join(substantive))
                    elif known.get("classification") == "missing":
                        rec.stale_reason = "stale_pending:reappeared"
                    elif not rec.stale_reason:
                        rec.stale_reason = "stale_pending"
                    rec.classification = "unscanned"
                    rec.stale = True
                    rec.compile_status = "not_attempted"
                    rec.extraction_status = "not_attempted"
                    rec.closure_certificate = ""
                    rec.closure_status = "incomplete"
                    if not rec.root_id:
                        rec.root_id = rid
                    self._store(rec)
                writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Pass 2b: deletion reconciliation against the complete
        # snapshot, same root scope only. Absent previously known paths
        # become missing/stale; no explicit `expected` needed.
        self.conn.execute("DROP TABLE IF EXISTS temp.absent")
        self.conn.execute("CREATE TEMP TABLE absent(path TEXT PRIMARY KEY)")
        self.conn.execute(
            "INSERT INTO absent SELECT path FROM inventory_state "
            "WHERE path NOT IN (SELECT path FROM discovery)")
        for (rel,) in self.conn.execute(
                "SELECT path FROM absent ORDER BY path"):
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") not in ("", rid):
                continue  # another root's record: out of scope
            stats["missing"] += 1
            was_missing = (col_class == "missing" if not known
                           else known.get("classification") == "missing")
            if not was_missing:
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            if not known:  # corrupt record for a vanished path
                rec = SourceRecord(path=rel, module=module_at(rel),
                                   root_id=rid, classification="missing",
                                   stale=True, stale_reason="deleted")
            else:
                rec = _record_from_dict(known, rel)
                rec.classification = "missing"
                rec.stale = True
                rec.compile_status = "not_attempted"
                rec.extraction_status = "not_attempted"
                if not was_missing or not rec.stale_reason:
                    rec.stale_reason = "deleted"
                if not rec.root_id:
                    rec.root_id = rid
            self._store(rec)
            writes += 1
            if writes % 500 == 0:
                self.conn.commit()

        # Expected-but-absent paths not already reconciled above.
        for rel in dict.fromkeys(os.path.normpath(p)
                                 for p in (expected or [])):
            if self.conn.execute(
                    "SELECT 1 FROM discovery WHERE path=?", (rel,)).fetchone() \
                    or os.path.exists(os.path.join(root, rel)):
                continue
            known, col_class, _ = self._known(rel)
            if known and known.get("root_id", "") in ("", rid):
                continue  # absent known path: counted in pass 2b
            stats["missing"] += 1
            if known is not None and col_class != "missing":
                # Explicitly expected in this root but held under
                # another root's scope: it is missing here.
                stats["deleted"] += 1
                if self._was_current(known, col_class):
                    stats["invalidated"] += 1
            self._store(SourceRecord(
                path=rel, repo_revision=repo_revision, package=package,
                module=module_at(rel), pinned_toolchain=pinned_toolchain,
                checked_toolchain=checked_toolchain,
                classification="missing", root_id=rid, stale=True,
                stale_reason="expected_missing"))
        # Invalidation/reconciliation durable before bounded reprocessing.
        self.conn.commit()

        # Pass 3: bounded reprocessing of pending records only.
        pending_total = self.conn.execute(
            "SELECT COUNT(*) FROM pending").fetchone()[0]
        limit = "" if batch is None else f" LIMIT {int(batch)}"
        rows = self.conn.execute(
            "SELECT d.path, d.sha256, d.git_blob, d.module, "
            "d.imports_json, d.size, p.closure_digest FROM pending p "
            "JOIN discovery d ON d.path = p.path ORDER BY d.path" + limit)
        for rel, sha, blob, module, imports_json, size, _pending in rows:
            closure, certificate, cstatus = self._stored_closure(
                rel, json.loads(imports_json))
            rec = snapshot(rel, sha, blob, module, json.loads(imports_json),
                           closure, size, "ok", False, "",
                           certificate, cstatus)
            if not rel.endswith(".lean") or toolchain_mismatch:
                rec.classification = "unsupported"
                stats["unsupported"] += 1
            self._store(rec)
            stats["processed"] += 1
            if stats["processed"] % 500 == 0:
                self.conn.commit()
        stats["stale_pending"] = pending_total - stats["processed"]
        stats["remaining_estimate"] = stats["stale_pending"]
        self.conn.commit()
        return stats

    @staticmethod
    def _walk(root: str) -> Iterator[str]:
        def _raise(err):
            raise err
        for dirpath, dirnames, filenames in os.walk(root, onerror=_raise):
            dirnames.sort()
            for fn in sorted(filenames):
                yield os.path.relpath(os.path.join(dirpath, fn), root)

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.inventory")
    ap.add_argument("root"); ap.add_argument("--db", required=True)
    ap.add_argument("--batch", type=int, default=None)
    ap.add_argument("--revision", default=""); ap.add_argument("--package", default="")
    ap.add_argument("--module-root", default="",
                    help="Lean module root containing the scan root. "
                         "Default: the scan root. package is not a prefix.")
    ap.add_argument("--pinned-toolchain", default="")
    ap.add_argument("--checked-toolchain", default="")
    a = ap.parse_args(argv)
    inv = Inventory(a.db)
    stats = inv.scan(a.root, repo_revision=a.revision, package=a.package,
                     pinned_toolchain=a.pinned_toolchain,
                     checked_toolchain=a.checked_toolchain,
                     module_root=a.module_root, batch=a.batch)
    print(json.dumps({"stats": stats, "counts": inv.counts(),
                      "resolution": inv.resolution_counts()}, sort_keys=True))
    inv.close()
    return 0

if __name__ == "__main__":
    sys.exit(main())
