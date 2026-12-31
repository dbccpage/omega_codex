"""Build or update the master Lean inventory of fm/lean.

One pass, shard by shard. For each Lean file: hash the bytes; if the previous record has
the same hash, reuse its parsed imports (no re-parse); otherwise parse the header with
AlephIR's parser. Records stream to the shard file as they are made. Cross-shard
questions (duplicates, renames, the processing register) go through the disk-backed
scratch, so memory is bounded by one shard's previous records, not by the corpus.

Writes: ``_lean_tree.json`` (index), ``_lean_tree/<shard>.jsonl.gz`` (records),
``_lean_tree/_duplicates.jsonl.gz``, ``_lean_processing.json``, ``_lean_summary.json``.
Deterministic for an unchanged tree: the index, shards, duplicates and register are
byte-identical across runs; the summary's ``changes`` and ``run`` sections describe the
run itself and are excluded from that claim.
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass, field

from lean_estate.domain.collections import Catalog, CollectionRule
from lean_estate.domain.inventory import (
    RECORD_FIELDS,
    SCHEMA_PROCESSING,
    SCHEMA_SUMMARY,
    SCHEMA_TREE,
    SPLIT_DIRS,
    LeanFileRecord,
)
from lean_estate.domain.processing import (
    ALEPHIR_STATUS_MAP,
    DEFAULT_STATE,
    STATE_MEANING,
    ProcessingEntry,
    ProcessingRegister,
    ProcessingState,
)
from lean_estate.domain.values import UNKNOWN

TREE_FILE = "_lean_tree.json"
PROCESSING_FILE = "_lean_processing.json"
SUMMARY_FILE = "_lean_summary.json"
DUPLICATES_FILE = "_duplicates.jsonl.gz"
SAMPLE = 25
GENERATOR = "fm/code/lean_estate (python -m lean_estate inventory)"

CONVENTIONS = {
    "unknown": "The string \"unknown\": the fact may exist but was not established by this run or by any recorded source.",
    "null": "JSON null: known to be absent or not applicable (for example no Aleph address for a non-Aleph file).",
    "empty_list": "[] is known-empty (a file whose header imports nothing).",
    "imports": "Source-level header imports parsed by AlephIR module_identity.parse_import_facts. This is not Lean elaboration or kernel checking.",
    "module": "Derived from the path relative to module_root, the nearest Lake package root (or External/<repo>). Lake srcDir settings are not applied.",
    "history": "Per-file row of fm/lean/Math/history (refresh tool). source omega_codex means seeded on 2026-12-30 with origin not recorded.",
    "aleph": "Existing enumeration from fm/lean/Aleph/_aleph_tree.json; sha256_matches compares its recorded hash with these bytes.",
}


@dataclass
class _Tally:
    files: int = 0
    bytes: int = 0

    def add(self, size: int) -> None:
        self.files += 1
        self.bytes += size

    def to_json(self) -> dict:
        return {"files": self.files, "bytes": self.bytes}


@dataclass
class InventoryDeps:
    scanner: object
    parser: object
    store: object
    provenance: object
    scratch: object
    meter: object
    recount: object
    catalog: Catalog = field(default_factory=Catalog)
    root_rel: str = "fm/lean"
    max_parse_bytes: int = 8 * 1024 * 1024


def _module_root(relpath: str, roots: list[str]) -> str:
    best = ""
    for root in roots:
        if root and (relpath.startswith(root + "/")) and len(root) > len(best):
            best = root
    return best


class InventoryBuilder:
    def __init__(self, deps: InventoryDeps):
        self.d = deps
        self.roots = deps.provenance.package_roots()
        self.collections: dict[str, tuple[CollectionRule, _Tally]] = {}
        self.kinds: dict[str, _Tally] = {}
        self.stats = {"hashed": 0, "parsed": 0, "reused_parse": 0, "refused": 0, "with_anomalies": 0, "import_edges": 0}
        self.unknowns = {"module_root_is_inventory_root": 0, "upstream_revision": 0, "license": 0, "programme": 0}
        self.refused: list[LeanFileRecord] = []

    # --- one file -----------------------------------------------------------------
    def _parse(self, relpath: str, size: int, data: bytes, old: LeanFileRecord | None, sha: str):
        if old is not None and old.sha256 == sha and old.parsed:
            self.stats["reused_parse"] += 1
            return old.imports, old.import_parse_anomalies, None
        if size > self.d.max_parse_bytes:
            return UNKNOWN, UNKNOWN, {"code": "too_large_to_parse", "detail": f"{size} bytes > {self.d.max_parse_bytes}"}
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            return UNKNOWN, UNKNOWN, {"code": "not_utf8", "detail": str(exc)[:200]}
        imports, anomalies = self.d.parser.parse(text)
        self.stats["parsed"] += 1
        return imports, anomalies, None

    def _record(self, relpath: str, size: int, old: LeanFileRecord | None) -> LeanFileRecord:
        data = self.d.scanner.read_bytes(relpath)
        sha = hashlib.sha256(data).hexdigest()
        self.stats["hashed"] += 1
        imports, anomalies, refusal = self._parse(relpath, len(data), data, old, sha)
        module_root = _module_root(relpath, self.roots)
        inner = relpath[len(module_root) + 1:] if module_root else relpath
        name, rule = self.d.catalog.collection_of(relpath)
        history = self.d.provenance.history_for(relpath)
        aleph = self.d.provenance.aleph_entry(relpath)
        record = LeanFileRecord(
            path=relpath,
            module=self.d.parser.module_name(inner),
            module_root=module_root or ".",
            bytes=len(data),
            sha256=sha,
            collection=name,
            imports=imports,
            import_parse_anomalies=anomalies,
            import_refusal=refusal,
            history=None if history is None else {
                k: history.get(k) for k in ("source", "upstream_commit", "first_seen_date", "last_updated_date", "upstream_removed_date")
                if history.get(k) not in (None, "")
            },
            license_credits=self.d.provenance.license_credits(relpath),
            aleph=None if aleph is None else {
                "address": aleph.get("address"),
                "numeric_enumerated": aleph.get("numeric_enumerated"),
                "sha256_matches": aleph.get("sha256") == sha,
            },
        )
        self._tally(record, name, rule, history)
        return record

    def _tally(self, record: LeanFileRecord, name: str, rule: CollectionRule, history: dict | None) -> None:
        if name not in self.collections:
            self.collections[name] = (rule, _Tally())
        self.collections[name][1].add(record.bytes)
        self.kinds.setdefault(rule.kind, _Tally()).add(record.bytes)
        if record.module_root == ".":
            self.unknowns["module_root_is_inventory_root"] += 1
        if rule.upstream_revision == UNKNOWN and not (history and history.get("upstream_commit")):
            self.unknowns["upstream_revision"] += 1
        if rule.license == UNKNOWN and not record.license_credits:
            self.unknowns["license"] += 1
        if rule.programme == UNKNOWN:
            self.unknowns["programme"] += 1
        if record.import_refusal is not None:
            self.stats["refused"] += 1
            self.refused.append(record)
        elif isinstance(record.import_parse_anomalies, int) and record.import_parse_anomalies > 0:
            self.stats["with_anomalies"] += 1
        if isinstance(record.imports, list):
            self.stats["import_edges"] += len(record.imports)

    # --- shards -------------------------------------------------------------------
    def _shard_records(self, files, previous: dict):
        for relpath, size in files:
            record = self._record(relpath, size, previous.get(relpath))
            self.d.scratch.add_current(record)
            yield record

    def run(self) -> dict:
        d = self.d
        d.meter.start()
        previous_keys = set(d.store.previous_shard_keys())
        shard_meta = []
        for key, files in d.scanner.shards():
            previous = d.store.previous_shard(key)
            for path, rec in previous.items():
                d.scratch.add_previous(path, rec.sha256)
            meta = d.store.write_shard(key, self._shard_records(files, previous))
            previous_keys.discard(key)
            if meta["files"] == 0:
                d.store.remove_shard(key)
            else:
                shard_meta.append(meta)
        for key in sorted(previous_keys):
            for path, rec in d.store.previous_shard(key).items():
                d.scratch.add_previous(path, rec.sha256)
            d.store.remove_shard(key)
        d.scratch.finish_loading()
        return self._finish(sorted(shard_meta, key=lambda m: m["shard"]))

    # --- outputs ------------------------------------------------------------------
    def _duplicates(self):
        agg = {"groups": 0, "files_in_groups": 0, "redundant_bytes": 0, "cross_collection_groups": 0, "largest": []}

        def rows():
            for group in self.d.scratch.duplicate_groups():
                agg["groups"] += 1
                agg["files_in_groups"] += group["copies"]
                agg["redundant_bytes"] += group["redundant_bytes"]
                if len(group["collections"]) > 1:
                    agg["cross_collection_groups"] += 1
                if len(agg["largest"]) < SAMPLE:
                    agg["largest"].append({k: group[k] for k in ("sha256", "bytes", "copies", "collections", "paths")})
                yield group

        meta = self.d.store.write_lines(DUPLICATES_FILE, rows())
        agg["file"] = meta["file"]
        agg["sha256"] = meta["sha256"]
        return agg

    def _aleph_reuse(self) -> dict:
        prov = self.d.provenance
        matched = mismatched = missing = 0
        mismatched_sample = []
        missing_sample = []
        for path in prov.aleph_paths():
            row = self.d.scratch.record_of(path)
            if row is None:
                missing += 1
                if len(missing_sample) < SAMPLE:
                    missing_sample.append(path)
            elif row[1] == prov.aleph_entry(path).get("sha256"):
                matched += 1
            else:
                mismatched += 1
                if len(mismatched_sample) < SAMPLE:
                    mismatched_sample.append(path)
        identity = prov.aleph_tree_identity()
        return {
            "aleph_tree": identity,
            "preserved": "read only; _aleph_tree.json is not rewritten by this generator",
            "lean_entries_in_aleph_tree": identity.get("lean_entries", 0),
            "sha256_matches": matched,
            "sha256_differs": mismatched,
            "missing_on_disk": missing,
            "differs_sample": mismatched_sample,
            "missing_sample": missing_sample,
        }

    def _register(self) -> tuple[dict, dict]:
        d = self.d
        old = d.store.read_json(PROCESSING_FILE) or {}
        register = ProcessingRegister(
            entries={e["path"]: ProcessingEntry.from_json(e) for e in old.get("entries", [])},
            stale=list(old.get("stale", [])),
            batches=list(old.get("batches", [])),
        )

        def lookup(path):
            row = d.scratch.record_of(path)
            return None if row is None else row[1]

        moved = register.reconcile(None, lookup)
        for record in self.refused:
            if record.path not in register.entries:
                register.set(ProcessingEntry(
                    record.path, record.sha256, ProcessingState.UNPROCESSED,
                    f"import_refusal {record.import_refusal['code']}"))
        data = register_document(register, self.d.root_rel)
        return data, {"stale_moved_this_run": moved, "counts": register.counts(self._total_files())}

    def _total_files(self) -> int:
        return sum(t.files for _r, t in self.collections.values())

    def _finish(self, shard_meta: list[dict]) -> dict:
        d = self.d
        changes = d.scratch.changes(SAMPLE)
        duplicates = self._duplicates()
        aleph = self._aleph_reuse()
        register_doc, register_info = self._register()
        d.store.write_json(PROCESSING_FILE, register_doc)
        total_files = self._total_files()
        total_bytes = sum(t.bytes for _r, t in self.collections.values())
        licenses = d.provenance.external_licenses()
        d.catalog.licenses = licenses
        collections = []
        for name in sorted(self.collections):
            rule, tally = self.collections[name]
            desc = d.catalog.describe(name, rule)
            desc.update(tally.to_json())
            collections.append(desc)
        index = {
            "schema": SCHEMA_TREE,
            "root": d.root_rel,
            "generator": GENERATOR,
            "authority_effect": "None",
            "import_parser": f"AlephIR module_identity.parse_import_facts v{getattr(d.parser, 'version', UNKNOWN)}",
            "conventions": CONVENTIONS,
            "record_fields": list(RECORD_FIELDS),
            "split_dirs": list(SPLIT_DIRS),
            "package_roots": [r or "." for r in d.provenance.package_roots()],
            "counts": {"lean_files": total_files, "bytes": total_bytes, "shards": len(shard_meta), "collections": len(collections)},
            "collections": collections,
            "shards": shard_meta,
            "duplicates": {"file": duplicates["file"], "groups": duplicates["groups"], "sha256": duplicates["sha256"]},
            "aleph_tree": aleph["aleph_tree"],
        }
        d.store.write_json(TREE_FILE, index)
        physical_files, physical_bytes = d.recount()
        resources = d.meter.stop()
        skipped = d.scanner.skipped()
        summary = {
            "schema": SCHEMA_SUMMARY,
            "root": d.root_rel,
            "authority_effect": "None",
            "notes": [
                "Source-level inventory only. Nothing here is Lean elaboration or kernel checking.",
                "Deterministic sections: everything except changes and run.",
                "Unknown means not established; null means known absent (see _lean_tree.json conventions).",
            ],
            "counts": {
                "lean_files": total_files,
                "bytes": total_bytes,
                "shards": len(shard_meta),
                "by_kind": {k: v.to_json() for k, v in sorted(self.kinds.items())},
                "by_collection": [
                    {"collection": c["collection"], "kind": c["kind"], "files": c["files"], "bytes": c["bytes"]} for c in collections
                ],
            },
            "unknown_counts": dict(self.unknowns),
            "imports": {
                "parsed_or_reused": total_files - self.stats["refused"],
                "refused": self.stats["refused"],
                "files_with_parse_anomalies": self.stats["with_anomalies"],
                "import_edges": self.stats["import_edges"],
            },
            "reconciliation": {
                "method": "independent os.walk recount of .lean files, same exclusions, no symlinks",
                "physical_lean_files": physical_files,
                "physical_bytes": physical_bytes,
                "inventory_lean_files": total_files,
                "inventory_bytes": total_bytes,
                "match": physical_files == total_files and physical_bytes == total_bytes,
                "skipped": {
                    "excluded_dir_names": sorted(d.scanner.excluded),
                    "excluded_dirs": skipped["excluded_dirs"],
                    "symlinked_dirs": skipped["symlinked_dirs"],
                    "symlinked_files": skipped["symlinked_files"],
                    "non_lean_files": skipped["non_lean_files"],
                },
            },
            "duplicates": {k: duplicates[k] for k in ("file", "groups", "files_in_groups", "redundant_bytes", "cross_collection_groups", "largest")},
            "aleph": {k: v for k, v in aleph.items() if k != "aleph_tree"},
            "processing": register_info,
            "changes": {
                "previous_inventory_files": changes["previous_files"],
                "added": len(changes["added"]),
                "modified": len(changes["modified"]),
                "renamed": len(changes["renames"]),
                "deleted": len(changes["deleted"]),
                "unchanged": changes["unchanged"],
                "added_sample": changes["added"][:SAMPLE],
                "modified_sample": changes["modified"][:SAMPLE],
                "renamed_sample": changes["renames"][:SAMPLE],
                "deleted_sample": changes["deleted"][:SAMPLE],
            },
            "run": dict(resources, files_hashed=self.stats["hashed"], files_parsed=self.stats["parsed"],
                        parses_reused=self.stats["reused_parse"]),
        }
        d.store.write_json(SUMMARY_FILE, summary)
        d.scratch.close()
        return summary


def register_document(register: ProcessingRegister, root_rel: str) -> dict:
    return {
        "schema": SCHEMA_PROCESSING,
        "root": root_rel,
        "authority_effect": "None",
        "states": [{"state": s.value, "meaning": STATE_MEANING[s]} for s in ProcessingState],
        "alephir_status_map": {k: v.value for k, v in ALEPHIR_STATUS_MAP.items()},
        "default_state": {
            "state": DEFAULT_STATE.value,
            "applies_to": "every record in _lean_tree shards without an entry below",
        },
        "rules": [
            "An entry binds a state to (path, sha256). When the bytes change or the file goes, the entry moves to stale and the file falls back to the default state.",
            "Source indexing never implies KERNEL_CHECKED; only a Lean build or AlephIR export moves a file past BUILD_PENDING.",
            "AlephIR production statuses map through alephir_status_map; this register does not replace them.",
            "No state here deletes a file. RETIRED is set only after the owner removes a file.",
        ],
        "batches": sorted(register.batches, key=lambda b: b.get("id", "")),
        "entries": [register.entries[p].to_json() for p in sorted(register.entries)],
        "stale": register.stale,
    }
