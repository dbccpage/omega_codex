"""Select a first digestion batch from one imported collection and write its manifest.

Reads the inventory shards (streamed into the disk scratch), takes the Lean files under
the chosen prefixes, resolves their internal dependency closure, lists exact duplicates,
and scans the corpus once for declaration statements textually identical to the batch's.
No Lean build and no AlephIR export is run; the manifest says which checks that leaves owed.
"""
from __future__ import annotations

import hashlib
import re
from collections import Counter
from pathlib import PureWindowsPath

from lean_estate.domain.batch import (
    BATCH_MAX,
    BATCH_MIN,
    SCHEMA_BATCH,
    declarations,
    dependency_closure,
    distinctive_name,
)
from lean_estate.domain.collections import EXTERNAL
from lean_estate.domain.processing import (
    ProcessingEntry,
    ProcessingRegister,
    ProcessingState,
)
from lean_estate.domain.values import Ok, Refusal
from lean_estate.use_cases.build_inventory import (
    PROCESSING_FILE,
    TREE_FILE,
    register_document,
)

BATCH_DIR = "_lean_batches"
SAMPLE = 20


def _load(store, scratch) -> None:
    for shard in store.previous_shard_keys():
        for record in store.iter_records(shard):
            scratch.add_current(record)
    scratch.finish_loading()


def select_batch(deps, batch_id: str, prefixes: list[str], scan_statements: bool = True):
    try:
        return _select_batch(deps, batch_id, prefixes, scan_statements)
    finally:
        deps.scratch.close()


def _select_batch(deps, batch_id: str, prefixes: list[str], scan_statements: bool):
    if (not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", batch_id)
            or PureWindowsPath(f"{batch_id}.json").is_reserved()):
        return Refusal("batch_id", "use a portable filename made of letters, digits, hyphens and underscores")
    store, scratch, scanner = deps.store, deps.scratch, deps.scanner
    tree = store.read_json(TREE_FILE)
    if tree is None:
        return Refusal("no_inventory", "run the inventory first")
    _load(store, scratch)
    catalog = deps.catalog
    rows = [row for prefix in prefixes for row in scratch.paths_with_prefix(prefix.rstrip("/") + "/")]
    seeds = sorted({row[0] for row in rows})
    if not BATCH_MIN <= len(seeds) <= BATCH_MAX:
        return Refusal("batch_size", f"{len(seeds)} files under {prefixes}; need {BATCH_MIN} to {BATCH_MAX}")
    collections = [catalog.collection_of(path) for path in seeds]
    if any(rule.kind != EXTERNAL for _, rule in collections):
        return Refusal("not_imported", "every batch file must belong to an external collection")
    collection, rule = collections[0]
    if any(name != collection for name, _ in collections):
        return Refusal("mixed_collections", "select files from one external collection")

    edges: dict[str, list[str]] = {}

    def direct(path):
        root = scratch.record_of(path)[4]
        internal, external, ambiguous = [], [], []
        for module in scratch.imports_of(path):
            found = scratch.resolve(module, root)
            if len(found) == 1:
                internal.append(found[0])
            elif found:
                ambiguous.append(module)
            else:
                external.append(module)
        edges[path] = sorted(internal)
        return internal, external, ambiguous

    closure, external, ambiguous = dependency_closure(seeds, direct)

    def describe(path):
        _p, sha, size, module, _root, collection = scratch.record_of(path)
        return {"path": path, "module": module, "sha256": sha, "bytes": size, "collection": collection,
                "imports_internal": edges.get(path, []), "direct_importers": scratch.importers_of(module)}

    files = [describe(p) for p in seeds]
    dependencies = [describe(p) for p in closure]
    wanted: dict[str, list[tuple]] = {}
    named: dict[str, list[str]] = {}
    kinds: Counter = Counter()
    in_batch = set(seeds)
    for item in files + dependencies:
        path = item["path"]
        try:
            data = scanner.read_bytes(path)
        except FileNotFoundError:
            return Refusal("stale_inventory", f"{path} is missing; rerun the inventory")
        if hashlib.sha256(data).hexdigest() != item["sha256"]:
            return Refusal("stale_inventory", f"{path} changed; rerun the inventory")
        if path not in in_batch:
            continue
        for kind, name, fingerprint in declarations(data.decode("utf-8", "replace")):
            kinds[kind] += 1
            if kind in {"theorem", "lemma"} and distinctive_name(name):
                named.setdefault(name, []).append(path)
            if fingerprint:
                wanted.setdefault(fingerprint, []).append((path, name))

    chosen = {f["sha256"]: f["path"] for f in files}
    exact = []
    for group in scratch.duplicate_groups():
        if group["sha256"] in chosen:
            exact.append({"sha256": group["sha256"], "paths": group["paths"], "collections": group["collections"]})

    candidates: dict[str, list[dict]] = {}
    same_name: dict[str, list[str]] = {}
    overlap: Counter = Counter()
    scanned = 0
    if scan_statements:
        for _shard, shard_files in scanner.shards():
            for path, size in shard_files:
                if size > deps.max_parse_bytes:
                    continue
                data = scanner.read_bytes(path)
                scanned += 1
                if b"theorem" not in data and b"lemma" not in data:
                    continue
                for kind, name, fingerprint in declarations(data.decode("utf-8", "replace")):
                    if kind in {"theorem", "lemma"} and name in named and path not in in_batch:
                        same_name.setdefault(name, []).append(path)
                        overlap[catalog.collection_of(path)[0]] += 1
                        continue
                    if fingerprint not in wanted:
                        continue
                    if path in in_batch and (path, name) in wanted[fingerprint]:
                        continue
                    candidates.setdefault(fingerprint, []).append({"path": path, "name": name})
                    overlap[catalog.collection_of(path)[0]] += 1

    relationship = [
        {
            "statement_sha256": key,
            "batch": [{"path": p, "name": n} for p, n in sorted(wanted[key])],
            "elsewhere_count": len(found),
            "elsewhere": sorted(found, key=lambda m: (m["path"], m["name"]))[:SAMPLE],
        }
        for key, found in sorted(candidates.items())
    ]
    name_candidates = [
        {"name": name, "batch": sorted(set(named[name])), "elsewhere_count": len(found),
         "elsewhere": sorted(set(found))[:SAMPLE]}
        for name, found in sorted(same_name.items())
    ]
    manifest = {
        "schema": SCHEMA_BATCH,
        "batch_id": batch_id,
        "authority_effect": "None",
        "purpose": "first digestion experiment on imported algebra; external mathematics, acquire only",
        "prefixes": prefixes,
        "provenance": {
            "collection": collection,
            "upstream_url": rule.upstream_url,
            "license": rule.license,
            "upstream_revisions": sorted({
                (deps.provenance.history_for(p) or {}).get("upstream_commit") or "unknown" for p in seeds}),
            "evidence": list(rule.evidence),
        },
        "counts": {
            "batch_files": len(files),
            "dependency_files": len(dependencies),
            "external_modules": len(external),
            "ambiguous_modules": len(ambiguous),
            "declarations_by_source_scan": dict(sorted(kinds.items())),
            "exact_duplicate_files": len(exact),
            "statement_text_candidates": len(relationship),
            "same_name_candidates": len(name_candidates),
            "corpus_files_scanned": scanned,
        },
        "checks": {
            "exact_duplicate_files": "DONE (SHA-256)",
            "potentially_equivalent_declarations": "SOURCE_TEXT_CANDIDATES_ONLY; AlephIR export and normal forms need a Lean build",
            "relationship_verification": "OWED (Lean)",
            "lean_build": "OWED (Math package, Lean 4.34.1 with Mathlib)",
        },
        "files": files,
        "dependency_closure": dependencies,
        "external_modules": external,
        "ambiguous_modules": ambiguous,
        "exact_duplicates": exact,
        "statement_candidates": relationship,
        "name_candidates": name_candidates,
        "overlap_by_collection": dict(sorted(overlap.items())),
        "retirement_candidates": [],
    }
    (store.root / BATCH_DIR).mkdir(exist_ok=True)
    store.write_json(f"{BATCH_DIR}/{batch_id}.json", manifest)

    old = store.read_json(PROCESSING_FILE) or {}
    register = ProcessingRegister(
        entries={e["path"]: ProcessingEntry.from_json(e) for e in old.get("entries", [])},
        stale=list(old.get("stale", [])),
        batches=[b for b in old.get("batches", []) if b.get("id") != batch_id],
    )
    register.batches.append({"id": batch_id, "manifest": f"{deps.root_rel}/{BATCH_DIR}/{batch_id}.json",
                             "files": len(files)})
    for item in files + dependencies:
        current = register.entries.get(item["path"])
        if current is None:
            register.set(ProcessingEntry(item["path"], item["sha256"], ProcessingState.BUILD_PENDING,
                                         "selected for digestion batch", batch_id))
    store.write_json(PROCESSING_FILE, register_document(register, deps.root_rel))
    return Ok(manifest)
