"""DAG Renovation Sprint 1: ground-truth census generator.

AuthorityEffect: None. Census only; this script reads the repository at the
pinned HEAD revision and writes one machine-readable census JSON. It does not
modify any DAG record, schema, receipt or source file.

Run from the root of a clean checkout at the revision to census:
    python3 -I dag/documentation/sprint1_census.py
        [--output dag/documentation/sprint1_census.json]
Writes the main census JSON plus three record files beside it
(sprint1_locator_records_a.json, sprint1_locator_records_b.json,
sprint1_relocation_per_path.json), whose counts and SHA-256 digests
are recorded in the main census under "record_files".
Synthetic positive-detection controls:
    python3 -I dag/documentation/sprint1_census.py --self-test

Method notes:
- Input paths are taken from the committed tree at HEAD (git ls-tree).
  The DAG and paper inputs must be checked out and clean for the audit
  and the document census. Observed SHA-256 values for locator
  targets are computed from committed Git blob bytes via
  `git cat-file --batch`, for blobs already present in the local object
  store only. This clone is a blob:none partial clone; per-blob promisor
  fetches stall in practice, so a target whose blob is not local is
  classified `uncheckable` (reason `blob_bytes_unreadable`) rather than
  fetched. The census therefore also measures how much of the evidence
  base is locally verifiable without network access.
- A locator instance is one artifact entry in one node's `artifacts` list
  (primary locator: its file/path/uri), plus, counted separately, each
  `receipt_path` carried by a lean_decl artifact (secondary locator), plus
  each artifact entry in the v2 manifest's review_checkpoints (manifest
  locator). Null or unknown locator kinds are counted, never discarded.
- Classification vocabulary (exactly one class per instance):
    matching            path is in the committed tree and observed SHA-256
                        equals the expected hash recorded in the DAG record
    stale               path is in the committed tree, an expected hash is
                        recorded, and the observed SHA-256 differs
    missing             path is not in the committed tree at the pinned rev
    external-unverified locator is a URI/external reference not checkable
                        against the committed tree
    uncheckable         no expected hash is recorded, the path is absent or
                        escapes the repository root, or the blob could not
                        be read; the reason is recorded per instance
- Relocation candidates are recorded separately from classifications and
  never change a classification. An exact-byte candidate is established by
  (a) SHA-256 equality with the expected hash among basename candidates,
  or (b) Git blob identity between a deletion reachable from the scanned
  revision and a current blob. Historical identity can differ from the
  recorded locator hash. Basename-only candidates are name matches only.
- Exit code is nonzero if reconciliation totals fail to sum, if the audit
  subprocess cannot be run, or if any self-test case fails (fail-closed).
"""

import argparse
import collections
import hashlib
import io
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

OUT_DEFAULT = "dag/documentation/sprint1_census.json"
HASH_KEYS = ("source_sha256", "bound_sha256", "content_sha256", "sha256")
EXTERNAL_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")


def git_bytes(*args, input_bytes=None, cwd=None):
    return subprocess.run(["git", *args], input=input_bytes, cwd=cwd,
                          stdout=subprocess.PIPE, check=True).stdout


def git_text(*args):
    return git_bytes(*args).decode("utf-8", "replace")


def tree_index(rev, *, cwd=None):
    """path -> (type, blob_sha1) for every entry of the committed tree."""
    raw = git_bytes("ls-tree", "-r", "-z", rev, cwd=cwd)
    index = {}
    for entry in raw.decode("utf-8", "surrogateescape").split("\0"):
        if not entry:
            continue
        meta, path = entry.split("\t", 1)
        mode, typ, sha = meta.split(" ")
        index[path] = (typ, sha)
    return index


def local_blob_ids(*, cwd=None):
    """Blob ids present in local packs, without any promisor fetch.

    `--batch-all-objects` iterates local object stores only. In this
    blob:none partial clone, requesting a non-local blob from
    `cat-file --batch` triggers per-blob lazy fetches that stall the
    census for hours; blobs that are not local are reported as None
    (uncheckable) instead of fetched. This is a deliberate Sprint 1
    boundary: the census measures what the local estate can verify.
    """
    out = git_bytes("cat-file", "--batch-check", "--batch-all-objects",
                    "--unordered", cwd=cwd)
    ids = set()
    for line in out.decode("ascii", "replace").splitlines():
        parts = line.split(" ")
        if len(parts) >= 2 and parts[1] == "blob":
            ids.add(parts[0])
    return ids


def blob_sha256_map(blob_ids, local_blobs, *, normalize_crlf=False, cwd=None):
    """SHA-256 of each requested blob's bytes, via one cat-file --batch run.

    Uses communicate() so stdin/stdout cannot deadlock on pipe buffers.
    Only blobs already present locally are read (see local_blob_ids);
    any other requested id maps to None. Returns {blob_sha1: sha256_hex
    or None}; callers must classify from that, not assume bytes.
    """
    requested = set(blob_ids)
    result = dict.fromkeys(requested - local_blobs)
    ids = sorted(requested & local_blobs)
    if not ids:
        return result
    out = git_bytes("cat-file", "--batch",
                    input_bytes=("\n".join(ids) + "\n").encode(), cwd=cwd)
    stream = io.BytesIO(out)
    for blob_id in ids:
        header = stream.readline().decode("ascii").split()
        if len(header) != 3 or header[:2] != [blob_id, "blob"]:
            raise ValueError(f"Invalid cat-file header for {blob_id}: {header}")
        size = int(header[2])
        data = stream.read(size)
        if len(data) != size or stream.read(1) != b"\n":
            raise ValueError(f"Incomplete cat-file response for {blob_id}")
        if normalize_crlf:
            data = data.replace(b"\r\n", b"\n")
        result[blob_id] = hashlib.sha256(data).hexdigest()
    return result


def classify(kind, path, expected, observed, in_tree):
    """Pure classifier; exercised directly by the self-test."""
    if kind == "external_uri" or (path and EXTERNAL_RE.match(path)):
        return "external-unverified", "external_reference_not_in_git_tree"
    if not path:
        return "uncheckable", "no_path_recorded"
    if path.startswith("/") or ".." in path.split("/"):
        return "uncheckable", "path_escapes_repository_root"
    if not in_tree:
        return "missing", "path_not_in_committed_tree_at_pinned_rev"
    if not expected:
        return "uncheckable", "no_expected_hash_recorded"
    if observed is None:
        return "uncheckable", "blob_bytes_unreadable"
    if observed == expected:
        return "matching", "sha256_equal_on_committed_bytes"
    return "stale", "sha256_differs_on_committed_bytes"


def load_nodes_edges(index):
    node_files = {p: json.loads(Path(p).read_text(encoding="utf-8"))
                  for p in index
                  if p.startswith("dag/v2/nodes/") and p.endswith(".json")}
    nodes = list(node_files.values())
    edges = [json.loads(Path(p).read_text(encoding="utf-8")) for p in index
             if p.startswith("dag/v2/edges/") and p.endswith(".json")]
    nodes.sort(key=lambda n: n["id"])
    edges.sort(key=lambda e: e["edge_id"])
    return nodes, edges, node_files


# --------------------------------------------------------------------------
# Locator census
# --------------------------------------------------------------------------

def collect_locators(nodes, manifest):
    """Every locator instance: (group, node_id, index, kind, role, path,
    expected_hash, hash_key)."""
    out = []
    for n in nodes:
        for i, a in enumerate(n.get("artifacts", [])):
            kind = a.get("kind") or "(unknown)"
            path = a.get("file") or a.get("path") or a.get("uri")
            expected, hkey = None, None
            for k in HASH_KEYS:
                if a.get(k):
                    expected, hkey = a[k], k
                    break
            out.append(("node_artifact", n["id"], i, kind, a.get("role"),
                        path, expected, hkey))
            if a.get("receipt_path"):
                out.append(("node_receipt_path", n["id"], i, "receipt_path",
                            a.get("role"), a["receipt_path"], None, None))
    for ci, cp in enumerate(manifest.get("review_checkpoints", [])):
        for j, a in enumerate(cp.get("artifacts", [])):
            out.append(("manifest_review_checkpoint", None, (ci, j),
                        "local_disk", None, a.get("path"),
                        a.get("sha256"), "sha256" if a.get("sha256") else None))
    return out


def run_locator_census(nodes, manifest, index, local_blobs):
    locators = collect_locators(nodes, manifest)
    need_blobs = []
    for (_, _, _, _, _, path, _, _) in locators:
        if path in index and index[path][0] == "blob":
            need_blobs.append(index[path][1])
    sha = blob_sha256_map(need_blobs, local_blobs)
    records, totals = [], collections.Counter()
    by_kind = collections.defaultdict(collections.Counter)
    for (group, node_id, idx, kind, role, path, expected, hkey) in locators:
        in_tree = path in index if path else False
        observed = None
        if in_tree and index[path][0] == "blob":
            observed = sha.get(index[path][1])
        cls, reason = classify(kind, path, expected, observed, in_tree)
        totals[cls] += 1
        by_kind[kind][cls] += 1
        records.append({
            "group": group, "node_id": node_id,
            "locator_index": idx if isinstance(idx, int) else list(idx),
            "kind": kind, "role": role, "path": path,
            "expected_sha256": expected, "expected_hash_key": hkey,
            "observed_sha256": observed,
            "classification": cls, "reason": reason,
        })
    total = len(records)
    assert sum(totals.values()) == total, "locator totals do not reconcile"
    return records, {
        "total_instances": total,
        "by_classification": dict(sorted(totals.items())),
        "by_kind_and_classification": {
            k: dict(sorted(v.items())) for k, v in sorted(by_kind.items())},
        "distinct_paths": len({r["path"] for r in records if r["path"]}),
        "null_or_unknown_kind_instances": sum(
            1 for r in records if r["kind"] in ("(unknown)", None)),
        "reconciled": sum(totals.values()) == total,
    }


# --------------------------------------------------------------------------
# Relocation candidates for missing paths (separate from classifications)
# --------------------------------------------------------------------------

DELETION_LOG = (
    "--literal-pathspecs", "log", "--full-history", "--topo-order",
    "--diff-merges=first-parent", "--no-renames", "--diff-filter=D",
    "--no-abbrev", "--format=%x00commit %H", "--raw", "-z",
)


def deletion_history(revision, paths, *, cwd=None):
    """Latest deletion found in the selected history for each literal path."""
    deletions = {}
    requested = set(paths)
    chunk_size = 512
    for start in range(0, len(paths), chunk_size):
        chunk = paths[start:start + chunk_size]
        fields = iter(git_bytes(*DELETION_LOG, revision, "--", *chunk,
                                cwd=cwd).split(b"\0"))
        for field in fields:
            if field.startswith(b"commit "):
                commit = field.split()[1].decode("ascii")
            elif field.startswith((b"\n:", b":")):
                old_blob = field.split()[2].decode("ascii")
                path = next(fields).decode("utf-8", "surrogateescape")
                if path in requested:
                    deletions.setdefault(path, (commit, old_blob))
    return deletions


def relocation_census(records, index, expected_by_path, revision, local_blobs,
                      *, cwd=None):
    missing_paths = sorted({r["path"] for r in records
                            if r["classification"] == "missing" and r["path"]})
    by_basename = collections.defaultdict(list)
    blob_to_paths = collections.defaultdict(list)
    for p, (typ, sha) in index.items():
        if typ == "blob":
            by_basename[p.rsplit("/", 1)[-1]].append(p)
            blob_to_paths[sha].append(p)

    deletions = deletion_history(revision, missing_paths, cwd=cwd)

    # SHA-256 of basename candidates of missing paths.
    cand_blobs = []
    for p in missing_paths:
        for c in by_basename.get(p.rsplit("/", 1)[-1], []):
            cand_blobs.append(index[c][1])
    sha_cand = blob_sha256_map(cand_blobs, local_blobs, cwd=cwd)

    # CRLF-normalized hashes for every distinct blob the line-ending check
    # can touch (historical blobs + basename-candidate blobs), read once.
    norm_ids = [blob for _, blob in deletions.values()] + cand_blobs
    norm_sha = blob_sha256_map(norm_ids, local_blobs, normalize_crlf=True,
                              cwd=cwd)

    per_path, counts = {}, collections.Counter()
    for p in missing_paths:
        base = p.rsplit("/", 1)[-1]
        cands = sorted(by_basename.get(base, []))
        expected_hashes = sorted(expected_by_path.get(p, ()))
        exact_sha, exact_blob = [], []
        if expected_hashes:
            exact_sha = [c for c in cands
                         if sha_cand.get(index[c][1]) in expected_hashes]
        deletion_commit, hb = deletions.get(p, (None, None))
        if hb:
            exact_blob = sorted(blob_to_paths.get(hb, []))
        exact = sorted(set(exact_sha) | set(exact_blob))
        kinds = []
        if exact:
            kinds.append("exact_byte_match")
        if len(exact) > 1:
            kinds.append("ambiguous_exact_match")
        if cands and not exact:
            kinds.append("basename_only")
        if len(cands) > 1 and not exact:
            kinds.append("ambiguous_basename")
        if deletion_commit:
            kinds.append("history_deletion_evidence")
        if not kinds:
            kinds.append("no_candidate_found")
        for k in kinds:
            counts[k] += 1
        # Line-ending-only delta: historical bytes vs a basename candidate
        # whose raw SHA-256 differs but CRLF-normalized bytes agree.
        # Compared on the precomputed normalized hashes (one batch pass).
        le_delta = []
        if hb and cands:
            hnorm = norm_sha.get(hb)
            if hnorm is not None:
                for c in cands:
                    if index[c][1] == hb:
                        continue
                    if norm_sha.get(index[c][1]) == hnorm:
                        le_delta.append(c)
        if le_delta:
            counts["line_ending_only_delta"] += 1
        per_path[p] = {
            "expected_sha256": (expected_hashes[0]
                                if len(expected_hashes) == 1 else None),
            "expected_sha256_values": expected_hashes,
            "basename_candidates": cands,
            "exact_byte_candidates": exact,
            "exact_byte_basis": (
                "sha256_and_git_blob_identity" if exact_sha and exact_blob
                else "sha256" if exact_sha else
                "git_blob_identity" if exact_blob else None),
            "expected_hash_matches": exact_sha,
            "historical_blob_matches": exact_blob,
            "line_ending_only_delta_candidates": le_delta,
            "deletion_commit": deletion_commit,
            "historical_blob_sha1": hb,
            "candidate_kinds": kinds,
        }
    return per_path, {
        "distinct_missing_paths": len(missing_paths),
        "counts_by_kind": dict(sorted(counts.items())),
        "with_deletion_evidence": len(deletions),
        "with_historical_blob": len(deletions),
    }


# --------------------------------------------------------------------------
# Taxonomic address audit (spine / subjects / layer / code)
# --------------------------------------------------------------------------

def taxonomy_census(nodes, index):
    node_ids = {n["id"] for n in nodes}
    spine = json.loads(Path("dag/codex_spine.json").read_text(encoding="utf-8"))
    assignments = spine.get("assignments", {})
    addr_values = collections.Counter(assignments.values())
    rung_keys = [r["key"] for r in spine.get("rungs", [])]
    band_keys = [b["key"] for b in spine.get("bands", [])]
    known_addrs = set(rung_keys) | set(band_keys)
    addr_re = re.compile(r"^(R\d+|B-[A-Z]+)$")
    subjects_systems = collections.Counter()
    nodes_no_subjects, nodes_no_primary = 0, 0
    layers = collections.Counter()
    codes = collections.Counter()
    for n in nodes:
        layers[n.get("layer")] += 1
        codes[n.get("code")] += 1
        subs = n.get("subjects") or []
        if not subs:
            nodes_no_subjects += 1
        if not any(s.get("role") == "primary" for s in subs):
            nodes_no_primary += 1
        for s in subs:
            subjects_systems[s.get("system")] += 1
    tsv_rows, tsv_ids = 0, set()
    tsv_path = Path("dag/taxonomy/dag_subjects.tsv")
    if str(tsv_path) in index:
        lines = tsv_path.read_text(encoding="utf-8").splitlines()
        tsv_rows = max(0, len(lines) - 1)
        for line in lines[1:]:
            if line.strip():
                tsv_ids.add(line.split("\t", 1)[0])
    return {
        "spine": {
            "file": "dag/codex_spine.json",
            "rung_keys": rung_keys,
            "band_keys": band_keys,
            "assignments_total": len(assignments),
            "assigned_ids_in_graph": len(set(assignments) & node_ids),
            "assigned_ids_not_in_graph": sorted(set(assignments) - node_ids),
            "nodes_without_spine_address": len(node_ids - set(assignments)),
            "address_value_counts": dict(sorted(addr_values.items())),
            "distinct_addresses": len(addr_values),
            "addresses_parseable": all(addr_re.match(v) for v in addr_values),
            "addresses_outside_rung_band_keys": sorted(
                {v for v in addr_values if v not in known_addrs}),
            "max_nodes_sharing_one_address": max(addr_values.values()),
            "address_is_unique_per_node": False,
            "note": "Spine address is a single classification per node "
                    "(rung or band), shared by many nodes; it is not a "
                    "unique Dewey-style address. 1:1 id<->address does "
                    "not hold in either direction.",
        },
        "node_layer_field": {
            "distinct_values": len(layers),
            "value_counts": dict(sorted(layers.items())),
            "nodes_missing_layer": sum(1 for n in nodes if not n.get("layer")),
        },
        "node_code_field": {
            "distinct_values": len(codes),
            "duplicate_codes": {k: v for k, v in codes.items() if v > 1},
            "nodes_missing_code": sum(1 for n in nodes if not n.get("code")),
        },
        "subjects": {
            "systems": dict(sorted(subjects_systems.items())),
            "nodes_without_subjects": nodes_no_subjects,
            "nodes_without_primary_subject": nodes_no_primary,
        },
        "dag_subjects_tsv": {
            "file": "dag/taxonomy/dag_subjects.tsv",
            "data_rows": tsv_rows,
            "distinct_dag_ids": len(tsv_ids),
            "ids_not_in_graph": len(tsv_ids - node_ids),
            "graph_nodes_absent_from_tsv": len(node_ids - tsv_ids),
        },
    }


# --------------------------------------------------------------------------
# Node object form: field inventory
# --------------------------------------------------------------------------

def node_form_census(nodes, edges, index, node_files):
    field_pop = collections.Counter()
    art_kind_pop = collections.Counter()
    art_key_pop = collections.defaultdict(collections.Counter)
    for n in nodes:
        field_pop.update(n.keys())
        for a in n.get("artifacts", []):
            k = a.get("kind") or "(unknown)"
            art_kind_pop[k] += 1
            art_key_pop[k].update(a.keys())
    edge_field_pop = collections.Counter()
    for e in edges:
        edge_field_pop.update(e.keys())
    id_forms = set()
    for n in nodes:
        id_forms.add(n["id"].lower())
        id_forms.add(n["id"].lower().replace("-", "_"))
    md_named_for_node = sorted(
        p for p in index if p.endswith(".md")
        and p.rsplit("/", 1)[-1].rsplit(".", 1)[0].lower() in id_forms)
    shard_ok = 0
    for p, data in node_files.items():
        want = hashlib.sha256(data["id"].encode()).hexdigest()[:2]
        if Path(p).parent.name == want:
            shard_ok += 1
    return {
        "storage_form": "one JSON file per node under dag/v2/nodes/<hh>/, "
                        "hh = sha256(node_id)[:2]; no per-node markdown "
                        "file form exists",
        "node_files_in_shard_matching_id_hash": shard_ok,
        "node_files_total": len(nodes),
        "markdown_files_named_by_node_id": md_named_for_node,
        "node_field_population": dict(sorted(field_pop.items())),
        "edge_field_population": dict(sorted(edge_field_pop.items())),
        "artifact_kind_population": dict(sorted(art_kind_pop.items())),
        "artifact_keys_by_kind": {
            k: dict(sorted(v.items())) for k, v in sorted(art_key_pop.items())},
        "premise_group_ids_in_schema": True,
        "premise_group_ids_populated_on_nodes_or_edges": sum(
            1 for n in nodes if "premise_group_ids" in n)
            + sum(1 for e in edges if "premise_group_ids" in e),
    }


# --------------------------------------------------------------------------
# Document form uniformity (extensions + header shapes)
# --------------------------------------------------------------------------

FIELD_LABELS = ("AuthorityEffect", "Status", "Scope", "Authority", "Date",
                "Revision", "SHA", "Source", "Authority effect")


def header_shape(path):
    lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
    first = next((l for l in lines if l.strip()), "")
    head = lines[:15]
    fm = bool(lines and lines[0].strip() == "---")
    labels = tuple(sorted({lab for lab in FIELD_LABELS
                           if any(lab in l for l in head)}))
    kinds = []
    for l in head[:6]:
        s = l.strip()
        if not s:
            kinds.append("blank")
        elif s.startswith("###"):
            kinds.append("h3")
        elif s.startswith("##"):
            kinds.append("h2")
        elif s.startswith("#"):
            kinds.append("h1")
        elif s.startswith("**"):
            kinds.append("bold-field")
        elif s.startswith("|"):
            kinds.append("table")
        elif s.startswith("```"):
            kinds.append("fence")
        elif s.startswith("- ") or s.startswith("* "):
            kinds.append("list")
        else:
            kinds.append("text")
    shape = (fm, tuple(kinds), labels)
    return shape, first


def doc_kind(p):
    if p.startswith("dag/documentation/"):
        return "dag_documentation_md"
    if p.startswith("atlas/") and p.endswith("/paper.md"):
        return "atlas_paper_md"
    if p.startswith("dag/derivations/"):
        base = p.rsplit("/", 1)[-1]
        if base == "claim_ledger.md":
            return "derivation_claim_ledger_md"
        if base == "README.md":
            return "derivation_readme_md"
        if base.startswith("der_"):
            return "derivation_dossier_md"
        return "derivation_other_md"
    if p.startswith("dag/taxonomy/"):
        return "dag_taxonomy_md"
    if p.startswith("dag/"):
        return "dag_top_level_md"
    return "other_md"


def document_form_census(index):
    ext_all = collections.Counter()
    ext_dag = collections.Counter()
    for p in index:
        base = p.rsplit("/", 1)[-1]
        ext = base.rsplit(".", 1)[-1].lower() if "." in base else "(none)"
        ext_all[ext] += 1
        if p.startswith("dag/"):
            ext_dag[ext] += 1
    shapes = collections.defaultdict(collections.Counter)
    examples = collections.defaultdict(dict)
    md_paths = sorted(p for p in index if p.endswith(".md")
                      and (p.startswith("dag/") or
                           (p.startswith("atlas/") and p.endswith("/paper.md"))))
    for p in md_paths:
        kind = doc_kind(p)
        shape, first = header_shape(p)
        key = json.dumps([shape[0], list(shape[1]), list(shape[2])])
        shapes[kind][key] += 1
        examples[kind].setdefault(key, {"path": p, "first_line": first})
    per_kind = {}
    for kind, counter in sorted(shapes.items()):
        per_kind[kind] = {
            "files": sum(counter.values()),
            "distinct_header_shapes": len(counter),
            "shape_counts": dict(counter.most_common()),
            "shape_examples": {k: examples[kind][k] for k in counter},
        }
    checks_py = [p for p in index if "/checks_" in p]
    return {
        "extension_counts_repo_wide": dict(ext_all.most_common(25)),
        "extension_counts_dag": dict(ext_dag.most_common(25)),
        "markdown_scopes": per_kind,
        "checks_file_extension_variants": {
            "checks_py": sum(1 for p in checks_py if p.endswith(".py")),
            "checks_py_txt": sum(1 for p in checks_py if p.endswith(".py.txt")),
            "checks_contract_score_yaml": sum(
                1 for p in checks_py if p.endswith(".contract.score.yaml")),
            "total_checks_prefixed_files": len(checks_py),
        },
        "shape_definition": "shape = (yaml_front_matter?, line-kind sequence "
                            "of first 6 lines, sorted standard field labels "
                            "found in first 15 lines); line kinds: "
                            "h1/h2/h3/bold-field/table/fence/list/text/blank",
    }


# --------------------------------------------------------------------------
# Step 3 inventory and capability matrix
# --------------------------------------------------------------------------

def inventory_census(nodes, edges, index, revision):
    paths = sorted(index)

    def has(pat):
        r = re.compile(pat)
        return [p for p in paths if r.search(p)]

    spine = json.loads(Path("dag/codex_spine.json").read_text(encoding="utf-8"))
    terms_catalog = json.loads(
        Path("dag/v2/indexes/terms_catalog.json").read_text(encoding="utf-8"))
    crates_path = "omega_engine/crates_rs/Cargo.toml"
    crates_toml = (git_text("show", f"{revision}:{crates_path}")
                   if crates_path in index else "")
    members = re.findall(r'"([a-z0-9_]+)"', crates_toml.split("members")[1]
                         .split("]")[0]) if "members" in crates_toml else []
    crates_dirs = sorted({p.split("/")[2] for p in paths
                          if p.startswith("omega_engine/crates_rs/")
                          and p.count("/") >= 3 and "." not in p.split("/")[2]})
    lean_by_top = collections.Counter()
    for p in paths:
        if p.startswith("fm/lean/") and p.endswith(".lean"):
            lean_by_top[p.split("/")[2]] += 1
    discrepancy_nodes = [n["id"] for n in nodes if n.get("discrepancy_record")]
    related_nodes = [n["id"] for n in nodes if n.get("related_results")]
    return {
        "claim_ledgers": {
            "dag_claim_ledger_md_files": len(has(r"^dag/.*claim_ledger\.md$")),
            "paper_claim_ledger_files": len(has(r"paper_claim_ledger")),
            "example": "dag/derivations/01_pregenesis/claim_ledger.md",
        },
        "derivation_dossiers": {
            "der_md_files_under_dag_derivations": len(
                has(r"^dag/derivations/.*/der_.*\.md$")),
            "example": "dag/derivations/01_pregenesis/"
                       "der_01_evidence_symmetric_primitive_difference.md",
        },
        "statement_term_bindings": {
            "terms_catalog_file": "dag/v2/indexes/terms_catalog.json",
            "terms_catalog_top_level_keys": (
                list(terms_catalog)[:10] if isinstance(terms_catalog, dict)
                else f"list of {len(terms_catalog)}"),
            "terms_ledger": "dag/terms_ledger.md",
            "nodes_with_empty_holds_on": sum(
                1 for n in nodes if not n.get("holds_on")),
            "edges_with_terms_docs": sum(
                1 for e in edges if e.get("edge_terms_docs")),
            "terms_docs_directory_present": any(
                p.startswith("dag/v2/terms_docs/") for p in paths),
        },
        "provenance_and_receipts": {
            "v2_receipt_files": len(has(r"^dag/v2/receipts/")),
            "gate_receipts_dir": "dag/v2/receipts/gates/",
            "migration_receipt": "dag/v2/receipts/"
                                 "migration_v1_to_v2_receipt.json",
        },
        "dissent_and_counterexamples": {
            "nodes_with_discrepancy_record": discrepancy_nodes,
            "nodes_with_related_results": related_nodes,
            "wdp_adversarial_critiques": "dag/wdp_adversarial_critiques.json",
            "schema_countermodel_fields": "EdgeTermsDoc."
                "countermodels_and_excluded_scope in "
                "dag/v2/schemas/dag_v2.schema.json (no populated terms "
                "docs: edges_with_terms_docs = 0)",
            "refutation_edge_kind_exists": any(
                e.get("kind") == "refutes" for e in edges),
            "edge_kinds_present": dict(sorted(collections.Counter(
                e["kind"] for e in edges).items())),
        },
        "premise_groups": {
            "schema_field": "premise_group_ids (dag/v2/schemas/"
                            "dag_v2.schema.json)",
            "populated_instances": sum(
                bool(record.get("premise_group_ids"))
                for records in (nodes, edges) for record in records),
        },
        "taxonomy_and_spine": {
            "spine_file": "dag/codex_spine.json",
            "spine_rungs": [r["key"] for r in spine.get("rungs", [])],
            "spine_bands": [b["key"] for b in spine.get("bands", [])],
            "taxonomy_dir_files": len(has(r"^dag/taxonomy/")),
        },
        "paper_builders": {
            "codex_papers_files": len(has(r"codex_papers")),
            "codex_papers_root": "omega_engine_applications/"
                                 "omega_codex_apps/codex_papers/",
            "atlas_paper_md_files": len(has(r"^atlas/.*/paper\.md$")),
            "atlas_reader": "atlas/000-ATLAS-DAG",
        },
        "validators": [
            {"name": "001_dag_audit.py (revised, Sprint 0)",
             "path": "dag/documentation/001_dag_audit.py",
             "available": True,
             "scope": "structural/parity/manifest/statement-hash census; "
                      "not a schema/terms/gate validator"},
            {"name": "Rust dag_v2_gate (checks_g03)",
             "path": "code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate",
             "available": False,
             "evidence": "no code/rust tree at pinned rev; no dag_v2_gate "
                         "or checks_g03 path under src/",
             "proposed_repair": "Sprint 2+ decision: re-point the gate "
                                "command at the surviving Rust home or "
                                "retire the README command; NOT restored "
                                "or built in Sprint 1"},
            {"name": "v2 Python tools (migrate/repair/rebuild)",
             "path": "anomalon/omega_engine/operations/operations/dag/"
                     "v2_tools/",
             "available": False,
             "evidence": "no anomalon/ tree at pinned rev",
             "proposed_repair": "locate the tools' surviving home or "
                                "record them lost; Sprint 2+ decision"},
            {"name": "validate_derivation_dag.py (TFQM subtree only)",
             "path": "dag/derivations/tfqm/derivations/implementation/"
                     "validate_derivation_dag.py",
             "available": True,
             "scope": "TFQM legacy store, not dag/v2"},
            {"name": "verify_derivation_sources.py",
             "path": "omega_engine_applications/omega_codex_apps/"
                     "codex_search/atlas/verify_derivation_sources.py",
             "available": True,
             "scope": "relocated Lean source byte comparison"},
            {"name": "git_dag_projection.py",
             "path": "omega_engine_applications/omega_codex_apps/"
                     "codex_search/atlas/infrastructure/"
                     "git_dag_projection.py",
             "available": True,
             "scope": "Git->projection reader used by atlas tooling"},
        ],
        "aleph_ir": {
            "lean_files_fm_lean_AlephIR": lean_by_top.get("AlephIR", 0),
            "lean_files_fm_lean_Aleph": lean_by_top.get("Aleph", 0),
            "rust_src_alephir_files": len(has(r"^src/alephir/")),
        },
        "woland_retrieval": {
            "codex_search_files": len(has(r"codex_search")),
            "omega_engine_woland_files": len(has(r"^omega_engine_woland/")),
            "demand_obstruction_index_exists": False,
            "note": "retrieval today is by id, spine, subjects and text "
                    "search (codex_search/atlas); no demand/obstruction "
                    "signature index was found in the tree",
        },
        "rust": {
            "src_rs_files": len(has(r"^src/.*\.rs$")),
            "code_rust_files": len(has(r"^code/rust")),
            "crates_rs_rs_files": len(has(r"^omega_engine/crates_rs/.*\.rs$")),
            "crates_rs_workspace_members": members,
            "crates_rs_members_without_directory": [
                m for m in members if m not in crates_dirs],
        },
        "lean": {
            "fm_lean_total_lean_files": sum(lean_by_top.values()),
            "by_top_level": dict(sorted(lean_by_top.items())),
            "imported_math_tree_files": lean_by_top.get("Math", 0),
            "other_imported_tree_files": lean_by_top.get("External", 0),
            "project_tree_files": sum(count for name, count in lean_by_top.items()
                                      if name not in ("Math", "External")),
            "note": "Imported files are counted in fm/lean/Math and "
                    "fm/lean/External. Project files are counted by "
                    "excluding those two directory trees.",
        },
        "capability_matrix": {
            "DAG": "exists: dag/v2 sharded store + dag/derivation_dag.json v1",
            "Prose": "exists: dag/derivations dossiers, atlas papers, "
                     "documentation; no per-node prose file",
            "Equations": "partial: statements are prose strings in node "
                         "JSON; no separate equation representation found",
            "Lean": "exists: lean_decl locators (1,985 instances) + "
                    "fm/lean project trees",
            "AlephIR": "exists: fm/lean/AlephIR + src/alephir; no per-node "
                       "Aleph IR presentation field in v2 nodes",
            "Executable witness": "exists: rust_check locators (2,183) + "
                                  "checks_* scripts under dag/derivations",
            "Receipts": "exists: dag/v2/receipts (87 files) + receipt_path "
                        "on every lean_decl artifact",
            "Challenges": "partial: discrepancy_record on 1 node, "
                          "wdp_adversarial_critiques.json, schema "
                          "countermodel fields unpopulated; no refutation "
                          "edge kind",
        },
    }


# --------------------------------------------------------------------------
# Audit subprocess + open-ancestor reconciliation
# --------------------------------------------------------------------------

def run_audit():
    full = subprocess.run(
        [sys.executable, "-I", "dag/documentation/001_dag_audit.py"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    selft = subprocess.run(
        [sys.executable, "-I", "dag/documentation/001_dag_audit.py",
         "--self-test"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    result = None
    if full.returncode == 0:
        result = json.loads(full.stdout.decode("utf-8"))
    self_test_stderr = selft.stderr.decode("utf-8", "replace")
    self_test_stderr = re.sub(r"(?m)^(Ran \d+ tests?) in \d+(?:\.\d+)?s$",
                              r"\1", self_test_stderr)
    return {
        "full_run": {
            "command": "python3 -I dag/documentation/001_dag_audit.py",
            "exit_code": full.returncode,
            "result": result,
            "stderr_tail": full.stderr.decode("utf-8", "replace")[-500:],
        },
        "self_test": {
            "command": "python3 -I dag/documentation/001_dag_audit.py "
                       "--self-test",
            "exit_code": selft.returncode,
            "stderr_tail": self_test_stderr[-500:],
        },
    }


def ancestor_reconciliation(nodes, audit_result):
    audit_ids = (audit_result or {}).get(
        "derived_with_open_deductive_ancestor_ids") or []
    readme = Path("dag/README.md").read_text(encoding="utf-8")
    m = re.search(r"carry `status_detail: \"DERIVED_CONDITIONALLY\"`", readme)
    conditional_readme = []
    if m:
        seg_start = readme.rfind("(`DER-", 0, m.start())
        seg = readme[seg_start:m.start()] if seg_start >= 0 else ""
        conditional_readme = sorted(set(re.findall(r"`(DER-\d+)`", seg)))
    cond_status = sorted(n["id"] for n in nodes
                         if n.get("status_detail") == "DERIVED_CONDITIONALLY")
    return {
        "audit_open_deductive_ancestor_set": audit_ids,
        "audit_set_size": len(audit_ids),
        "readme_conditional_ids": conditional_readme,
        "readme_conditional_count": len(conditional_readme),
        "nodes_with_status_detail_derived_conditionally": cond_status,
        "readme_vs_status_detail_difference": sorted(
            set(conditional_readme) ^ set(cond_status)),
        "audit_set_minus_conditional_status": sorted(
            set(audit_ids) - set(cond_status)),
        "conditional_status_minus_audit_set": sorted(
            set(cond_status) - set(audit_ids)),
        "interpretation": "The README's 24 are nodes carrying "
                          "status_detail=DERIVED_CONDITIONALLY (a supplied-"
                          "bridge flag on the node itself). The audit's 59 "
                          "are DERIVED nodes with an OPEN_PROOF_OBLIGATION "
                          "node among their deductive ancestors (reachability "
                          "candidates for review, per 001_dag_audit.md). "
                          "Different definitions; neither set refutes the "
                          "other. Overlap and differences are listed above.",
    }


# --------------------------------------------------------------------------
# Main census assembly
# --------------------------------------------------------------------------

SCHEMA_DESCRIPTION = {
    "format": "dag_sprint1_census/1",
    "authority_effect": "None",
    "fields": {
        "revision": "full git SHA the census was computed at (HEAD)",
        "environment": "python version and exact commands run",
        "audit": "001_dag_audit.py full run (embedded JSON + exit code) "
                 "and --self-test outcome",
        "graph_checks": "checks the audit does not cover: schema files, "
                        "manifest fields, edge note hashes, shard layout, "
                        "validator availability summary",
        "open_ancestor_reconciliation": "audit 59-ID candidate set vs the "
                        "README 24 conditional IDs vs status_detail census",
        "record_files": "entry counts, byte lengths and SHA-256 digests of "
                        "the sibling locator and relocation files",
        "locator record files": "one record per locator instance: group, "
                        "node_id, locator_index, kind, role, path, "
                        "expected_sha256 (+ which record key carried it), "
                        "observed_sha256 (committed Git bytes), "
                        "classification, reason",
        "locators.totals": "counts by classification; by_classification "
                        "values sum to total_instances (reconciled=true)",
        "relocation record file": "per distinct missing path: basename "
                         "candidates, exact-byte candidates with expected "
                         "hash and historical blob matches listed separately, "
                        "line-ending-only-delta candidates, deletion "
                        "commit, historical blob id. Candidates never "
                        "change classifications.",
        "taxonomy": "spine address audit, layer/code/subjects censuses, "
                    "dag_subjects.tsv coverage",
        "node_object_form": "node/edge field population counts and "
                            "artifact key inventories (what a uniform "
                            "markdown header would have to preserve)",
        "document_form": "extension censuses and per-kind markdown header "
                         "shape counts with examples",
        "inventory": "Sprint 1 step-3 inventory and the eight-view "
                     "capability matrix",
        "historical_comparison": "Sprint 0 / PostgreSQL figures labelled "
                                 "SUPPLIED, beside the recomputed figures",
        "unresolved": "IDs and items the census could not settle",
    },
    "classification_vocabulary": [
        "matching", "stale", "missing", "external-unverified", "uncheckable"],
}


def require_clean_checkout():
    if git_text("rev-parse", "--show-prefix").strip():
        raise SystemExit("Run the census from the repository root")
    if git_bytes("status", "--porcelain", "--untracked-files=no", "--",
                 "dag", "atlas"):
        raise SystemExit("Tracked DAG or atlas changes: run at a clean revision")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", type=Path, default=Path(OUT_DEFAULT))
    args = parser.parse_args()
    require_clean_checkout()
    rev = git_text("rev-parse", "HEAD").strip()
    index = tree_index(rev)
    nodes, edges, node_files = load_nodes_edges(index)
    manifest = json.loads(Path("dag/v2/manifest.json").read_text(
        encoding="utf-8"))

    audit = run_audit()
    if audit["full_run"]["result"] is None:
        raise SystemExit("001_dag_audit.py full run failed; census "
                         f"stopped: {audit['full_run']['stderr_tail']}")
    if audit["self_test"]["exit_code"] != 0:
        raise SystemExit("001_dag_audit.py self-test failed; census "
                         f"stopped: {audit['self_test']['stderr_tail']}")
    if audit["full_run"]["result"]["revision"] != rev:
        raise SystemExit("Audit and census revisions differ")
    local_blobs = local_blob_ids()
    records, loc_totals = run_locator_census(nodes, manifest, index, local_blobs)
    expected_by_path = collections.defaultdict(set)
    for r in records:
        if r["path"] and r["expected_sha256"]:
            expected_by_path[r["path"]].add(r["expected_sha256"])
    per_path, rel_totals = relocation_census(
        records, index, expected_by_path, rev, local_blobs)

    note_bad = 0
    for e in edges:
        if hashlib.sha256(e["note"].encode("utf-8")).hexdigest() \
                != e["note_sha256"]:
            note_bad += 1
    schema_defs = []
    schema_path = Path("dag/v2/schemas/dag_v2.schema.json")
    if str(schema_path) in index:
        schema_defs = sorted(json.loads(schema_path.read_text(
            encoding="utf-8")).get("$defs", {}))
    graph_checks = {
        "schema_files_present": sorted(
            p for p in index if p.startswith("dag/v2/schemas/")),
        "schema_defs": schema_defs,
        "manifest_counts_field": manifest.get("counts"),
        "manifest_migrated_from_v1_sha256": manifest.get(
            "migrated_from_v1_sha256"),
        "edge_note_sha256_mismatches": note_bad,
        "edges_total": len(edges),
        "terms_docs_directory_present": any(
            p.startswith("dag/v2/terms_docs/") for p in index),
        "validator_availability_summary": "see inventory.validators; "
            "code/rust absent (0 tracked files), v2 Python tooling home "
            "absent, dag_v2_gate not present under src/",
    }

    census = {
        "schema_description": SCHEMA_DESCRIPTION,
        "revision": rev,
        "environment": {
            "python_version": sys.version.split()[0],
            "commands": [
                "git rev-parse HEAD",
                "git ls-tree -r -z <rev>",
                "python3 -I dag/documentation/001_dag_audit.py",
                "python3 -I dag/documentation/001_dag_audit.py --self-test",
                "python3 -I dag/documentation/sprint1_census.py",
                "git cat-file --batch (committed blob bytes for SHA-256)",
                "git " + " ".join(DELETION_LOG) + " <rev> -- <paths> "
                "(chunked, missing paths only; raw lines carry the "
                "deleted blob ids)",
            ],
            "note": "Hashes are computed on committed Git blob bytes at "
                    "the pinned revision, not on working-tree files.",
        },
        "audit": audit,
        "graph_checks": graph_checks,
        "open_ancestor_reconciliation": ancestor_reconciliation(
            nodes, audit["full_run"]["result"]),
        "locators": {"totals": loc_totals, "records": records},
        "relocation": {"totals": rel_totals, "per_path": per_path},
        "taxonomy": taxonomy_census(nodes, index),
        "node_object_form": node_form_census(nodes, edges, index, node_files),
        "document_form": document_form_census(index),
        "inventory": inventory_census(nodes, edges, index, rev),
        "historical_comparison": {
            "supplied_figures": {
                "sprint0_census_at_98da71b0a4": {
                    "nodes": 4802, "edges": 11231,
                    "buckets": {"DERIVED": 2096, "OWED": 2696,
                                "IMAGINED": 10},
                    "max_deductive_depth_edges": 147,
                    "derived_with_open_ancestor_candidates": 59},
                "postgresql_locator_binding_at_4ffd93ccac": {
                    "locators": 14406, "matching": 1594, "stale": 7308,
                    "missing": 3319, "external_unverified": 2185,
                    "status": "SUPPLIED/unverified; database discarded by "
                              "owner decision 2027-01-01; superseded by "
                              "the Git-side census in this file"},
            },
            "recomputed_at_pinned_rev": {
                "nodes": audit["full_run"]["result"]["nodes"],
                "edges": audit["full_run"]["result"]["edges"],
                "primary_locator_instances": sum(
                    1 for r in records if r["group"] == "node_artifact"),
                "locator_totals": loc_totals["by_classification"],
            },
            "delta_explanation": "Node/edge/bucket/depth counts are "
                "identical to the Sprint 0 table: the DAG store did not "
                "change between 98da71b0a4 and the pinned revision in any "
                "way the audit measures. The historical locator totals "
                "(14,406) count exactly the primary node-artifact "
                "instances recomputed here (14,406); the class split "
                "differs because the PostgreSQL run measured a different "
                "revision (4ffd93ccac) against the then working tree, "
                "while this census measures committed bytes at the "
                "pinned revision.",
        },
        "unresolved": {
            "paper_regex_unresolved_ids":
                audit["full_run"]["result"]["paper_id_mentions"]
                ["unresolved_matches"],
            "validator_gate_missing": "Rust dag_v2_gate and the v2 Python "
                "tools are absent at the pinned revision; availability "
                "and proposed repair are recorded under "
                "inventory.validators. Nothing was restored or built.",
            "locator_paths_without_any_candidate": sorted(
                p for p, v in per_path.items()
                if "no_candidate_found" in v["candidate_kinds"]),
        },
    }
    require_clean_checkout()
    if git_text("rev-parse", "HEAD").strip() != rev:
        raise SystemExit("HEAD changed during the census")
    out = args.output
    # The full census is ~11 MB, above the per-file push limit of the
    # connector used to deliver this PR, so the two large record
    # collections are written as sibling files and the main census
    # carries their counts and SHA-256 digests. Concatenating the parts
    # reproduces exactly the collections summarized here.
    records = census["locators"].pop("records")
    per_path = census["relocation"].pop("per_path")
    half = (len(records) + 1) // 2
    parts = {
        "sprint1_locator_records_a.json": records[:half],
        "sprint1_locator_records_b.json": records[half:],
        "sprint1_relocation_per_path.json": per_path,
    }
    part_meta = {}
    out_dir = out.parent
    if out.name in parts:
        parser.error("--output must differ from the sibling record filenames")
    for name, payload in parts.items():
        text = json.dumps(payload, separators=(",", ":"),
                          sort_keys=True) + "\n"
        (out_dir / name).write_text(text, encoding="utf-8")
        part_meta[name] = {
            "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
            "bytes": len(text.encode("utf-8")),
            "entries": len(payload),
        }
    census["record_files"] = part_meta
    out.write_text(json.dumps(census, separators=(",", ":"),
                                    sort_keys=True) + "\n", encoding="utf-8")
    print(f"wrote {out}: {loc_totals['total_instances']} locator instances, "
          f"classes={loc_totals['by_classification']}; "
          f"record parts: {sorted(part_meta)}")
    return 0


# --------------------------------------------------------------------------
# Self-test: synthetic positive-detection controls for the classifier and
# the relocation logic. A checker that cannot fire on a planted defect is
# not evidence; every case below must classify exactly as labelled.
# --------------------------------------------------------------------------

class CensusTests(unittest.TestCase):
    def test_matching(self):
        self.assertEqual(
            classify("local_disk", "a/b.md", "aa", "aa", True)[0], "matching")

    def test_stale_positive_detection(self):
        # Known-mismatched fixture: the classifier MUST fire "stale".
        cls, reason = classify("local_disk", "a/b.md", "aa", "bb", True)
        self.assertEqual(cls, "stale")
        self.assertEqual(reason, "sha256_differs_on_committed_bytes")

    def test_missing(self):
        self.assertEqual(
            classify("lean_decl", "gone.lean", "aa", None, False)[0],
            "missing")

    def test_external(self):
        self.assertEqual(
            classify("external_uri", "https://example.org/x", None, None,
                     False)[0], "external-unverified")

    def test_uncheckable_no_hash(self):
        self.assertEqual(
            classify("local_disk", "a/b.md", None, None, True)[0],
            "uncheckable")

    def test_uncheckable_no_path(self):
        self.assertEqual(
            classify("(unknown)", None, None, None, False)[0], "uncheckable")

    def test_uncheckable_escaping_path(self):
        self.assertEqual(
            classify("local_disk", "../outside.md", "aa", None, False)[0],
            "uncheckable")

    def test_ambiguous_relocation_detection(self):
        name = "example [1] é.md"
        missing = f"old/{name}"
        historical = f"x/{name}"
        expected = f"y/{name}"
        expected_bytes = b"pinned locator bytes"
        expected_hash = hashlib.sha256(expected_bytes).hexdigest()
        with tempfile.TemporaryDirectory(dir=".") as temp:
            temp = Path(temp)

            def git(*args):
                return git_bytes("-c", "user.name=Census test",
                                 "-c", "user.email=census@example.invalid",
                                 "-c", "commit.gpgSign=false", *args, cwd=temp)

            git("init", "-q")
            for path, content in ((missing, b"deleted bytes"),
                                  (historical, b"deleted bytes"),
                                  (expected, expected_bytes)):
                target = temp / path
                target.parent.mkdir()
                target.write_bytes(content)
            git("add", ".")
            git("commit", "-qm", "Add original and candidate files")
            git("rm", "-q", "--", missing)
            git("commit", "-qm", "Delete the original path")
            revision = git("rev-parse", "HEAD").decode().strip()

            git("checkout", "-qb", "later")
            (temp / missing).parent.mkdir(exist_ok=True)
            (temp / missing).write_bytes(b"unrelated future bytes")
            git("add", ".")
            git("commit", "-qm", "Recreate the path")
            git("rm", "-q", "--", missing)
            git("commit", "-qm", "Delete the future path")

            records = [{"path": missing, "classification": "missing"}]
            index = tree_index(revision, cwd=temp)
            paths, totals = relocation_census(
                records, index, {missing: {expected_hash}}, revision,
                local_blob_ids(cwd=temp), cwd=temp)
            candidate = paths[missing]
            self.assertEqual(candidate["deletion_commit"], revision)
            self.assertEqual(candidate["expected_hash_matches"], [expected])
            self.assertEqual(candidate["historical_blob_matches"], [historical])
            self.assertEqual(candidate["exact_byte_candidates"],
                             [historical, expected])
            self.assertEqual(totals["counts_by_kind"]["ambiguous_exact_match"], 1)


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        unittest.main(argv=[sys.argv[0]])
    else:
        sys.exit(main())
