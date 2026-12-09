"""Trace Atlas claims, native DAG artifacts and Lean/Rust contracts in one committed edition."""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import ChainMap, defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[6]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from apps.codex_search.atlas.infrastructure.git_adapter import SubprocessGitRepository
from anomalon.omega_engine.operations.operations.dag.taxonomy.contract_bindings import ContractBindings
from anomalon.omega_engine.operations.operations.dag.taxonomy.reviewed_pairs import reviewed_pair, source_pairs
from anomalon.omega_engine.operations.operations.dag.taxonomy.source_coverage import SOURCE_ROLES, coverage, source_digest, source_path
from anomalon.omega_engine.operations.operations.dag.taxonomy.tfqm_records import trace_record
from anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2 import node_rel_path

ATLAS = "atlas/atlas_claim_map.yaml"


class SourceTree:
    def __init__(self, revision, paths, read, *, nonregular_paths=()):
        self.revision = revision
        self.paths = {path: oid.decode("ascii") for path, oid in paths.items()}
        # Native locator presence includes symlink entries. Source custody and reads
        # use only the regular-file index from the same committed tree.
        self.locator_paths = ChainMap(self.paths, dict.fromkeys(nonregular_paths))
        self.read = read
        self._hashes = {}

    def sha256(self, path):
        oid = self.paths[path]
        if oid not in self._hashes:
            self._hashes[oid] = hashlib.sha256(self.read(path)).hexdigest()
        return self._hashes[oid]


class AtlasLinks:
    def __init__(self, tree, *, include_tfqm=False):
        doc = yaml.load(tree.read(ATLAS), Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
        self.edition = {"path": ATLAS, "map_revision": doc["revision"], "ledger": doc["sources"]["ledger"]}
        if include_tfqm:
            self.tfqm = doc["tfqm_source_claims"]
        self.claims = {}
        self.by_node = defaultdict(list)
        for claim in doc["claims"]:
            claim_id = claim["claim_id"]
            if claim_id in self.claims:
                raise ValueError(f"Duplicate Atlas ledger ID {claim_id}")
            self.claims[claim_id] = claim
        for dag_id, groups in doc["dag_to_ledger"].items():
            for scope, ids in groups.items():
                for claim_id in ids:
                    claim = self.claims[claim_id]
                    refs = [ref for ref in claim["dag"] if ref.get("dag_id") == dag_id]
                    self.by_node[dag_id].append({"claim_id": claim_id, "scope": scope,
                                                 "ledger_lines": claim.get("ledger_lines"), "relations": refs})


def read_node(tree, path):
    node = json.loads(tree.read(path))
    if path != "dag/v2/" + node_rel_path(node["id"]):
        raise ValueError(f"Unexpected native node location {path}")
    digest = hashlib.sha256(node["statement"].encode("utf-8")).hexdigest()
    if node["statement_sha256"] != digest or any(s["statement_sha256"] != digest for s in node["subjects"]):
        raise ValueError(f"Stale statement or subject binding for {node['id']}")
    return node


def load_node(tree, dag_id):
    path = "dag/v2/" + node_rel_path(dag_id)
    if path not in tree.paths:
        raise ValueError(f"Unknown native DAG ID {dag_id}")
    node = read_node(tree, path)
    if node["id"] != dag_id:
        raise ValueError(f"Expected native node {dag_id} at {path}")
    return node


def all_nodes(tree):
    manifest = json.loads(tree.read("dag/v2/manifest.json"))
    paths = sorted(p for p in tree.paths if p.startswith("dag/v2/nodes/") and p.endswith(".json"))
    if len(paths) != manifest["counts"]["nodes"]:
        raise ValueError("Native node count differs from the v2 manifest")
    return (read_node(tree, path) for path in paths)


def artifact_view(tree, bindings, locator):
    view = {"locator": locator}
    typed_role = locator.get("role") in SOURCE_ROLES
    path = source_path(locator) if typed_role else locator.get("file") or locator.get("path")
    if not path:
        if typed_role:
            view["source_status"] = "invalid_source_locator"
        return view
    current = bindings.current_path(path)
    view["current_path"] = current
    if current not in tree.paths:
        view["source_status"] = "missing"
        return view
    if typed_role and current != path:
        view["relocation_matches_source_edition"] = bindings.matches_edition(path, current)
    pin = source_digest(locator) if typed_role else locator.get("content_sha256")
    view["git_blob"] = tree.paths[current]
    if pin:
        view["recorded_sha256"] = pin
        view["observed_sha256"] = tree.sha256(current)
        view["source_status"] = "matches" if pin == view["observed_sha256"] else "digest_mismatch"
    elif typed_role and locator["kind"] == "rust_check" and locator.get("receipt_path"):
        view["source_status"] = "receipt_pin"
    else:
        view["source_status"] = "present_without_source_pin"
    if current.endswith((".lean", ".rs")):
        view["governance"] = bindings.lookup(current)
    return view


def node_view(tree, atlas, bindings, node):
    return {"dag_id": node["id"], "node_path": "dag/v2/" + node_rel_path(node["id"]),
            "statement": node["statement"], "statement_sha256": node["statement_sha256"],
            "bucket": node["bucket"], "status_detail": node.get("status_detail"), "claim_role": node.get("claim_role"),
            "holds_on": node["holds_on"], "subjects": node["subjects"], "taxonomy_review": node.get("taxonomy_review"),
            "atlas_links": atlas.by_node.get(node["id"], []),
            "artifacts": [artifact_view(tree, bindings, loc) for loc in node["artifacts"]]}


def database_view(tree, nodes):
    from anomalon.omega_engine.operations.operations.dag.taxonomy.check_source_database import check_database
    expected = [{"dag_id": n["id"], "statement_sha256": n["statement_sha256"],
                 "subjects": n["subjects"], "taxonomy_review": n.get("taxonomy_review"),
                 "artifacts": n["artifacts"]} for n in nodes]
    if not expected:
        return {"revision": tree.revision, "status": "no_native_nodes", "nodes_checked": 0}
    return check_database(tree.revision, expected, repo_root=ROOT, tree=tree)


def run(tree, args, repo=None):
    bindings = ContractBindings(tree)
    result = {"revision": tree.revision}
    if args.summary:
        nodes = all_nodes(tree)
        if args.postgres:
            nodes = list(nodes)
            result["database"] = database_view(tree, nodes)
        result["coverage"] = coverage(tree, nodes, bindings)
        return result, not args.postgres or result["database"]["status"] == "matched"
    atlas = AtlasLinks(tree, include_tfqm=bool(args.tfqm_record))
    result["atlas"] = atlas.edition
    if args.tfqm_record:
        result["tfqm_record"] = trace_record(tree, atlas.tfqm, bindings, args.tfqm_record, repo)
        nodes = []
    elif args.pair:
        result["reviewed_pair"], nodes = reviewed_pair(tree, atlas, bindings, args.pair, load_node)
    elif args.source:
        path = bindings.current_path(args.source)
        if path not in tree.paths or not path.endswith((".lean", ".rs")):
            raise ValueError(f"Unknown Lean or Rust source {args.source}")
        result["source"] = {"recorded_path": args.source, "current_path": path,
                            "sha256": tree.sha256(path), "governance": bindings.lookup(path),
                            "reviewed_pairs": source_pairs(tree, path)}
        nodes = [node for node in all_nodes(tree) if any(
            (recorded := source_path(loc)) and bindings.current_path(recorded) == path
            for loc in node["artifacts"])]
    elif args.atlas_claim:
        if args.atlas_claim not in atlas.claims:
            raise ValueError(f"Unknown claim in the master Atlas ledger: {args.atlas_claim}")
        claim = atlas.claims[args.atlas_claim]
        result["atlas_claim"] = {k: claim[k] for k in ("claim_id", "claim_name", "ledger_lines", "dag", "dag_gap") if k in claim}
        ids = sorted({ref["dag_id"] for ref in claim["dag"] if ref.get("dag_id")})
        nodes = [load_node(tree, dag_id) for dag_id in ids]
    else:
        nodes = [load_node(tree, dag_id) for dag_id in dict.fromkeys(args.dag_id)]
    result["nodes"] = [node_view(tree, atlas, bindings, node) for node in nodes]
    if args.postgres:
        result["database"] = database_view(tree, nodes)
        return result, result["database"]["status"] == "matched"
    return result, True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="committed Git revision to read")
    select = parser.add_mutually_exclusive_group(required=True)
    select.add_argument("--dag-id", action="append", help="native DAG ID, repeatable")
    select.add_argument("--atlas-claim", help="ID in the master Atlas claim map")
    select.add_argument("--tfqm-record", help="imported TFQM derivation record ID, such as TFQ-1014")
    select.add_argument("--source", help="repository-relative Lean or Rust source")
    select.add_argument("--pair", help="reviewed pair ID or unique reviewed claim ID")
    select.add_argument("--summary", action="store_true", help="count the source estate and native registrations")
    parser.add_argument("--postgres", action="store_true", help="compare selected DAG nodes with the same published database revision")
    args = parser.parse_args()
    repo = SubprocessGitRepository(ROOT)
    try:
        revision = repo.resolve_commit(args.revision).unwrap()
        nonregular_paths = set()
        with repo.open_snapshot_blobs(revision, regular_only=True, nonregular_paths=nonregular_paths) as opened:
            paths, reader = opened.unwrap()
            tree = SourceTree(revision, paths, reader, nonregular_paths=nonregular_paths)
            result, ok = run(tree, args, repo=repo)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0 if ok else 1
    except (KeyError, ValueError, OSError, yaml.YAMLError) as err:
        parser.exit(2, f"crosswalk: {err}\n")


if __name__ == "__main__":
    raise SystemExit(main())
