"""Reconcile active evidence locators through the recorded Rust moves.

Original receipts and migration manifests remain the historical record.
The generated repair record distinguishes byte equality from changed sources.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from collections import Counter
from functools import cache
from pathlib import Path

from dag.v2.tools.migrate_v1_to_v2 import resolve_rust_crate_target

ROOT = Path(__file__).resolve().parents[3]
RECORD = "dag/v2/receipts/evidence_path_repair.json"


@cache
def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path: Path, value, *, sorted_keys: bool = True) -> None:
    path.write_text(
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=sorted_keys) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def relocation_paths(root: Path) -> dict[str, str]:
    moves = {}
    for filename, before, after in (
        ("relocation_map.jsonl", "from", "to"),
        ("flattening_map.jsonl", "source", "target"),
    ):
        for line in (root / "code/rust/physics_inventory" / filename).read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row[before] != row[after]:
                moves[row[before]] = row[after]
    # This test was registered after the relocation inventories were sealed.
    moves["code/rust/src/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs"] = (
        "code/rust/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs"
    )
    return moves


def current_path(path: str, moves: dict[str, str]) -> str:
    visited = set()
    while path in moves:
        if path in visited:
            raise ValueError(f"Relocation cycle at {path}")
        visited.add(path)
        path = moves[path]
    return path


def rewrite_artifact_paths(value, moves: dict[str, str]):
    if isinstance(value, dict):
        return {key: rewrite_artifact_paths(item, moves) for key, item in value.items()}
    if isinstance(value, list):
        return [rewrite_artifact_paths(item, moves) for item in value]
    if isinstance(value, str):
        path, marker, rest = value.partition("#")
        if not marker:
            path, marker, rest = value.partition("::")
        return current_path(path, moves) + marker + rest
    return value


def repair(root: Path) -> dict:
    record_path = root / RECORD
    if record_path.exists():
        raise ValueError(f"Repair already recorded at {RECORD}. Run --check.")
    base = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    moves = relocation_paths(root)
    graph_path = root / "dag/derivation_dag.json"
    graph = load(graph_path)
    for node in graph["nodes"]:
        node["artifacts"] = rewrite_artifact_paths(node.get("artifacts", {}), moves)
    write(graph_path, graph, sorted_keys=False)
    inputs_path = root / "dag/build_dag_inputs.json"
    inputs = load(inputs_path)
    updated_inputs = rewrite_artifact_paths(inputs, moves)
    if updated_inputs != inputs:
        write(inputs_path, updated_inputs, sorted_keys=False)
    entries = []
    changed_nodes = []
    caches = {}
    for path in sorted((root / "dag/v2/nodes").glob("*/*.json")):
        node = load(path)
        original = json.dumps(node, ensure_ascii=False, sort_keys=True)
        content_changed = False
        for index, artifact in enumerate(node["artifacts"]):
            kind = artifact["kind"]
            if kind not in {"rust_check", "local_disk", "lean_decl"}:
                continue
            field = "path" if kind == "local_disk" else "file"
            old_path = artifact.get(field)
            if not old_path:
                continue
            new_path = current_path(old_path, moves)
            if not (root / new_path).is_file():
                raise ValueError(f"{node['id']}: unresolved {kind} {old_path}")
            hash_field = {
                "rust_check": "bound_sha256",
                "local_disk": "content_sha256",
                "lean_decl": "source_sha256",
            }[kind]
            hash_path = artifact.get("receipt_path") if kind == "rust_check" else None
            old_hash = artifact.get(hash_field)
            actual_hash = digest(root / (hash_path or new_path))
            if old_path == new_path and old_hash == actual_hash:
                continue
            status = "IDENTICAL_BYTES" if old_hash == actual_hash else "SOURCE_CHANGED_RE_REVIEW_REQUIRED"
            entries.append({
                "node_id": node["id"],
                "artifact_index": index,
                "kind": kind,
                "previous_path": old_path,
                "current_path": new_path,
                "hash_field": hash_field,
                "previous_sha256": old_hash,
                "current_sha256": actual_hash,
                "hash_path": hash_path or new_path,
                "review_status": status,
            })
            artifact[field] = new_path
            artifact[hash_field] = actual_hash
            if kind == "rust_check":
                crate, target = resolve_rust_crate_target(new_path, caches, root)
                artifact["crate"], artifact["target"] = crate, target
            content_changed |= status != "IDENTICAL_BYTES"
        actual_statement = hashlib.sha256(node["statement"].encode("utf-8")).hexdigest()
        if node["statement_sha256"] != actual_statement:
            entries.append({
                "node_id": node["id"], "kind": "statement_hash",
                "previous_sha256": node["statement_sha256"],
                "current_sha256": actual_statement,
                "review_status": "EXISTING_STATEMENT_REBOUND",
            })
            node["statement_sha256"] = actual_statement
        if content_changed and node["gate_status"] == "APPROVED":
            node["gate_status"] = "NEEDS_RE_REVIEW"
        if json.dumps(node, ensure_ascii=False, sort_keys=True) != original:
            node["revision"] += 1
            write(path, node)
            changed_nodes.append(node["id"])
    manifest_path = root / "dag/v2/manifest.json"
    manifest = load(manifest_path)
    manifest["migrated_from_v1_sha256"] = digest(graph_path)
    manifest["snapshot_seq"] += 1
    write(manifest_path, manifest)
    record = {
        "schema_version": "omega_codex.evidence_path_repair/1",
        "source_revision": base,
        "authority_effect": "None",
        "changed_nodes": changed_nodes,
        "status_counts": dict(Counter(entry["review_status"] for entry in entries)),
        "entries": entries,
    }
    write(record_path, record)
    return record


def verify_receipt_update(root: Path, node: dict, artifact: dict, entry: dict, updates: list) -> None:
    """Accept an explicit replacement only after checking both receipts and the new execution closure."""
    matches = [
        update for update in updates
        if update["node_id"] == node["id"]
        and update["artifact_index"] == entry["artifact_index"]
        and update["current_receipt_sha256"] == artifact.get("bound_sha256")
    ]
    if len(matches) != 1 or entry["kind"] != "rust_check":
        raise ValueError(f"Missing unique receipt replacement for {node['id']}")
    update = matches[0]
    if artifact.get("kind") != entry["kind"] or artifact.get("file") != entry["current_path"]:
        raise ValueError(f"Replacement changes the original check identity for {node['id']}")

    def checked_path(relative: str) -> Path:
        path = (root / relative).resolve()
        if not path.is_relative_to(root.resolve()) or path == root.resolve():
            raise ValueError(f"Receipt path outside repository: {relative}")
        return path

    previous = update["previous_receipt_path"]
    current = update["current_receipt_path"]
    if previous != entry["hash_path"] or update["previous_receipt_sha256"] != entry["current_sha256"]:
        raise ValueError(f"Previous receipt binding differs for {node['id']}")
    if hashlib.sha256(checked_path(previous).read_bytes()).hexdigest() != update["previous_receipt_sha256"]:
        raise ValueError(f"Historical receipt bytes differ for {node['id']}")
    receipt_bytes = checked_path(current).read_bytes()
    if artifact.get("receipt_path") != current or hashlib.sha256(receipt_bytes).hexdigest() != update["current_receipt_sha256"]:
        raise ValueError(f"Current receipt binding differs for {node['id']}")
    receipt = json.loads(receipt_bytes)
    if receipt.get("schema") != "omega_codex.gated_execution_receipt/2" or receipt.get("result") != "PASS":
        raise ValueError(f"Replacement receipt did not pass for {node['id']}")
    for field in ("exit_code", "failures", "errors", "skipped"):
        if type(receipt.get(field)) is not int or receipt[field] != 0:
            raise ValueError(f"Replacement receipt has {field} for {node['id']}")
    if type(receipt.get("tests_run")) is not int or receipt["tests_run"] <= 0:
        raise ValueError(f"Replacement receipt has no executed tests for {node['id']}")
    if receipt.get("worktree_clean_for_bound_files") is not True:
        raise ValueError(f"Replacement receipt lacks a clean source revision for {node['id']}")
    commit = receipt.get("commit")
    if not isinstance(commit, str) or len(commit) != 40 or any(c not in "0123456789abcdef" for c in commit):
        raise ValueError(f"Replacement receipt lacks a Git revision for {node['id']}")
    bound = receipt.get("bound_sha256")
    if not isinstance(bound, dict) or not bound or artifact["file"] not in bound:
        raise ValueError(f"Replacement receipt does not bind its check for {node['id']}")
    if receipt.get("check") != artifact["file"]:
        raise ValueError(f"Replacement receipt names another check for {node['id']}")
    if not isinstance(receipt.get("nodes"), list) or node["id"] not in receipt["nodes"]:
        raise ValueError(f"Replacement receipt does not cover {node['id']}")
    for relative, expected in bound.items():
        if hashlib.sha256(checked_path(relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Replacement execution source differs: {relative}")
        committed = subprocess.check_output(["git", "-C", str(root), "show", f"{commit}:{relative}"])
        if hashlib.sha256(committed).hexdigest() != expected:
            raise ValueError(f"Replacement Git source differs: {relative}")


def check(root: Path) -> dict:
    digest.cache_clear()
    record = load(root / RECORD)
    update_path = root / "dag/v2/receipts/receipt_binding_updates.json"
    updates = []
    if update_path.is_file():
        replacement_record = load(update_path)
        if replacement_record.get("schema_version") != "omega_codex.receipt_binding_updates/1":
            raise ValueError("Invalid receipt replacement record")
        updates = replacement_record["updates"]
    nodes = {node["id"]: node for path in (root / "dag/v2/nodes").glob("*/*.json") for node in [load(path)]}
    for node in nodes.values():
        expected = hashlib.sha256(node["statement"].encode("utf-8")).hexdigest()
        if node["statement_sha256"] != expected:
            raise ValueError(f"Statement hash differs for {node['id']}")
        for artifact in node["artifacts"]:
            kind = artifact["kind"]
            if kind not in {"rust_check", "local_disk", "lean_decl"}:
                continue
            path = artifact["path" if kind == "local_disk" else "file"]
            bound = artifact.get("receipt_path") if kind == "rust_check" else None
            key = {"rust_check": "bound_sha256", "local_disk": "content_sha256", "lean_decl": "source_sha256"}[kind]
            if not (root / path).is_file() or digest(root / (bound or path)) != artifact.get(key):
                raise ValueError(f"Evidence binding differs for {node['id']}: {path}")
    for entry in record["entries"]:
        if entry["kind"] == "statement_hash":
            continue
        node = nodes[entry["node_id"]]
        artifact = node["artifacts"][entry["artifact_index"]]
        if artifact[entry["hash_field"]] != entry["current_sha256"]:
            verify_receipt_update(root, node, artifact, entry, updates)
        if entry["review_status"] == "SOURCE_CHANGED_RE_REVIEW_REQUIRED" and node["gate_status"] == "APPROVED":
            raise ValueError(f"Changed evidence needs re-review for {entry['node_id']}")
    return record


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Apply the one-time repair and record prior bindings")
    args = parser.parse_args()
    record = repair(ROOT) if args.apply else check(ROOT)
    print(json.dumps({"changed_nodes": len(record["changed_nodes"]), "bindings": record["status_counts"]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
