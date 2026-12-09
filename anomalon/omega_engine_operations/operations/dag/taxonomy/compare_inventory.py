"""Compare a directory inventory of names with a pinned Git tree."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

try:
    from anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue import git, tsv
except ImportError:
    from catalogue import git, tsv


INVENTORY_ROOTS = frozenset({
    "dag/derivations", "code/rust/src", "lean4", "atlas/papers", "experiments", "education",
})


def unique_keys(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate inventory key: {key}")
        result[key] = value
    return result


def component(name: object) -> str:
    if (not isinstance(name, str) or name in {"", ".", ".."} or
            any(char in name for char in "/\\:\0\r\n\t")):
        raise ValueError(f"Invalid inventory name: {name!r}")
    return name


def paths_below(root: str, tree: dict) -> set[str]:
    if not isinstance(tree, dict):
        raise ValueError(f"Expected an inventory directory at {root}")
    names = tree.get("_files", [])
    if not isinstance(names, list):
        raise ValueError(f"Expected a file list at {root}")
    files = set()
    for name in names:
        part = component(name)
        path = f"{root}/{part}"
        if part in tree or path in files:
            raise ValueError(f"Duplicate inventory path: {path}")
        files.add(path)
    for name, subtree in tree.items():
        if name != "_files":
            files.update(paths_below(f"{root}/{component(name)}", subtree))
    return files


def case_groups(paths: set[str]) -> dict[str, list[str]]:
    groups: dict[str, list[str]] = defaultdict(list)
    for path in paths:
        groups[path.casefold()].append(path)
    return groups


def compare(
    inventory: dict, tracked: dict[str, str], prior: dict[str, str] | None = None
) -> tuple[dict, str]:
    if not isinstance(inventory, dict) or not inventory or inventory.keys() - INVENTORY_ROOTS:
        raise ValueError("Inventory must specify supported repository roots")
    result = {}
    rows = []
    if prior is not None:
        prior_blob_counts = Counter(prior.values())
        tracked_blob_counts = Counter(tracked.values())
        unique_destinations = {
            blob: path for path, blob in tracked.items()
            if tracked_blob_counts[blob] == 1 and path not in prior
        }
    for root, tree in inventory.items():
        supplied = paths_below(root, tree)
        current = {path for path in tracked if path.startswith(root + "/")}
        supplied_only = supplied - current
        current_only = current - supplied
        left_cases = case_groups(supplied)
        right_cases = case_groups(current)
        pairs = {}
        for path in sorted(supplied_only):
            key = path.casefold()
            right = right_cases.get(key, [])
            if len(left_cases[key]) == len(right) == 1 and right[0] in current_only:
                pairs[path] = right[0]

        # Keep explicit spelling candidates first. Pair only unmatched paths
        # with unique blobs in both full Git trees and a newly added destination.
        blob_pairs = {}
        if prior is not None:
            remaining_tracked = current_only - set(pairs.values())
            for path in sorted(supplied_only - pairs.keys()):
                blob = prior.get(path)
                destination = unique_destinations.get(blob)
                if prior_blob_counts[blob] == 1 and destination in remaining_tracked:
                    blob_pairs[path] = destination

        result[root] = {
            "supplied": len(supplied),
            "tracked": len(current),
            "exact_path_match": len(supplied & current),
            "case_only_candidates": len(pairs),
            "supplied_only_unpaired": len(supplied_only) - len(pairs) - len(blob_pairs),
            "git_only_unpaired": len(current_only) - len(pairs) - len(blob_pairs),
        }
        history: Counter = Counter()
        for left, right in sorted(pairs.items()):
            evidence = ""
            if prior is not None:
                if left not in prior:
                    evidence = "old-spelling-absent"
                elif prior[left] == tracked[right]:
                    evidence = "same-git-blob"
                else:
                    evidence = "different-git-blob"
                history[evidence] += 1
            rows.append((root, "case-only-candidate", left, right, evidence))
        if prior is not None:
            result[root]["case_only_git_history"] = dict(sorted(history.items()))
            result[root]["unique_blob_path_candidates"] = len(blob_pairs)
        rows.extend((root, "unique-blob-path-candidate", left, right, "same-git-blob")
                    for left, right in sorted(blob_pairs.items()))
        rows.extend((root, "supplied-only", path, "", "")
                    for path in sorted(supplied_only - pairs.keys() - blob_pairs.keys()))
        rows.extend((root, "git-only", "", path, "")
                    for path in sorted(current_only - set(pairs.values()) - set(blob_pairs.values())))
    return result, tsv(("root", "comparison", "supplied_path", "tracked_path", "git_history"), rows)


def exact_commit(revision: str) -> str:
    return git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode("ascii").strip()


def tracked_blobs(revision: str) -> dict[str, str]:
    tree = {}
    for record in git("ls-tree", "-r", "-z", revision).decode("utf-8").split("\0"):
        if record:
            metadata, path = record.split("\t", 1)
            tree[path] = metadata.split()[-1]
    return tree


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--prior-revision", help="Compare earlier Git blobs for case-only and other path changes")
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    revision = exact_commit(args.revision)
    prior_revision = exact_commit(args.prior_revision) if args.prior_revision else None
    raw_inventory = args.inventory.read_bytes()
    inventory = json.loads(raw_inventory.decode("utf-8-sig"), object_pairs_hook=unique_keys)
    prior = tracked_blobs(prior_revision) if prior_revision else None
    roots, differences = compare(inventory, tracked_blobs(revision), prior)
    data = {
        "git_revision": revision,
        "prior_git_revision": prior_revision,
        "inventory_sha256": hashlib.sha256(raw_inventory).hexdigest(),
        "roots": roots,
    }
    summary = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    args.output_dir.mkdir(parents=True, exist_ok=True)
    (args.output_dir / "inventory_comparison.json").write_text(summary, encoding="utf-8", newline="\n")
    (args.output_dir / "inventory_path_differences.tsv").write_text(
        differences, encoding="utf-8", newline="\n"
    )
    print(summary, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
