"""Audit the Eschaton coverage ledger against the pinned Git trees. Optionally list every leaf."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def require(test, message):
    if not test:
        raise ValueError(message)


def genesis_objects(tree_file, root_id):
    tree = json.loads(tree_file.read_text(encoding="utf-8-sig"))
    require(not tree["truncated"] and tree["sha"] == root_id, "Wrong or incomplete Genesis tree")
    objects = {row["path"]: row for row in tree["tree"]}
    require(len(objects) == len(tree["tree"]), "Duplicate tree paths")
    children = {}
    for path, row in objects.items():
        parent, _, name = path.rpartition("/")
        children.setdefault(parent, []).append((name, row))
    for parent, entries in children.items():
        # Git orders a subtree as though its name ends in a slash.
        entries.sort(key=lambda item: (item[0] + ("/" if item[1]["type"] == "tree" else "")).encode())
        payload = b"".join(row["mode"].lstrip("0").encode() + b" " + name.encode() + b"\0" +
                           bytes.fromhex(row["sha"]) for name, row in entries)
        digest = hashlib.sha1(b"tree " + str(len(payload)).encode() + b"\0" + payload).hexdigest()
        require(digest == (objects[parent]["sha"] if parent else root_id), f"Tree mismatch at {parent}")
    return objects


def audit(tree_file, emit):
    ledger = json.loads((HERE / "coverage_ledger.json").read_text(encoding="utf-8"))
    genesis = genesis_objects(tree_file, ledger["genesis_root_tree"])
    revisions = ledger["repositories"]
    inventory = {}
    for row in ledger["inventory"]:
        repo, path = row["repo"], row["path"]
        if repo == "19L57G1":
            obj = genesis[path]["sha"]
            leaves = {p: n["sha"] for p, n in genesis.items()
                      if (p == path or p.startswith(path + "/")) and n["type"] == "blob"}
        else:
            rev = revisions[repo]
            obj = git("rev-parse", rev + ":" + path).decode().strip()
            leaves = {}
            for line in git("ls-tree", "-rz", rev, "--", path).split(b"\0"):
                if line:
                    meta, name = line.split(b"\t", 1)
                    leaves[name.decode()] = meta.split()[2].decode()
        require(obj == row["git_object"] and len(leaves) == row["files"], path)
        inventory.update({(repo, p): blob for p, blob in leaves.items()})

    with (HERE.parent / "cosmology/source-index.tsv").open(encoding="utf-8") as fh:
        sealed = [r for r in csv.DictReader(fh, delimiter="\t") if r["repository"] == "19L57G1"]
    source_index = {r["path"]: r for r in sealed}
    indexed_lean = {p for repo, p in inventory if repo == "19L57G1" and p.endswith(".lean")}
    require(indexed_lean == set(source_index), "Frozen Lean coverage drift")
    require(all(genesis[p]["sha"] == r["git_blob"] for p, r in source_index.items()), "Index blob drift")
    # A research module can keep its upstream import name and original bytes.
    research_root = ROOT / ledger["research_source_root"]
    research_paths = set()
    for row in ledger["reviewed_research_sources"]:
        path = row["path"]
        require(path.startswith("research/") and path not in research_paths, path)
        data = (research_root / path).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(blob == row["git_blob"] == genesis[path]["sha"], f"Research source drift: {path}")
        require(row["revision"] == revisions["19L57G1"] and row["decision"].strip(), path)
        research_paths.add(path)

    recovered = ROOT / ledger["recovered_root"]
    parked = ledger["parked_audit_review"]
    root_blob = genesis["lean4/ParkedAudit.lean"]["sha"]
    root_text = git("cat-file", "blob", root_blob).decode("utf-8")
    required = [line.split(".")[1] for line in root_text.splitlines()
                if line.startswith("import Derivation.")]
    require([row["module"] for row in parked] == required, "Parked module census drift")
    for row in parked:
        module = row["module"]
        path = f"lean4/Derivation/{module}.lean"
        require(row["git_blob"] == genesis[path]["sha"], path)
        require(row["disposition"] in {"reuse", "counterexample", "historical_probe"}, module)
        require(row["decision"].strip(), module)
        text = (recovered / "Derivation" / (module + ".lean")).read_text(encoding="utf-8")
        historical = git("cat-file", "blob", row["git_blob"]).replace(b"\r\n", b"\n")
        require(historical == text.encode() and hashlib.sha256(historical).hexdigest() == row["sha256_lf"],
                path)
    for family in ledger["reviewed_declaration_families"]:
        require(family["disposition"] in ledger["dispositions"], "Unknown family disposition")
        for decl in family["declarations"].values():
            if "disposition" in decl:
                require(decl["disposition"] == "maintained_owner_reused" and decl.get("owner"),
                        "Declaration reuse requires a named owner")
        path = family["path"]
        if "evidence" in family:
            evidence = json.loads((HERE / family["evidence"]).read_text(encoding="utf-8"))
            require(evidence["sources_sha256_lf"].get(path) == family["sha256_lf"], path)
            require(set(family["declarations"]) <= evidence["axioms"].keys(), "Missing declaration audit")
        if family["repository"] == "19L57G1":
            obj = genesis[path]["sha"]
            if path.startswith("research/"):
                require(path in research_paths, f"Unregistered research source: {path}")
                data = (research_root / path).read_bytes()
            else:
                data = (recovered / path.removeprefix("lean4/")).read_bytes()
        else:
            revpath = family["revision"] + ":" + path
            obj = git("rev-parse", revpath).decode().strip()
            data = git("show", revpath)
        data = data.replace(b"\r\n", b"\n")
        require(obj == family["git_blob"] and hashlib.sha256(data).hexdigest() == family["sha256_lf"], path)
        lines = data.decode().splitlines()
        for name, decl in family["declarations"].items():
            require("\n".join(lines[decl["line"]-1:]).startswith(decl["source_signature"]), name)
    if emit:
        print("repository\tpath\tgit_blob")
        for (repo, path), blob in sorted(inventory.items()):
            print(repo, path, blob, sep="\t")
    else:
        print(f"{len(inventory)} pinned baseline files, {len(sealed)} frozen Lean files, "
              f"{len(ledger['reviewed_declaration_families'])} reviewed declaration families")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("genesis_tree", type=Path, help="pinned recursive GitHub tree JSON")
    parser.add_argument("--list", action="store_true", help="emit the resolved baseline file inventory as TSV")
    args = parser.parse_args()
    audit(args.genesis_tree, args.list)
