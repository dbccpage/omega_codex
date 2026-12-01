"""Audit the Eschaton coverage ledger against the pinned Git trees. Optionally list every leaf."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import tomllib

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


def audit_research_partition(ledger, genesis, reviewed_dirs, source_dir, nodes):
    support = json.loads((HERE / ledger["research_support_review"]).read_text(encoding="utf-8"))
    require(support["story"] == "S6.4" and support["source_revision"] == ledger["repositories"]["19L57G1"],
            "Research support review revision")
    require(support["research_tree"] == genesis["research"]["sha"], "Research tree differs")
    leaves = {p for p, obj in genesis.items() if p.startswith("research/") and obj["type"] == "blob"}
    directories = {"/".join(p.split("/")[:2]) for p in leaves if p.count("/") >= 2}
    lean_dirs = {"/".join(p.split("/")[:2]) for p in leaves if p.endswith(".lean")}
    require(reviewed_dirs == lean_dirs, "Unreviewed Lean research project")
    projects = support["projects"]
    remaining = [row["directory"] for row in projects]
    require(len(remaining) == len(set(remaining)) and set(remaining) == directories - lean_dirs,
            "Research support directories differ")
    for row in projects:
        directory = row["directory"]
        require(row["git_tree"] == genesis[directory]["sha"], directory)
        require(row["files"] == sum(p.startswith(directory + "/") for p in leaves), directory)
        require(row["dag"] and set(row["dag"]) <= nodes and row["finding"].strip() and row["disposition"].strip(), directory)
        source = row["source"]
        require(source in leaves, f"Support citation must point to a tracked file: {source}")
        require(source.startswith(directory + "/") and row["git_blob"] == genesis[source]["sha"], source)
        require(row["line"] >= 1 and row["anchor"].strip(), source)
        if source_dir is not None:
            data = (source_dir / source).read_bytes()
            digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            require(digest == row["git_blob"] and data.decode("utf-8").splitlines()[row["line"] - 1].strip() == row["anchor"], source)
    roots = support["root_files"]
    require(roots == [{"path": p, "git_blob": genesis[p]["sha"]} for p in sorted(leaves) if p.count("/") == 1],
            "Research root files differ")
    require(len(leaves) == support["tracked_files"] and sum(p.endswith(".lean") for p in leaves) == support["lean_files"],
            "Research file counts differ")


def audit_content_reviews(ledger, genesis, source_dir):
    results = []
    seen = set()
    dag = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    nodes = {node["id"] for node in dag["nodes"]}
    for scope in ledger["research_content_reviews"]:
        review = json.loads((HERE / scope["file"]).read_text(encoding="utf-8"))
        require(review["source_revision"] == ledger["repositories"]["19L57G1"], "Research revision drift")
        require(review["story"] == scope["story"], "Research story mismatch")
        projects = review["projects"]
        require([project["directory"] for project in projects] == scope["directories"], "Research project coverage")
        count = 0
        for project in projects:
            directory = project["directory"]
            require(directory.startswith("research/") and directory not in seen, directory)
            seen.add(directory)
            require(project["finding"].strip() and project["scope"].strip(), directory)
            require(project["dag"] and set(project["dag"]) <= nodes, f"Missing DAG node for {directory}")
            expected = sorted(path for path, obj in genesis.items() if obj["type"] == "blob"
                              and path.startswith(directory + "/") and path.endswith(".lean"))
            files = project["files"]
            require(expected and sorted(row["path"] for row in files) == expected, directory)
            for row in files:
                path = row["path"]
                require(row["git_blob"] == genesis[path]["sha"], path)
                require(row["role"] in {"proof", "definitions", "audit", "build", "imports"}, path)
                require(row["line"] >= 1 and row["anchor"].strip(), path)
                for owner in row.get("byte_identical_paths", []):
                    require(git("rev-parse", review["owner_revision"] + ":" + owner).decode().strip()
                            == row["git_blob"], f"Local copy differs: {owner}")
                if source_dir is not None:
                    data = (source_dir / path).read_bytes()
                    digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                    require(digest == row["git_blob"], f"Source mismatch: {path}")
                    lines = data.decode("utf-8").splitlines()
                    require(row["line"] <= len(lines) and row["anchor"] in lines[row["line"] - 1],
                            f"Source anchor mismatch: {path}")
            count += len(files)
        results.append((scope["story"], len(projects), count))
    audit_research_partition(ledger, genesis, seen, source_dir, nodes)
    return results


def audit_recovery_target(ledger, genesis, inventory):
    """Reconcile the archive, the recovered sources and Lake's registered roots at one pin."""
    revision = ledger["repositories"]["omega_codex"]
    source_dir = ledger["recovered_root"]
    archived_tree = git("rev-parse", revision + ":atlas/archive/030_genesis/lean4/Derivation").decode().strip()
    require(archived_tree == genesis["lean4/Derivation"]["sha"], "Archived Derivation tree differs")
    targets = tomllib.loads(git("show", revision + ":lakefile.toml").decode())["lean_lib"]
    target, = [entry for entry in targets if entry["name"] == "RecoveryRegime"]
    require(target["srcDir"] == source_dir, "RecoveryRegime source directory differs")

    prefix = source_dir + "/"
    recovered = {path.removeprefix(prefix): oid for (repo, path), oid in inventory.items()
                 if repo == "omega_codex" and path.startswith(prefix + "Derivation/")}
    original = {path.removeprefix("lean4/"): obj["sha"] for path, obj in genesis.items()
                if obj["type"] == "blob" and path.startswith("lean4/Derivation/")}
    require(recovered.keys() == original.keys(), "Recovered Derivation population differs")
    roots = set(target["roots"])
    imports = {}
    for path, oid in recovered.items():
        data = git("cat-file", "blob", oid).replace(b"\r\n", b"\n")
        lf_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(lf_blob == original[path], "Recovered source text differs: " + path)
        name = path.removesuffix(".lean").replace("/", ".")
        imports[name] = {module for line in data.decode().splitlines() if line.startswith("import ")
                         for module in line.split()[1:] if module.split(".")[0] == "Derivation"}
    require(len(roots) == len(target["roots"]) and roots <= imports.keys(), "Invalid RecoveryRegime roots")
    # If every root imports only other roots, the local transitive import closure is exactly the root set.
    for name in roots:
        require(imports[name] <= roots, "Unregistered local import from " + name)
    return len(recovered), len(roots)


def audit_omega_source_index(ledger, rows, inventory):
    """Check both revisions of the Omega population named in the original packet."""
    scope = ledger["source_index_reconciliation"]
    old_revision = scope["omega_index_revision"]
    new_revision = ledger["repositories"]["omega_codex"]
    roots = ["lean4/WitnessedDifference", "lean4/ProjectionObstruction"]
    roots += [row["path"] for row in ledger["inventory"] if row["path"].startswith("lean4/Computation/")]
    old = {}
    for line in git("ls-tree", "-rz", old_revision, "--", *roots).split(b"\0"):
        if line:
            metadata, path = line.split(b"\t", 1)
            if path.endswith(b".lean"):
                old[path.decode()] = metadata.split()[2].decode()
    index = {row["path"]: row["git_blob"] for row in rows}
    require(len(index) == len(rows) and all(row["revision"] == old_revision for row in rows),
            "Duplicate Omega path or wrong source-index revision")
    require(index == old, "Frozen Omega source-index files or blobs differ")
    new = {path: blob for (repo, path), blob in inventory.items() if repo == "omega_codex"
           and path.endswith(".lean") and any(path == root or path.startswith(root + "/") for root in roots)}
    require(all(new.get(path) == blob for path, blob in old.items()), "Earlier Omega source changed or disappeared")
    additions = {path: blob for path, blob in new.items() if path not in old}
    reviews = scope["additions"]
    require(len(reviews) == len(additions)
            and {r["path"]: r["git_blob"] for r in reviews} == additions, "Omega source additions differ")
    for row in reviews:
        require(any(f["path"] == row["path"] and f["repository"] == "omega_codex"
                    and f["git_blob"] == row["git_blob"] and f["story"] == row["story"]
                    and row["dag"] in f["dag"] and f["declarations"]
                    for f in ledger["reviewed_declaration_families"]), "Missing review for " + row["path"])
    return len(old), len(new)


def audit(tree_file, emit, research_root=None):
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
        index_rows = list(csv.DictReader(fh, delimiter="\t"))
    sealed = [r for r in index_rows if r["repository"] == "19L57G1"]
    require(len(sealed) == len({r["path"] for r in sealed}) and all(
        r["revision"] == revisions["19L57G1"] for r in sealed), "Duplicate path or wrong Genesis index revision")
    omega_counts = audit_omega_source_index(ledger, [r for r in index_rows if r["repository"] == "omega_codex"], inventory)
    source_index = {r["path"]: r for r in sealed}
    indexed_lean = {p for repo, p in inventory if repo == "19L57G1" and p.endswith(".lean")}
    require(indexed_lean == set(source_index), "Frozen Lean coverage drift")
    require(all(genesis[p]["sha"] == r["git_blob"] for p, r in source_index.items()), "Index blob drift")
    recovery_files, lake_roots = audit_recovery_target(ledger, genesis, inventory)
    reviews = audit_content_reviews(ledger, genesis, research_root)
    # The working tree no longer carries atlas/eschaton/sources. These bytes are
    # the mirror recorded on the Omega family revision.
    research_paths = set()

    def pinned_mirror(path):
        folder = path.rsplit("/", 1)[0] + "/"
        for family in ledger["reviewed_declaration_families"]:
            recorded = family.get("path", "")
            if family.get("repository") == "omega_codex" and "/" + folder in recorded:
                root = recorded[:recorded.index("/" + folder)]
                return git("show", family["revision"] + ":" + root + "/" + path)
        raise ValueError(f"No pinned mirror for {path}")

    for row in ledger["reviewed_research_sources"]:
        path = row["path"]
        require(path.startswith("research/") and path not in research_paths, path)
        data = pinned_mirror(path)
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
    sealed_modules = {path for path in indexed_lean if path.startswith("lean4/Derivation/")}
    named_modules = {row["path"] for row in ledger["reviewed_declaration_families"]
                     if row["repository"] == "19L57G1" and row["path"] in sealed_modules}
    parked_modules = {f"lean4/Derivation/{entry['module']}.lean" for entry in parked}
    require(sealed_modules <= named_modules | parked_modules, "Sealed module without a review disposition")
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
                data = pinned_mirror(path)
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
        print(f"RecoveryRegime: {recovery_files} matching archived sources, {lake_roots} roots, "
              f"{recovery_files - lake_roots} outside the local import closure")
        print(f"Requested Omega Lean: {omega_counts[0]} prior and {omega_counts[1]} campaign files")
        for story, projects, count in reviews:
            print(f"{story}: {count} content-reviewed Lean files across {projects} projects")
        print(f"{len(inventory)} pinned baseline files, {len(sealed)} frozen Lean files, "
              f"{len(ledger['reviewed_declaration_families'])} reviewed declaration families")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("genesis_tree", type=Path, help="pinned recursive GitHub tree JSON")
    parser.add_argument("--list", action="store_true", help="emit the resolved baseline file inventory as TSV")
    parser.add_argument("--research-root", type=Path, help="also check raw bytes and source anchors in the pinned 19L57G1 checkout")
    args = parser.parse_args()
    audit(args.genesis_tree, args.list, args.research_root)
