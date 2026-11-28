"""Trace the native computation modules to their Git sources and pinned Lean host."""
from collections import defaultdict
import json
from pathlib import PurePosixPath
import subprocess

from custody import ROOT, digest, repositories, require, revision_bytes
from support.external_imports import header


ROOT_DIR = "lean4/Computation/"
LEDGER = "sources/native_lean_imports.jsonl"
GUIDE_COMPARISON = "sources/native_guide_edges.json"


def inspect(sources):
    project = repositories()["omega_codex"]
    by_path = {s["path"]: s for s in sources}
    roots = {path for path in by_path if path.startswith(ROOT_DIR) and path.endswith(".lean")}
    revisions = {by_path[path]["recovery_git"]["revision"] for path in roots}
    require(len(revisions) == 1, "native import roots must share a pinned revision")
    revision, = revisions
    paths = set(subprocess.check_output(
        ["git", "-C", str(project), "ls-tree", "-r", "--name-only", revision, "--", "lean4"],
        encoding="utf8").splitlines())
    require(roots == {p for p in paths if p.startswith(ROOT_DIR) and p.endswith(".lean")},
            "native computation root inventory differs from pinned tree")
    graph = {"source_root": str(project)}
    host = revision_bytes(graph, revision, "lean-toolchain").decode("utf8").strip()
    todo = list(roots)
    seen = {}
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        raw = revision_bytes(graph, revision, path)
        sha = digest(raw)
        source = by_path.get(path)
        if source:
            require(source["sha256"] == sha, f"native import source version differs: {path}")
        prelude, imports = header(raw.decode("utf-8-sig"))
        bindings = []
        for line, qualifier, module in imports:
            target = "lean4/" + module.replace(".", "/") + ".lean"
            if target in paths:
                todo.append(target)
            else:
                require(module.split(".")[0] in {"Init", "Lean", "Std"},
                        f"unresolved native import: {path}:{line} {module}")
                target = host
            bindings.append({"line": line, "qualifier": qualifier, "module": module, "target": target})
        seen[path] = {
            "path": path, "module": ".".join(PurePosixPath(path).with_suffix("").parts[1:]),
            "sha256": sha, "revision": revision, "source_id": source["id"] if source else None,
            "root": path in roots, "toolchain": host, "implicit_init": not prelude,
            "imports": bindings, "authority_effect": "None",
        }
    return [seen[path] for path in sorted(seen)]


def compare_guide(rows, guide_bytes):
    """Compare file-level imports to claim-level derives edges at one revision."""
    guide = json.loads(guide_bytes)
    owners = defaultdict(list)
    for node in guide["nodes"]:
        artifacts = node.get("artifacts", {})
        paths = set(artifacts.get("lean_files", []))
        if "lean_file" in artifacts:
            paths.add(artifacts["lean_file"])
        for path in paths:
            owners[path].append(node["id"])

    incoming = defaultdict(list)
    for edge in guide["edges"]:
        if edge["kind"] == "derives":
            incoming[edge["to"]].append(edge)

    by_path = {row["path"]: row for row in rows}
    roots = []
    for root in rows:
        if not root["root"]:
            continue
        path = root["path"]
        direct = {site["target"] for site in root["imports"] if site["target"] in by_path}
        closure = set()
        todo = list(direct)
        while todo:
            dependency = todo.pop()
            if dependency not in closure:
                closure.add(dependency)
                todo.extend(site["target"] for site in by_path[dependency]["imports"]
                            if site["target"] in by_path)
        direct_claims = {claim for p in direct for claim in owners[p]}
        ancestors = {claim for p in closure for claim in owners[p]}
        cards = []
        for claim in owners[path]:
            parents = {edge["from"] for edge in incoming[claim]}
            links = []
            for site in root["imports"]:
                target = site["target"]
                possible = owners.get(target, [])
                linked = sorted(parents.intersection(possible))
                if target not in by_path:
                    status = "host_import"
                elif linked:
                    status = "linked"
                elif possible:
                    status = "no_direct_derives_edge"
                else:
                    status = "no_registered_source_card"
                links.append({"line": site["line"], "module": site["module"], "status": status,
                              "source_cards": possible, "linked_cards": linked})
            other = []
            for edge in incoming[claim]:
                parent = edge["from"]
                if parent in direct_claims:
                    continue
                if parent in owners[path]:
                    relationship = "same_file"
                elif parent in ancestors:
                    relationship = "transitive_import"
                else:
                    relationship = "outside_registered_imports"
                other.append({"source": parent, "relationship": relationship, "note": edge.get("note", "")})
            cards.append({"claim": claim, "imports": links, "other_derives": other})
        record = {"module": root["module"], "path": path, "cards": cards}
        if not cards:
            record["imports_without_target_card"] = [
                {"line": site["line"], "module": site["module"], "source_cards": owners.get(site["target"], [])}
                for site in root["imports"]
            ]
        roots.append(record)
    return {"guide_sha256": digest(guide_bytes), "revision": rows[0]["revision"],
            "authority_effect": "None", "roots": roots}


def validate(graph, sources):
    require(graph["native_lean_imports"] == LEDGER, "native import ledger path")
    rows = [json.loads(line) for line in (ROOT / LEDGER).read_bytes().splitlines()]
    require(rows == inspect(sources), "native import ledger differs from pinned source headers")
    require(graph["native_guide_edges"] == GUIDE_COMPARISON, "native guide comparison path")
    guide_path = graph["guide"]["path"]
    raw_guide = revision_bytes(graph, rows[0]["revision"], guide_path)
    source = next(s for s in sources if s["path"] == guide_path)
    require(digest(raw_guide) == source["sha256"], "master guide revision mismatch")
    observed = json.loads((ROOT / GUIDE_COMPARISON).read_bytes())
    require(observed == compare_guide(rows, raw_guide), "guide comparison differs from pinned edges and imports")
