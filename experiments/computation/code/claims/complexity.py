"""Domain checks for complexity."""
from pathlib import Path
import hashlib
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_external_complexity(root, graph, sources):
    record = read_json(root / graph["external_complexity_evidence"])
    ledger = (root / record["imports"]).read_bytes()
    if record["authority_effect"] != "None" or hashlib.sha256(ledger).hexdigest() != record["imports_sha256"]:
        raise ValueError("invalid external proof package record")
    modules = [json.loads(line) for line in ledger.splitlines()]
    if {entry["package"] for entry in modules} != set(record["packages"]):
        raise ValueError("unexpected module package")
    for package, summary in record["packages"].items():
        prefix = f"experiments/anthropic_math_ideas/{package}/"
        package_sources = [row for row in sources if row["path"].startswith(prefix)]
        proof_ids = {row["id"] for row in package_sources if row["path"].endswith(".lean")}
        entries = [row for row in modules if row["package"] == package]
        if {row["source_id"] for row in entries} != proof_ids or len(entries) != len(proof_ids):
            raise ValueError(f"package module coverage differs: {package}")
        bound = []
        for source in sorted(package_sources, key=lambda row: row["path"]):
            raw = Path(source["location"]).read_bytes()
            if hashlib.sha256(raw).hexdigest() != source["sha256"]:
                raise ValueError(f"changed upstream source: {source['path']}")
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest()
            bound.append(f"{package}/{source['path'][len(prefix):]}\t{blob}\n")
        if (hashlib.sha256("".join(bound).encode()).hexdigest() != summary["path_blob_sha256"]
                or len(bound) != summary["exact_upstream_blobs"]):
            raise ValueError(f"upstream path or blob mismatch: {package}")
        by_name = {entry["module"]: entry for entry in entries}
        if len(by_name) != len(entries):
            raise ValueError(f"duplicate module name: {package}")
        local = 0
        outside = set()
        for entry in entries:
            for imp in entry["imports"]:
                target = by_name.get(imp["module"])
                if target:
                    if imp["target"] != target["source_id"]:
                        raise ValueError(f"incorrect local import: {package}/{entry['module']}")
                    local += 1
                else:
                    top = imp["module"].partition(".")[0]
                    pin = summary["toolchain"] if top in {"Init", "Lean", "Std"} else (
                        top.lower() + "@" + summary["package_pins"][top.lower()])
                    if imp["target"] != pin:
                        raise ValueError(f"incorrect external package pin: {imp['module']}")
                    outside.add(imp["module"])
        stack = ["Solution"]
        reached = set()
        while stack:
            name = stack.pop()
            if name not in reached:
                reached.add(name)
                stack.extend(imp["module"] for imp in by_name[name]["imports"] if imp["module"] in by_name)
        if (reached != {e["module"] for e in entries if e["in_solution_closure"]}
                or "Challenge" in reached or summary["challenge_in_solution_closure"] is not False
                or len(entries) != summary["lean_files"] or len(reached) != summary["solution_closure_including_root"]
                or local != summary["local_import_sites"] or sorted(outside) != summary["external_module_names"]
                or sum(len(e["imports"]) for e in entries) - local != summary["external_import_sites"]):
            raise ValueError(f"invalid import totals or solution closure: {package}")
    checks = record["checks"]
    for check in checks.values():
        if hashlib.sha256((root / check["source"]).read_bytes()).hexdigest() != check["sha256"]:
            raise ValueError(f"changed local complexity check: {check['source']}")
    for node in graph["nodes"]:
        evidence = node["evidence"]
        if evidence["lean"].get("receipt") != graph["external_complexity_evidence"]:
            continue
        if (not set(evidence["lean"]["declarations"]).issubset(checks["lean"]["axioms"])
                or evidence["rust"]["receipt"] != graph["external_complexity_evidence"]
                or any(f"test {name} ... ok" not in checks["rust"]["result"] for name in evidence["rust"]["tests"])):
            raise ValueError(f"unbound external complexity control: {node['id']}")
        package = node.get("external_package_review")
        if package and (package["package"] not in record["packages"] or package["source_revision"] != record["revision"]
                        or package["authority_effect"] != "None" or package["evidence"] != graph["external_complexity_evidence"]):
            raise ValueError(f"unbound proof package: {node['id']}")
    return len(modules)
