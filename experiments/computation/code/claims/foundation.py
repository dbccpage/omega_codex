"""Domain checks for foundation."""
from support.stage_and_relabeling import PinnedFiles
import hashlib
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_foundation(root, graph, sources):
    record_path = graph["foundation_evidence"]
    record = read_json(root / record_path)
    tree = PinnedFiles(graph["source_root"], graph["guide"]["repository_revision"])
    modules = record["lean_modules"]
    checks = record["current_checks"]
    inventory = {source["id"]: source for source in sources}
    if record["authority_effect"] != "None":
        raise ValueError("unexpected foundation authority effect")
    for module, binding in modules.items():
        source = inventory[binding["source_id"]]
        original = json.loads(tree.checked(binding["path"], binding["sha256"]))
        if (original["source"] != module or source["path"] != module
                or original["source_sha256"] != source["sha256"]
                or source["sha256"] != binding["source_sha256"]
                or original["dependencies"] != binding["axiom_dependencies_by_declaration"]
                or original["toolchain"] != binding["toolchain"] or original["verified"] is not True):
            raise ValueError(f"foundation receipt mismatch: {module}")
        for path, digest in {**original["import_closure"], module: source["sha256"]}.items():
            tree.checked(path, digest)
    for key, check in checks.items():
        if hashlib.sha256((root / check["source"]).read_bytes()).hexdigest() != check["sha256"]:
            raise ValueError(f"checked program changed: {key}")
    for node in graph["nodes"]:
        for language, keys, bindings in (("lean", "module_keys", modules), ("rust", "check_keys", checks)):
            evidence = node["evidence"][language]
            if keys in evidence and (evidence["receipt"] != record_path or not evidence[keys]
                                     or not set(evidence[keys]).issubset(bindings)):
                raise ValueError(f"missing {language} evidence on {node['id']}")
    return len(modules), len(checks)
