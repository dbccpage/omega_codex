"""Domain checks for archived machines."""
from pathlib import Path
from custody import digest, require
from support.stage_and_relabeling import PinnedFiles
import json


def read_json(path):
    return json.loads(path.read_bytes())


def checked(path, expected):
    raw = path.read_bytes()
    require(digest(raw) == expected, f"machine review input changed: {path}")
    return raw


def validate_core_receipts(tree, record, inventory):
    for path, binding in record["core_receipts"].items():
        source = inventory[binding["source_id"]]
        if path != source["path"] or binding["source_sha256"] != source["sha256"]:
            raise ValueError(f"inconsistent source identity: {path}")
        checked(Path(source["location"]), binding["source_sha256"])
        old = json.loads(tree.checked(binding["receipt"], binding["receipt_sha256"]))
        if (old["verified"] is not True or old["source"] != path or old["source_sha256"] != binding["source_sha256"]
                or old["toolchain"] != binding["toolchain"] or old["theorems_checked"] != binding["declarations"]
                or old["dependencies"] != binding["axioms_by_declaration"] or old["import_closure"] != binding["import_closure"]):
            raise ValueError(f"inconsistent archived machine receipt: {path}")
        for dep, digest in old["import_closure"].items():
            tree.checked(dep, digest)


def validate_machine_review(root, graph, sources):
    tree = PinnedFiles(graph["source_root"], graph["guide"]["repository_revision"])
    record_path = graph["machine_evidence"]
    record = read_json(root / record_path)
    inventory = {row["id"]: row for row in sources}

    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("machine review terms or guide revision changed")
    for binding in record["reviewed_sources"]:
        row = inventory[binding["source_id"]]
        if (row["path"] != binding["path"] or row["sha256"] != binding["sha256"]
                or row["review_status"] != "reviewed_in_full" or binding["lines"] != [1, row["line_count"]]):
            raise ValueError(f"unbound machine reading: {binding['path']}")
        checked(Path(row["location"]), binding["sha256"])
    validate_core_receipts(tree, record, inventory)
    host = record["external_host"]
    census = json.loads(tree.checked(host["receipt"], host["receipt_sha256"]))
    for field in ("lean_commit", "mathlib_commit", "tfqm_commit", "tfqm_file_sha256"):
        if census[field] != host[field]:
            raise ValueError(f"external-host census differs on {field}")
    for path, source_id in host["omega_copies_matching_tfqm_census"].items():
        digest = census["tfqm_file_sha256"][path]
        if inventory[source_id]["path"] != path or inventory[source_id]["sha256"] != digest:
            raise ValueError(f"invalid TFQM source binding: {path}")
        tree.checked(path, digest)
    for path, binding in host["modules"].items():
        entry = census["modules"][Path(path).stem]
        tree.checked(path, binding["source_sha256"])
        if entry["source"] != path or entry["sha256"] != binding["source_sha256"] or entry["theorem_dependencies"] != binding["axioms_by_declaration"]:
            raise ValueError(f"unbound external theorem census: {path}")
    for path, locators in record["source_declarations"].items():
        lines = tree[path].decode("utf-8-sig").splitlines()
        for name, line in locators.items():
            if not 1 <= line <= len(lines) or lines[line - 1].split()[:2] not in (["def", name], ["theorem", name], ["inductive", name]):
                raise ValueError(f"invalid declaration location: {path}:{line} {name}")
    control = record["rust_control"]
    checked(root / control["source"], control["sha256"])
    upstream = next(row for row in sources if row["path"] == control["upstream"])
    if upstream["sha256"] != control["upstream_sha256"]:
        raise ValueError("machine control refers to a different upstream revision")
    checked(Path(upstream["location"]), control["upstream_sha256"])
    return len(record["core_receipts"]), len(host["modules"])


def validate_tape_classes(root, graph, sources):
    inventory = {source["id"]: source for source in sources}
    path = graph["tape_class_evidence"]
    record = read_json(root / path)
    tree = PinnedFiles(graph["source_root"], graph["guide"]["repository_revision"])
    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("tape-class evidence revision or authority differs")

    validate_core_receipts(tree, record, inventory)
    for binding in record["readings"]:
        source = inventory[binding["source_id"]]
        if source["path"] != binding["path"] or source["sha256"] != binding["sha256"]:
            raise ValueError(f"unbound class reading: {source['path']}")
        checked(Path(source["location"]), source["sha256"])
        for lo, hi in binding["lines"]:
            if not any(a <= lo <= hi <= b for a, b in source["reviewed_ranges"]):
                raise ValueError(f"missing reading range {lo}-{hi}: {source['path']}")
    for source, binding in record["core_receipts"].items():
        lines = tree[source].decode("utf-8-sig").splitlines()
        for declaration, line in binding["source_declarations"].items():
            words = lines[line - 1].removeprefix("private ").split() if 1 <= line <= len(lines) else []
            if len(words) < 2 or words[0] not in {"def", "theorem", "structure"} or words[1] != declaration:
                raise ValueError(f"incorrect class declaration: {source}:{line} {declaration}")
    for node in graph["nodes"]:
        lean = node["evidence"]["lean"]
        if lean.get("receipt") == path:
            for module in lean["tape_modules"]:
                if record["core_receipts"][module]["source_id"] not in node["source_refs"]:
                    raise ValueError(f"missing class source on {node['id']}: {module}")
    control = record["projection_control"]
    for file, digest in control["local_sha256"].items():
        checked(root / file, digest)
    for frag in control["lean_fragments"]:
        lines = tree.checked(frag["path"], frag["sha256"]).decode("utf-8-sig").splitlines()
        if not all(1 <= a <= b <= len(lines) for a, b in frag["lines"]):
            raise ValueError(f"invalid source fragment in {frag['path']}")
    rust = control["rust_module"]
    source = next(row for row in sources if row["path"] == rust["path"])
    if source["sha256"] != rust["sha256"]:
        raise ValueError("tape projection refers to a different source revision")
    checked(Path(source["location"]), rust["sha256"])
    return len(record["core_receipts"])
