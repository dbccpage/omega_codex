"""Local computation research custody and structural checks. AuthorityEffect None."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

from restore_snapshot import materialize

HERE = Path(__file__).resolve().parents[1]

def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))

def validate_collections(root, graph, sources):
    inventory = {row["id"]: row for row in sources}
    papers = {}
    linked = set()
    for collection in graph.get("external_collections", []):
        release = read_json(root / collection["manifest"])
        files = {}
        for item in release["files"]:
            source_id = item["source_id"]
            path = root / item["local_path"]
            data = path.read_bytes()
            row = inventory[source_id]
            digest = hashlib.sha256(data).hexdigest()
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
            if (source_id in files or digest != row["sha256"] or digest != item["sha256"]
                    or blob != item["git_blob"] or len(data) != item["size_bytes"]
                    or len(data) != row["size_bytes"] or row["repository_revision"] != release["revision"]):
                raise ValueError(f"release file mismatch: {path}")
            files[source_id] = item
        pdf_ids = set()
        for paper in release["papers"]:
            key = (collection["id"], paper["id"])
            pdf_id = paper["pdf_source"]
            base = f'{release["directory"]}/{paper["id"]}/'
            if (key in papers or pdf_id in pdf_ids or not files[pdf_id]["upstream_path"].startswith(base)
                    or not files[pdf_id]["upstream_path"].endswith(".pdf")
                    or files[paper["readme_source"]]["upstream_path"] != base + "README.md"):
                raise ValueError(f"invalid paper sources: {key}")
            review, anchor = paper["review"].split("#", 1)
            if review != collection["review"] or f'id="{anchor}"' not in (root / review).read_text(encoding="utf-8"):
                raise ValueError(f"missing review section: {key}")
            pdf_ids.add(pdf_id)
            papers[key] = pdf_id
        if pdf_ids != {sid for sid, item in files.items() if item["local_path"].endswith(".pdf")}:
            raise ValueError("unaccounted release PDF")
    for node in graph["nodes"]:
        for use in node.get("external_readings", []):
            key = (use["collection"], use["paper"])
            if (papers.get(key) != use["pdf_source"] or use["pdf_source"] not in node["source_refs"]
                    or use["role"] != "external_review" or not use["note"]):
                raise ValueError(f"invalid external reading on {node['id']}: {key}")
            linked.add(key)
        for paper_id, finding in node.get("external_findings", {}).items():
            pdf_id = finding["pdf_source"]
            if not any(use["paper"] == paper_id and use["pdf_source"] == pdf_id
                       for use in node.get("external_readings", [])):
                raise ValueError(f"finding on {node['id']} has no matching paper")
            if not 1 <= finding["page"] <= inventory[pdf_id]["page_count"]:
                raise ValueError("invalid finding page")
            for language in ("lean", "rust"):
                if f"local_{language}" in finding:
                    path = root / finding[f"local_{language}"]
                    if hashlib.sha256(path.read_bytes()).hexdigest() != finding[f"{language}_check"]["source_sha256"]:
                        raise ValueError(f"recorded {language} check belongs to different bytes: {path}")
    if set(papers) != linked:
        raise ValueError("release paper missing a DAG review connection")
    return len(linked)


def validate_foundation(root, graph, sources):
    record_path = graph["foundation_evidence"]
    record = read_json(root / record_path)
    repo = Path(graph["source_root"])
    modules = record["lean_modules"]
    checks = record["current_checks"]
    inventory = {source["id"]: source for source in sources}
    if record["authority_effect"] != "None":
        raise ValueError("unexpected foundation authority effect")
    for module, binding in modules.items():
        source = inventory[binding["source_id"]]
        raw = (repo / binding["path"]).read_bytes()
        original = json.loads(raw)
        if (hashlib.sha256(raw).hexdigest() != binding["sha256"]
                or original["source"] != module or source["path"] != module
                or original["source_sha256"] != source["sha256"]
                or source["sha256"] != binding["source_sha256"]
                or original["dependencies"] != binding["axiom_dependencies_by_declaration"]
                or original["toolchain"] != binding["toolchain"] or original["verified"] is not True):
            raise ValueError(f"foundation receipt mismatch: {module}")
        for path, digest in {**original["import_closure"], module: source["sha256"]}.items():
            if hashlib.sha256((repo / path).read_bytes()).hexdigest() != digest:
                raise ValueError(f"source changed since Lean receipt: {path}")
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


def validate_core_receipts(repo, record, inventory, checked):
    for path, binding in record["core_receipts"].items():
        source = inventory[binding["source_id"]]
        if path != source["path"] or binding["source_sha256"] != source["sha256"]:
            raise ValueError(f"inconsistent source identity: {path}")
        checked(Path(source["location"]), binding["source_sha256"])
        old = json.loads(checked(repo / binding["receipt"], binding["receipt_sha256"]))
        if (old["verified"] is not True or old["source"] != path or old["source_sha256"] != binding["source_sha256"]
                or old["toolchain"] != binding["toolchain"] or old["theorems_checked"] != binding["declarations"]
                or old["dependencies"] != binding["axioms_by_declaration"] or old["import_closure"] != binding["import_closure"]):
            raise ValueError(f"inconsistent archived machine receipt: {path}")
        for dep, digest in old["import_closure"].items():
            checked(repo / dep, digest)


def validate_machine_review(root, graph, sources):
    repo = Path(graph["source_root"])
    record_path = graph["machine_evidence"]
    record = read_json(root / record_path)
    inventory = {row["id"]: row for row in sources}

    def checked(path, expected):
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(f"machine review input changed: {path}")
        return raw

    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("machine review terms or guide revision changed")
    for binding in record["reviewed_sources"]:
        row = inventory[binding["source_id"]]
        if (row["path"] != binding["path"] or row["sha256"] != binding["sha256"]
                or row["review_status"] != "reviewed_in_full" or binding["lines"] != [1, row["line_count"]]):
            raise ValueError(f"unbound machine reading: {binding['path']}")
        checked(Path(row["location"]), binding["sha256"])
    validate_core_receipts(repo, record, inventory, checked)
    host = record["external_host"]
    census = json.loads(checked(repo / host["receipt"], host["receipt_sha256"]))
    for field in ("lean_commit", "mathlib_commit", "tfqm_commit", "tfqm_file_sha256"):
        if census[field] != host[field]:
            raise ValueError(f"external-host census differs on {field}")
    for path, source_id in host["omega_copies_matching_tfqm_census"].items():
        digest = census["tfqm_file_sha256"][path]
        if inventory[source_id]["path"] != path or inventory[source_id]["sha256"] != digest:
            raise ValueError(f"invalid TFQM source binding: {path}")
        checked(repo / path, digest)
    for path, binding in host["modules"].items():
        entry = census["modules"][Path(path).stem]
        checked(repo / path, binding["source_sha256"])
        if entry["source"] != path or entry["sha256"] != binding["source_sha256"] or entry["theorem_dependencies"] != binding["axioms_by_declaration"]:
            raise ValueError(f"unbound external theorem census: {path}")
    for path, locators in record["source_declarations"].items():
        lines = (repo / path).read_text(encoding="utf-8-sig").splitlines()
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
    repo = Path(graph["source_root"])
    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("tape-class evidence revision or authority differs")

    def checked(file, digest):
        raw = file.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"changed tape-class evidence: {file}")
        return raw

    validate_core_receipts(repo, record, inventory, checked)
    for binding in record["readings"]:
        source = inventory[binding["source_id"]]
        if source["path"] != binding["path"] or source["sha256"] != binding["sha256"]:
            raise ValueError(f"unbound class reading: {source['path']}")
        checked(Path(source["location"]), source["sha256"])
        for lo, hi in binding["lines"]:
            if not any(a <= lo <= hi <= b for a, b in source["reviewed_ranges"]):
                raise ValueError(f"missing reading range {lo}-{hi}: {source['path']}")
    for source, binding in record["core_receipts"].items():
        lines = (repo / source).read_text(encoding="utf-8-sig").splitlines()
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
        lines = checked(repo / frag["path"], frag["sha256"]).decode("utf-8-sig").splitlines()
        if not all(1 <= a <= b <= len(lines) for a, b in frag["lines"]):
            raise ValueError(f"invalid source fragment in {frag['path']}")
    rust = control["rust_module"]
    source = next(row for row in sources if row["path"] == rust["path"])
    if source["sha256"] != rust["sha256"]:
        raise ValueError("tape projection refers to a different source revision")
    checked(Path(source["location"]), rust["sha256"])
    return len(record["core_receipts"])


def validate_quantum_package(root, graph, sources):
    record_path = graph["quantum_package_evidence"]
    record = read_json(root / record_path)
    inventory = {r["id"]: r for r in sources}
    if record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]:
        raise ValueError("quantum package terms or revision changed")
    if set(record["local_sha256"]) != {"code/check_lean_package.py", "code/quantum_readout.rs"}:
        raise ValueError("quantum verification code binding missing")
    for path, digest in record["local_sha256"].items():
        if hashlib.sha256((root / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"quantum verification code changed: {path}")
    package = "experiments/computation/from_u0_to_computation/lean4/"
    audit_path = "experiments/computation/from_u0_to_computation/evidence/lean_axiom_audit.json"
    files = record["checked_sources_and_artifacts"]
    modules = record["modules"]
    expected = {package + name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")} | {audit_path}
    for mod, details in modules.items():
        stem = mod.replace(".", "/")
        if details["source"] != package + stem + ".lean":
            raise ValueError(f"unbound module source: {mod}")
        expected.add(details["source"])
        for directory, endings in (("ir/", [".c", ".c.hash", ".setup.json"]),
                                   ("lib/lean/", [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"])):
            expected.update(package + ".lake/build/" + directory + stem + ext for ext in endings)
    if set(files) != expected:
        raise ValueError("quantum artifact inventory differs")
    for path, binding in files.items():
        row = inventory[binding["source_id"]]
        if (row["path"] != path or row["sha256"] != binding["sha256"]
                or hashlib.sha256(Path(row["location"]).read_bytes()).hexdigest() != binding["sha256"]):
            raise ValueError(f"changed quantum artifact: {path}")
    archive = read_json(Path(inventory[files[audit_path]["source_id"]]["location"]))
    root_module = "FromU0ToComputation"
    if (set(modules) != {root_module, *archive["modules"]} or record["toolchain"] != archive["toolchain"]
            or record["lean_version"] != archive["lean_version"] or record["lake_hashes_recomputed"] != 4 * len(modules)):
        raise ValueError("quantum module census or toolchain changed")
    names = {}
    for mod, old in archive["modules"].items():
        deps = modules[mod]["axioms_by_declaration"]
        if deps != {name: sorted(vals) for name, vals in old["dependencies"].items()}:
            raise ValueError(f"archived theorem dependencies differ: {mod}")
        names.update(deps)
    if (record["archived_theorems_requeried"] != len(names)
            or record["zero_axiom_theorems"] != sum(not ds for ds in names.values())):
        raise ValueError("quantum theorem totals changed")
    for node in graph["nodes"]:
        entry = node["evidence"]["lean"]
        if entry.get("receipt") == record_path:
            for decl in entry["declarations"]:
                mod = decl.rsplit(".", 1)[0]
                if decl not in names or files[modules[mod]["source"]]["source_id"] not in node["source_refs"]:
                    raise ValueError(f"unbound theorem on {node['id']}: {decl}")
    return len(names)


def validate_classical_campaign(root, graph, sources):
    from review_classical_campaign import LOCAL, PREFIX, RECORD, digest, read_archive

    if graph["classical_campaign_evidence"] != RECORD:
        raise ValueError("campaign evidence pointer differs")
    record = read_json(root / RECORD)
    regenerated = read_archive(graph, sources)
    if (any(record.get(k) != value for k, value in regenerated.items())
            or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["local_sha256"] != {p: digest((root / p).read_bytes()) for p in LOCAL}):
        raise ValueError("campaign source or receipt differs")
    inventory = {s["path"]: s for s in sources}
    from subprocess import check_output
    import re

    pinned = record["der35_rust"]
    path = "code/rust/src/spine/succession/relational_retention.rs"
    revision = graph["guide"]["repository_revision"]
    rust_source = check_output(["git", "cat-file", "blob", revision + ":" + path], cwd=graph["source_root"])
    named_tests = sorted(re.findall(r"#\[test\]\s+fn (\w+)", rust_source.decode()))
    if (pinned["path"] != path or pinned["revision"] != revision or pinned["source_sha256"] != digest(rust_source)
            or pinned["tests"] != named_tests or len(named_tests) != 6):
        raise ValueError("DER-35 Rust reference differs")
    kernel = PREFIX + "lean4/ClassicalComputationDefinitive.lean"
    audit = PREFIX + "evidence/lean_axiom_audit.json"
    run = PREFIX + "runs/w3_lean_sol62/"
    if set(record["kernel_sources"]) != {kernel, audit, run + "Candidate.lean", run + "lean_receipt.json"}:
        raise ValueError("campaign kernel source set differs")
    for path, binding in record["kernel_sources"].items():
        row = inventory[path]
        if (binding != {"source_id": row["id"], "sha256": row["sha256"]}
                or digest(Path(row["location"]).read_bytes()) != "sha256:" + binding["sha256"]):
            raise ValueError("changed campaign theorem source: " + path)
    archive = read_json(Path(inventory[PREFIX + "evidence/lean_axiom_audit.json"]["location"]))
    if record["archived_declarations"] != {k: sorted(v) for k, v in archive["theorems"].items()}:
        raise ValueError("campaign kernel dependencies differ")
    node = next(n for n in graph["nodes"] if n["id"] == "CMP-008")
    le, rs = node["evidence"]["lean"], node["evidence"]["rust"]
    names = {"Continuation." + n for n in ("futureEq_stable", "stable_preserves_futures", "record_suffices_iff")}
    if (record["local_declarations"] != {n: ["propext"] for n in names} or set(le["declarations"]) != names
            or le["source"] != LOCAL[0] or rs["source"] != LOCAL[1] or le["receipt"] != RECORD or rs["receipt"] != RECORD
            or rs["tests"] != record["rust_controls"]):
        raise ValueError("continuation evidence differs")
    for node in graph["nodes"]:
        review = node.get("classical_campaign_review")
        if review and (review["source_id"] != inventory[PREFIX + "lean4/ClassicalComputationDefinitive.lean"]["id"]
                       or review["source_id"] not in node["source_refs"] or review["receipt"] != RECORD
                       or not set(review["declarations"]).issubset(record["archived_declarations"])):
            raise ValueError("campaign theorem attribution differs: " + node["id"])
    return len(regenerated["attempts"])


def validate_prediction_history(root, graph, sources):
    from check_prediction_history import ARCHIVE, CONTROLS, LEAN_SOURCE, PACKAGE, RECORD, RUST_SOURCE, theorem_names

    if graph["prediction_history_evidence"] != RECORD:
        raise ValueError("prediction and history receipt moved")
    record = read_json(root / RECORD)
    prior = read_json(root / graph["quantum_package_evidence"])
    rows = {row["path"]: row for row in sources}
    names = theorem_names((root / LEAN_SOURCE).read_text(encoding="utf8"))
    nodes = {n["id"]: n for n in graph["nodes"]}
    if (record["authority_effect"] != "None" or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["lean_version"] != prior["lean_version"] or set(record["claims"]) != set(CONTROLS)):
        raise ValueError("prediction and history record scope differs")
    local = {LEAN_SOURCE, RUST_SOURCE, "code/check_lean_package.py", "code/check_prediction_history.py"}
    if record["local_sha256"] != {f: hashlib.sha256((root / f).read_bytes()).hexdigest() for f in local}:
        raise ValueError("checked prediction and history programs changed")
    expected = {PACKAGE + "lean-toolchain"}
    prefix = PACKAGE.removesuffix("lean4/")
    for mod in record["imports"]:
        stem = mod.replace(".", "/")
        expected.update([PACKAGE + stem + ".lean", PACKAGE + ".lake/build/lib/lean/" + stem + ".olean"])
    archives = []
    for script, receipt in ARCHIVE:
        expected.update([prefix + script, prefix + receipt])
        archives.append({"script": prefix + script, "receipt": prefix + receipt,
                         "matching_bytes": rows[prefix + receipt]["size_bytes"]})
    if (record["imports"] != [line.split()[1] for line in (root / LEAN_SOURCE).read_text(encoding="utf8").splitlines()
                               if line.startswith("import ")]
            or record["archive_replays"] != archives or expected != set(record["checked_sources"])):
        raise ValueError("prediction and history source set differs")
    for path in expected:
        row = rows[path]
        binding = {"source_id": row["id"], "sha256": row["sha256"]}
        if (record["checked_sources"][path] != binding
                or hashlib.sha256(Path(row["location"]).read_bytes()).hexdigest() != binding["sha256"]
                or (path.startswith(PACKAGE) and prior["checked_sources_and_artifacts"][path] != binding)):
            raise ValueError(f"prediction and history source drift: {path}")
    for key, tests in CONTROLS.items():
        claim = record["claims"][key]
        ev = nodes[key]["evidence"]
        checked = ev["lean"].get("prediction_review", ev["lean"])
        declarations = claim["axioms_by_declaration"]
        if (set(declarations) != {name for name, node in names.items() if node == key}
                or any(set(ds) - {"propext", "Quot.sound"} for ds in declarations.values())
                or set(checked["declarations"]) != set(declarations)
                or checked["receipt"] != RECORD or ev["rust"]["receipt"] != RECORD
                or checked["source"] != LEAN_SOURCE or ev["rust"]["source"] != RUST_SOURCE
                or claim["rust_tests"] != tests or ev["rust"]["tests"] != tests):
            raise ValueError(f"prediction and history claim binding differs: {key}")
    return len(names)


def validate_support_calibration(graph, sources):
    from itertools import product

    inventory = {row["id"]: row for row in sources}
    task = next(n["support_calibration"] for n in graph["nodes"] if n["id"] == "CMP-022")
    pairs = list(product((False, True), repeat=2))
    expected = []
    for label, combine in [("Bool_OR", lambda a, b: a or b), ("F2_XOR", lambda a, b: a ^ b)]:
        cancellations = [(a, b) for a, b in pairs if (a or b) and not combine(a, b)]
        support = all(combine(a, b) == (a or b) for a, b in pairs)
        x, y = cancellations[0] if cancellations else (None, None)
        expected.append(dict(id=label, zero_sum_free=not cancellations, faithful_support_exists=support,
                             cex_x=x, cex_y=y))

    def canonical(obj):
        return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()

    def digest(raw):
        return "sha256:" + hashlib.sha256(raw).hexdigest()

    attempts = set()
    for bundle in task["attempts"]:
        raw = {}
        for name, source_id in bundle.items():
            row = inventory[source_id]
            path = Path(row["location"])
            raw[name] = path.read_bytes()
            if path.name != name or digest(raw[name]) != "sha256:" + row["sha256"]:
                raise ValueError(f"unbound calibration source: {source_id}")
        manifest = json.loads(raw["replay_manifest.json"])
        host = json.loads(raw["host_receipt.json"])
        prompt = json.loads(raw["rendered_prompt.json"])
        meta = json.loads(raw["provider_meta.json"])
        run = manifest["run_name"]
        verdict = canonical(json.loads(raw["raw_output.txt"] or b"{}").get("results", [])) == canonical(expected)
        if (run in attempts or any(Path(inventory[i]["path"]).parent.name != run for i in bundle.values())
                or run != prompt["run_name"] or run != meta["run_name"]
                or manifest["provider"] != prompt["provider"] or manifest["provider"] != meta["provider"]
                or host["task_id"] != task["task"] or prompt["task_id"] != task["task"] or manifest["task_id"] != task["task"]
                or manifest["prompt_sha256"] != digest(raw["rendered_prompt.json"])
                or manifest["raw_reply_sha256"] != digest(raw["raw_output.txt"])
                or manifest["receipt_digest"] != digest(canonical(host))
                or manifest["checker_digest"] != host["checker_sha256"] or host["authority_effect"] != "None"
                or host["accepted"] is not verdict or manifest["host_accepted"] is not verdict):
            raise ValueError(f"calibration outcome or source differs: {run}")
        attempts.add(run)
    inventoried = {Path(row["path"]).parent.name for row in sources
                   if "/runs/" in row["path"] and row["path"].endswith("cal_01_semiring_pair/replay_manifest.json")}
    if not inventoried or attempts != inventoried or task["authority_effect"] != "None":
        raise ValueError("calibration attempt coverage differs")
    return len(attempts)


def validate_stack_projection(root, graph, sources):
    import check_stack_projection as stacks

    record = read_json(root / graph["stack_projection_evidence"])
    reviewed, archived = stacks.source_evidence(graph, sources)
    if (record["authority_effect"] != "None" or record["reviewed_sources"] != reviewed
            or record["archived_core_modules"] != archived
            or record["guide_revision"] != graph["guide"]["repository_revision"]
            or record["external_revision"] != read_json(root / graph["external_complexity_evidence"])["revision"]):
        raise ValueError("stack projection source or receipt differs")
    if (set(record["axioms_by_declaration"]) != ({"StackProjection." + n for n in stacks.THEOREMS}
            | {"IsingCycle." + n for n in stacks.RING_THEOREMS})
            or record["rust_tests"] != stacks.TESTS + stacks.RING_TESTS
            or any(set(xs) - {"propext", "Quot.sound"} for xs in record["axioms_by_declaration"].values())):
        raise ValueError("stack projection declaration or control coverage differs")
    local = {stacks.LEAN, stacks.RUST, stacks.RING_LEAN, stacks.RING_RUST, "code/check_stack_projection.py", "code/check_lean_package.py"}
    if set(record["local_sha256"]) != local or any(
            stacks.digest((root / p).read_bytes()) != h for p, h in record["local_sha256"].items()):
        raise ValueError("stack projection replay source differs")
    affected = {"CMP-008", "CMP-013", "CMP-016", "CMP-022", "CMP-029"}
    actual = {n["id"] for n in graph["nodes"] if "stack_projection" in n.get("supplemental_evidence", {})}
    if actual != affected:
        raise ValueError("stack projection node coverage differs")
    for n in graph["nodes"]:
        if n["id"] in affected:
            entry = n["supplemental_evidence"]["stack_projection"]
            if (entry["receipt"] != stacks.RECORD or entry["review_note"] != stacks.NOTE
                    or entry["authority_effect"] != "None" or not entry["scope"]):
                raise ValueError(n["id"])
    return len(stacks.THEOREMS) + len(stacks.RING_THEOREMS)


def validate(root):
    graph = read_json(root / "computation_dag.json")
    sources = [json.loads(line) for line in (root / "source_inventory.jsonl").read_text(encoding="utf-8").splitlines()]
    materialize(graph, sources)
    for source in sources:
        if hashlib.sha256(Path(source["location"]).read_bytes()).hexdigest() != source["sha256"]:
            raise ValueError("source bytes differ for " + source["id"])
    source_ids = {s["id"] for s in sources}
    nodes = {n["id"]: n for n in graph["nodes"]}
    if len(nodes) != len(graph["nodes"]) or len(source_ids) != len(sources):
        raise ValueError("duplicate identifiers")
    terms = {t["id"] for t in graph["terms_catalog"]}
    incoming = {key: 0 for key in nodes}
    outgoing = {key: [] for key in nodes}
    for edge in graph["edges"]:
        if edge["from"] not in nodes or edge["to"] not in nodes:
            raise ValueError("dangling edge")
        if edge["kind"] not in graph["edge_kinds"] or not edge["note"]:
            raise ValueError("unexplained edge")
        if not set(edge.get("source_refs", [])).issubset(source_ids):
            raise ValueError("missing source for edge")
        incoming[edge["to"]] += 1
        outgoing[edge["from"]].append(edge["to"])
    ready = [key for key in nodes if incoming[key] == 0]
    seen = []
    while ready:
        key = ready.pop()
        seen.append(key)
        for target in outgoing[key]:
            incoming[target] -= 1
            if incoming[target] == 0:
                ready.append(target)
    if len(seen) != len(nodes):
        raise ValueError("cycle")
    for node in nodes.values():
        if node["authority_effect"] != "None":
            raise ValueError("authority effect changed")
        if not set(node["holds_on"]).issubset(terms):
            raise ValueError("undefined terms")
        for comparison in node.get("supplemental_evidence", {}).values():
            if (not set(comparison.get("holds_on", [])).issubset(terms)
                    or not set(comparison.get("source_refs", [])).issubset(source_ids)):
                raise ValueError("undefined comparison terms or sources at " + node["id"])
        if not set(node["source_refs"]).issubset(source_ids):
            raise ValueError("missing source")
        card = root / node["artifacts"]["derivation_card"]
        if not card.is_file():
            raise ValueError("missing card")
        for field in ("prose", "math", "lean", "rust"):
            if field not in node["evidence"]:
                raise ValueError("missing representation")
        if node["bucket"] == "DERIVED":
            raise ValueError("derived node requires a source-bound evidence review before this initial validator can accept it")
    counts = {status: sum(row["review_status"] == status for row in sources)
              for status in ("reviewed_in_full", "partially_reviewed", "pending")}
    if sum(counts.values()) != len(sources) or graph["review_totals"] != {"inventory": len(sources), **counts}:
        raise ValueError("source review totals differ from inventory")
    import check_task_completion
    check_task_completion.validate(root, graph, sources)
    import check_kleene_interpreter
    check_kleene_interpreter.validate(root, graph, sources)
    import check_named_budget
    check_named_budget.validate(root, graph, sources)
    import check_external_paper_routes
    check_external_paper_routes.validate(root, graph, sources)
    import check_recomposition
    check_recomposition.validate(root, graph, sources)
    import check_compiler_readout
    check_compiler_readout.validate(root, graph, sources)
    import check_gate_cost
    check_gate_cost.validate(root, graph, sources)
    import check_cut_words
    check_cut_words.validate(root, graph, sources)
    import check_table_sum
    check_table_sum.validate(root, graph, sources)
    import check_boundary_counts
    import check_suffix_memory
    check_boundary_counts.validate(root, graph, sources)
    check_suffix_memory.validate(root, graph, sources)
    import check_ordered_search
    check_ordered_search.validate(root, graph, sources)
    import check_orientation_readout
    check_orientation_readout.validate(root, graph, sources)
    import check_witness_queries
    check_witness_queries.validate(root, graph, sources)
    import check_width_weights
    check_width_weights.validate(root, graph, sources)
    import check_symmetric_gates
    check_symmetric_gates.validate(root, graph, sources)
    import guide_routes
    guide_routes.validate(root, graph, sources)
    import check_phase_count
    check_phase_count.validate(root, graph, sources)
    import check_witness_marks
    check_witness_marks.validate(root, graph, sources)
    import check_tensor_placement
    check_tensor_placement.validate(root, graph, sources)
    import check_edge_reports
    check_edge_reports.validate(root, graph, sources)
    import check_fano_section
    check_fano_section.validate(root, graph, sources)
    import check_network_encodings
    check_network_encodings.validate(root, graph, sources)
    import check_grid_patterns
    check_grid_patterns.validate(root, graph, sources)
    import check_witness_payload
    check_witness_payload.validate(root, graph, sources)
    import check_circuit_lengths
    check_circuit_lengths.validate(root, graph, sources)
    import check_sorting_thresholds
    check_sorting_thresholds.validate(root, graph, sources)
    import check_leaf_multiplicity
    check_leaf_multiplicity.validate(root, graph, sources)
    import check_rooted_tours
    check_rooted_tours.validate(root, graph, sources)
    import check_reversal_costs
    check_reversal_costs.validate(root, graph, sources)
    import check_width_regime
    check_width_regime.validate(root, graph, sources)
    import check_openai_overview
    check_openai_overview.validate(root, graph, sources)
    import check_oracle_costs
    check_oracle_costs.validate(root, graph, sources)
    import check_report_verdicts
    check_report_verdicts.validate(root, graph, sources)
    import check_word_code
    check_word_code.validate(root, graph, sources)
    import check_cogentic_projections
    check_cogentic_projections.validate(root, graph, sources)
    import check_sat_input_fibers
    check_sat_input_fibers.validate(root, graph, sources)
    import check_alphabet_readouts
    check_alphabet_readouts.validate(root, graph, sources)
    import check_round_prediction
    check_round_prediction.validate(root, graph, sources)
    import check_paper_routing
    check_paper_routing.validate(root, graph, sources)
    import check_openai_documents
    check_openai_documents.validate(root, graph, sources)
    import check_computation_versions
    check_computation_versions.validate(root, graph, sources)
    import check_transition_coverage
    check_transition_coverage.validate(root, graph, sources)
    import check_catalog_projection
    check_catalog_projection.validate(root, graph, sources)
    import check_reader_claims
    check_reader_claims.validate(root, graph, sources)
    import check_erased_line_boundary
    check_erased_line_boundary.validate(root, graph, sources)
    import check_stage_and_relabeling
    check_stage_and_relabeling.validate(root, graph, sources)
    import check_vp_clause_sum
    check_vp_clause_sum.validate(root, graph, sources)
    import check_query_and_sat
    check_query_and_sat.validate(root, graph, sources)
    import check_factor_and_fourier
    check_factor_and_fourier.validate(root, graph, sources)
    import check_compiled_objects
    check_compiled_objects.validate(root, graph, sources)
    import check_qft_encoding
    check_qft_encoding.validate(root, graph, sources)
    import check_eth_statements
    check_eth_statements.validate(root, graph, sources)
    import check_projection_examples
    check_projection_examples.validate(root, graph, sources)
    import check_program_length
    check_program_length.validate(root, graph, sources)
    import check_coefficient_counter
    check_coefficient_counter.validate(root, graph, sources)
    import check_reader_sources
    import check_witnessed_latch
    check_reader_sources.validate(root, graph, sources)
    check_witnessed_latch.validate(root, graph, sources)
    import check_support_readout
    check_support_readout.validate(root, graph, sources)
    import check_weight_profiles
    profile_theorems = check_weight_profiles.validate(root, graph, sources)
    import check_reach_witnesses
    reach_theorems = check_reach_witnesses.validate(root, graph, sources)
    import check_catalog_limits
    catalog_cards = check_catalog_limits.validate(root, graph, sources)
    stack_theorems = validate_stack_projection(root, graph, sources)
    campaign_attempts = validate_classical_campaign(root, graph, sources)
    prediction_theorems = validate_prediction_history(root, graph, sources)
    calibrations = validate_support_calibration(graph, sources)
    quantum_theorems = validate_quantum_package(root, graph, sources)
    class_modules = validate_tape_classes(root, graph, sources)
    machine_core, machine_external = validate_machine_review(root, graph, sources)
    external_modules = validate_external_complexity(root, graph, sources)
    modules, controls = validate_foundation(root, graph, sources)
    external_papers = validate_collections(root, graph, sources)
    collection_coverage = {
        scope: {
            "read": sum(scope in row["scopes"] and row["review_status"] == "reviewed_in_full" for row in sources),
            "total": sum(scope in row["scopes"] for row in sources),
        }
        for scope in ("catalog_248", "openai_math_248")
    }
    print(json.dumps({"reading_coverage": collection_coverage, "support_readout_theorems": len(check_support_readout.NAMES), "weight_profile_theorems": profile_theorems, "reach_witness_theorems": reach_theorems, "catalog_limit_cards": catalog_cards, "stack_projection_theorems": stack_theorems, "archived_classical_attempts": campaign_attempts, "prediction_history_theorems": prediction_theorems, "projection_calibration_attempts": calibrations, "quantum_cached_theorems": quantum_theorems, "tape_class_receipts": class_modules, "machine_core_receipts": machine_core, "machine_external_modules": machine_external, "external_package_modules": external_modules, "foundation_lean_receipts": modules, "foundation_controls": controls, "external_papers": external_papers, "nodes": len(nodes), "edges": len(graph["edges"]), "sources": len(sources), "structural_check": "pass", "semantic_review": "incomplete"}))

def show(root, source_id, start, count):
    sources = [json.loads(line) for line in (root / "source_inventory.jsonl").read_text(encoding="utf-8").splitlines()]
    graph = read_json(root / "computation_dag.json")
    origin, _, revision = source_id.partition("@")
    row = next(s for s in sources if s["id"] == origin)
    if revision:
        from check_reader_sources import version_bytes
        supplement = read_json(root / graph["source_snapshot_supplement"])
        if revision != supplement["revision"]:
            raise ValueError("unrecognized source revision")
        version = next(v for v in supplement["changed_versions"] if v["original_source_id"] == origin)
        raw = version_bytes(graph, version)
        row = {**row, **version}
    else:
        materialize(graph, [row])
        raw = Path(row["location"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("source changed since inventory")
    text = raw.decode("utf-8-sig")
    with_controls = row["format"] == "utf8_text_with_controls"
    if "\x00" in text and not with_controls:
        raise ValueError("binary file requires format-specific review")
    lines = text.splitlines()
    end = min(len(lines), start + count - 1)
    print(json.dumps({"id": source_id, "sha256": row["sha256"], "start": start, "end": end, "total_lines": len(lines)}))
    for number in range(start, end + 1):
        line = lines[number - 1]
        if with_controls:
            line = json.dumps(line, ensure_ascii=False)
        print(f"{number}: {line}")
    # Display alone does not set reviewed status.

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("validate", "queue", "show"))
    parser.add_argument("--source")
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--count", type=int, default=120)
    args = parser.parse_args()
    if args.command == "validate":
        validate(HERE)
    elif args.command == "queue":
        rows = [json.loads(line) for line in (HERE / "source_inventory.jsonl").read_text(encoding="utf-8").splitlines()]
        for row in sorted(rows, key=lambda s: (s["priority"], s["path"])):
            if row["review_status"] != "reviewed_in_full":
                print(json.dumps({key: row[key] for key in ("id", "path", "priority", "review_status", "size_bytes")}))
        graph = read_json(HERE / "computation_dag.json")
        supplement = read_json(HERE / graph["source_snapshot_supplement"])
        for version in supplement["changed_versions"]:
            if version["review_status"] == "pending":
                print(json.dumps(dict(id=version["original_source_id"] + "@" + supplement["revision"],
                                      path=version["path"], priority=1, review_status="pending_version",
                                      size_bytes=version["size_bytes"])))
    else:
        if not args.source or args.start < 1 or args.count < 1:
            parser.error("show requires --source and positive line bounds")
        show(HERE, args.source, args.start, args.count)

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
