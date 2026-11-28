"""Verify the OpenAI document directory, reviewed statement links and local factor-output check."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

from check_lean_package import ROOT, require
from check_reader_sources import source_bytes
from check_stack_projection import lean_dependencies, rust_controls

NOTE = "derivations/openai_math_documents.md"
RECORD = "derivations/openai_math_documents.json"
MANIFEST = "sources/openai_math_documents.json"
PREFIX = "openai-math/lean/docs/"
LEAN = "code/FactorOutput.lean"
RUST = "code/factor_output.rs"
CHECKER = "code/check_openai_documents.py"
THEOREMS = ["ComputationReview.FactorOutput." + name for name in
            ["factor_product_lower", "factor_le_product", "padded_factors_fit"]]
TESTS = ["compact_answer_agrees_with_padded_register", "offsets_and_padding"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    header = kind.encode() + b" " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def inspect_target(lean_root, path):
    config_path = path.with_suffix(".json")
    if not config_path.is_file():
        config_path = path.parent / "main.json"
    cfg = json.loads(config_path.read_bytes())
    require(path.relative_to(lean_root).with_suffix("").parts == tuple(cfg["challenge_module"].split(".")), path)
    require(re.fullmatch(r"(?:OAI|ComparatorChallenges)(?:\.[\w]+)+", cfg["solution_module"]), "unexpected solution location")
    solution = lean_root / (cfg["solution_module"].replace(".", "/") + ".lean")
    return {
        "challenge_sha256": sha(path.read_bytes()), "config_path": config_path.relative_to(lean_root).as_posix(),
        "config_sha256": sha(config_path.read_bytes()),
        "solution_path": solution.relative_to(lean_root).as_posix(), "solution_sha256": sha(solution.read_bytes()),
        "theorem_names": cfg["theorem_names"], "definition_names": cfg.get("definition_names", []),
        "permitted_axioms": cfg["permitted_axioms"],
    }


def source_links(text, directory, checkout, targets):
    links = []
    destinations = re.findall(r"\]\(((?:[^()\n]|\([^()\n]*\))+)\)", text)
    require(len(destinations) == text.count("]("), "unparsed Markdown reference")
    for href in destinations:
        url = urlsplit(href)
        name = unquote(url.path)
        if url.scheme:
            require(url.scheme == "https" and url.netloc == "github.com", href)
            if not name.startswith("/openai/math/blob/main/"):
                links.append(href)
                continue
            path = checkout / name.removeprefix("/openai/math/blob/main/")
        else:
            path = (directory / name).resolve()
        require(path.is_relative_to(checkout) and path.is_file(), href)
        relative = path.relative_to(checkout).as_posix()
        if path.suffix == ".lean":
            require(path.is_relative_to(checkout / "lean/ComparatorChallenges"), relative)
            if relative not in targets:
                targets[relative] = inspect_target(checkout / "lean", path)
            if url.fragment:
                span = re.fullmatch(r"L(\d+)(?:-L?(\d+))?", url.fragment)
                require(span and 0 < int(span[1]) <= int(span[2] or span[1]) <= len(path.read_bytes().splitlines()), href)
        else:
            require(path.suffix == ".pdf", relative)
        links.append(relative + ("#" + url.fragment if url.fragment else ""))
    return links


def factoring_imports(lean_root):
    prefix = "OAI.Computability.QuantumFactoring."
    todo = [prefix + "Main"]
    local = {}
    external = set()
    while todo:
        module = todo.pop()
        if module in local:
            continue
        path = lean_root / (module.replace(".", "/") + ".lean")
        raw = path.read_bytes()
        names = []
        for line in raw.decode("utf-8-sig").splitlines():
            if re.match(r"^(?:(?:public|meta|private) )*import ", line):
                imports = line.split("import ", 1)[1].split("--", 1)[0].split()
                require(all(re.fullmatch(r"[\w.]+", name) for name in imports), module)
                names.extend(imports)
        local[module] = {"sha256": sha(raw), "imports": names}
        todo.extend(name for name in names if name.startswith(prefix))
        external.update(name for name in names if not name.startswith(prefix))
    return {"root": prefix + "Main", "outside_namespace": sorted(external), "modules": dict(sorted(local.items()))}


def inspect(root, graph, sources):
    manifest = json.loads((root / MANIFEST).read_bytes())
    require(graph["openai_math_documents"] == MANIFEST and manifest["authority_effect"] == "None", MANIFEST)
    directory = Path(manifest["source_directory"]).resolve()
    checkout = directory.parents[1]
    docs = [r for r in sources if manifest["inventory_scope"] in r["scopes"]]
    old_ids = sorted(r["id"] for r in sources if manifest["inventory_scope"] not in r["scopes"])
    require(len(old_ids) == manifest["prior_inventory_count"] and sha("\n".join(old_ids).encode()) ==
            manifest["prior_source_ids_sha256"], "the earlier frozen inventory")
    require(sum("catalog_248" in r["scopes"] for r in sources) == 248, "local computation catalog")
    require(git_hash("blob", (checkout / "README.md").read_bytes().replace(b"\r\n", b"\n")) ==
            manifest["root_readme_git_blob"], "OpenAI collection credit")
    git_entries = {}
    indexed_links = {}
    read = {}
    targets = {}
    expected_routes = {}
    for row in docs:
        file = Path(row["location"])
        require(file.parent == directory and re.fullmatch(r"\d{3}\.md", file.name), file)
        raw = source_bytes(row)
        public = raw.replace(b"\r\n", b"\n")
        blob = git_hash("blob", public)
        require(public.replace(b"\n", b"\r\n") == raw and row["upstream_git_blob"] == blob
                and row["path"] == PREFIX + file.name and row["upstream_path"] == "lean/docs/" + file.name
                and row["id"] == "SRC-" + sha(row["path"].encode())[:16] and row["authority_effect"] == "None"
                and row["repository_revision"] == manifest["revision"], file)
        require(file.name not in git_entries, file)
        git_entries[file.name] = b"100644 " + file.name.encode() + b"\0" + bytes.fromhex(blob)
        text = public.decode("utf8")
        links = source_links(text, directory, checkout, targets)
        indexed_links[file.stem] = links
        if row["review_status"] == "reviewed_in_full":
            count = len(text.splitlines())
            require(row["reviewed_ranges"] == [[1, count]] and row["line_count"] == count
                    and NOTE in row["review_notes"] and row["review_scope"]
                    and row["review_role"] == ("comparison" if row["computation_nodes"] else "background"), file)
            read[file.stem] = {"source_id": row["id"], "lines": count, "links": links, "scope": row["review_scope"],
                               "routes": row["computation_nodes"]}
            for node_id in row["computation_nodes"]:
                expected_routes.setdefault(node_id, set()).add(row["id"])
    table = {}
    for line in (root / NOTE).read_text(encoding="utf8").splitlines():
        match = re.fullmatch(r"\| \[(\d{3})\]\(https://github\.com/openai/math/blob/([0-9a-f]{40})/lean/docs/\1\.md\) \| (.+?) \| (.+) \|", line)
        if match:
            require(match[1] not in table and match[2] == manifest["revision"], "family link")
            routes = [] if match[3] == "Background" else match[3].split(", ")
            table[match[1]] = (routes, match[4])
    require(table == {key: (item["routes"], item["scope"]) for key, item in read.items()}, "family reading table")
    catalog_path = "experiments/computation/computation_program_valuable_papers.jsonl"
    catalog = next(row for row in sources if row["path"] == catalog_path)
    families = {}
    for line in source_bytes(catalog).splitlines():
        entry = json.loads(line)
        tag = re.match(r"oai_math_(\d{3})_", entry["id"])
        if tag:
            require(tag[1] not in families, "repeated family in paper-routing catalog")
            families[tag[1]] = entry["has_lean4"]
    available = {Path(k).stem for k in git_entries}
    overlap = sorted(available.intersection(families))
    require(len(families) == 88 and len(overlap) == 78 and all(
        flag == (key in available) for key, flag in families.items()), "paper-routing catalog overlap")
    require(len(git_entries) == manifest["document_count"] == 248 and
            git_hash("tree", b"".join(git_entries[k] for k in sorted(git_entries))) == manifest["tree_sha1"],
            "complete published document tree")
    actual_routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get("openai_math_documents")
        if route:
            require(route["receipt"] == RECORD and route["authority_effect"] == "None"
                    and route["review_note"] == NOTE and NOTE in node["review_notes"], node["id"])
            actual_routes[node["id"]] = set(route["source_refs"])
    require(expected_routes == actual_routes, "reviewed documents routed to DAG")
    return {
        "authority_effect": "None", "revision": manifest["revision"], "tree_sha1": manifest["tree_sha1"],
        "reviewed": read, "indexed_document_links": indexed_links, "local_comparator_targets": targets,
        "paper_routing_comparison": {"source_id": catalog["id"], "sha256": catalog["sha256"],
                                     "numbered_with_scope_doc": overlap,
                                     "numbered_without_scope_doc": sorted(families.keys() - available)},
        "factoring_imports": factoring_imports(checkout / "lean"),
        "local_sha256": {p: sha((root / p).read_bytes()) for p in [MANIFEST, NOTE, CHECKER, LEAN, RUST]},
    }


def native(root):
    host = root.parents[1]
    rust_controls(RUST, TESTS)
    return {
        "lean": subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip(),
        "lean_axioms": lean_dependencies(LEAN, "ComputationReview.FactorOutput", [n.rsplit(".", 1)[1] for n in THEOREMS], host),
        "rust": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
        "rust_tests": TESTS,
    }


def validate(root, graph, sources):
    out = json.loads((root / RECORD).read_bytes())
    require(out["inputs"] == inspect(root, graph, sources), "OpenAI source and target comparison")
    require(set(out["native"]["lean_axioms"]) == set(THEOREMS) and out["native"]["rust_tests"] == TESTS,
            "factor output replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    out = {"inputs": inspect(ROOT, graph, sources), "native": native(ROOT)}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(out == json.loads((ROOT / RECORD).read_bytes()), "OpenAI scope review differs")
    print(f"{len(out['inputs']['reviewed'])}/248 OpenAI scope documents read, "
          f"{len(out['inputs']['local_comparator_targets'])} distinct Comparator targets indexed across the directory. "
          "Three local Lean theorems and two Rust tests checked.")


if __name__ == "__main__":
    main()
