"""Locate paper labels in the frozen ETH and VP/VNP Lean trees and trace their local imports."""
import argparse
from collections import defaultdict, deque
import hashlib
import json
import re
import subprocess

from check_eth_statements import checked
from check_lean_package import ROOT, require
from check_stack_projection import lean_dependencies, rust_controls


NOTE = "derivations/external_paper_routes.md"
RECORD = "derivations/external_paper_routes.json"
PROGRAM = "code/check_external_paper_routes.py"
LEAN = "code/SharedEdges.lean"
RUST = "code/shared_edges.rs"
THEOREMS = ["recover_report", "report_recover_iff", "unique_edges", "compact_domain_collision",
            "four_domains", "one_bit_insufficient", "two_bits_recover"]
NAMESPACE = "ComputationReview.SharedEdges"
TESTS = ["compact_cnf_word_omits_unused_variable", "shared_edges_and_compatible_rows_give_the_same_count"]
ETH = "experiments/anthropic_math_ideas/eth/"
VP = "experiments/anthropic_math_ideas/vp-vnp/"
README = ETH + "proof/README.md"
INDEX = ETH + "proof/PaperIndex.lean"
FULL = [README, ETH + "proof/consequences/FromPrinted/Circuits.lean",
        *(VP + "Paper/" + name + ".lean" for name in ["Universal", "Runnet", "Postpone", "Tower"])]
STATEMENTS = ["AppHalfPieces", "AppRunningTime", "AppVariables", "ClausesOccur", "MainTheoremForms",
              "PiecesCounted", "Printed", "VariablesFixedWidth"]
FULL.extend(ETH + "proof/statements/" + name + "Statement.lean" for name in STATEMENTS)
OCCURRENCE_DECLARATIONS = {
    "proof/rates/OccurM/TiedDefs.lean": ["OccurM.Prepares", "OccurM.TopOccur", "OccurM.TopOccurUnary"],
    "proof/rates/OccurM/Prep.lean": ["OccurM.prepares_rencC", "OccurM.prepares_renc", "OccurM.preparation", "ClausesOccur.someVariableOccurs"],
    "proof/rates/OccurM/Arith.lean": ["OccurM.shift_le", "OccurM.expClauses_le", "OccurM.steps_le"],
    "proof/rates/OccurM/ArithBack.lean": ["OccurM.back_le"],
    "proof/rates/OccurM/Top.lean": ["OccurM.after_front", "OccurM.topOccurOfTop"],
    "proof/rates/OccurM/Wrapper.lean": ["OccurM.wrapper_counts", "OccurM.everyWrapperCounts", "OccurM.everyWrapperCountsUnary"],
    "proof/rates/OccurM/AllOccur.lean": ["ClausesOccur.allOccurOfUnary"],
    "proof/rates/OccurM/Main.lean": ["OccurM.untie", "ClausesOccur.countsFromPieces", "ClausesOccur.countsUnaryFromPieces"],
    "proof/consequences/Occ/Main.lean": ["Occ.stSameAsFin", "Occ.stCountOcc", "Occ.stTimesFreeCert"],
}
FULL.extend(ETH + path for path in OCCURRENCE_DECLARATIONS if "/OccurM/" in path)
COMMAND = re.compile(r"^(?:(?:@\[[^\n]*?\]|private|public|protected|noncomputable|nonrec|unsafe|partial|local|scoped|meta)\s+)*"
                     r"(namespace|section|mutual|end|theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom|alias)\b"
                     r"(?:\s+([^\s(:={\[]+))?")
CODE_TOKEN = re.compile(r'''/-|--|'(?:\\.|[^'\\])'|"''')
BLOCK_TOKEN = re.compile(r"/-|-/")
STRING_TOKEN = re.compile(r'\\.|"')
PAPER_LABEL = re.compile(r"\*\*Paper:\s*(.+?)\*\*", re.S)


def lexical_lines(text):
    """Mask comments and string contents without moving lines; keep the spans of block comments."""
    masked, comments, depth, quoted, start = [], [], 0, False, 0
    for number, raw in enumerate(text.splitlines(), 1):
        code = []
        pos = 0
        while pos < len(raw):
            pattern = BLOCK_TOKEN if depth else STRING_TOKEN if quoted else CODE_TOKEN
            match = pattern.search(raw, pos)
            if not depth and not quoted:
                code.append(raw[pos:match.start()] if match else raw[pos:])
            if not match:
                break
            token = match[0]
            pos = match.end()
            if depth:
                depth += 1 if token == "/-" else -1
                if not depth:
                    comments.append((start, number))
            elif quoted:
                if token == '"':
                    quoted = False
            elif token == "--":
                break
            elif token == "/-":
                depth, start = 1, number
                code.append(" ")
            elif token == '"':
                quoted = True
                code.append(" ")
            else:
                code.append(" ")
        masked.append("".join(code))
    require(not depth and not quoted, "unclosed comment or string")
    return masked, comments


def declarations(masked):
    """Index written named commands; generated declarations require an elaborated environment."""
    scopes, namespaces = [], []
    for i, line in enumerate(masked, 1):
        m = COMMAND.match(line.lstrip())
        if not m:
            continue
        cmd, name = m[1], m[2] or ""
        if cmd in ("namespace", "section", "mutual"):
            scopes.append(cmd)
            if cmd == "namespace":
                namespaces.append(name)
        elif cmd == "end":
            if scopes and scopes.pop() == "namespace":
                namespaces.pop()
        elif name:
            fq = name[7:] if name.startswith("_root_.") else ".".join([*namespaces, name])
            yield i, cmd, fq


def reachable(graph, start):
    seen = {start}
    queue = [start]
    while queue:
        for module in graph[queue.pop()]:
            if module not in seen:
                seen.add(module)
                queue.append(module)
    return seen


def guide_groups(text, paths):
    groups = {}
    section = ""
    for i, line in enumerate(text.splitlines(), 1):
        if line.startswith("## "):
            section = line[3:].partition("/")[0]
        m = re.match(r"^- \x60([^\x60]+)\x60 \((\d+) files?\)", line)
        if m:
            folder = f"proof/{section}/{m[1]}/"
            count = sum(p.startswith(ETH + folder) and p.endswith(".lean") for p in paths)
            require(count == int(m[2]) and folder not in groups, (folder, count))
            groups[folder] = {"guide_line": i, "modules": count}
    return groups


def scan(package, ledger, rows):
    by_id = {r["id"]: r for r in rows.values()}
    by_module = {l["module"]: l for l in ledger if l["package"] == package}
    imports = {name: [i["module"] for i in mod["imports"] if i["module"] in by_module]
               for name, mod in by_module.items()}
    solution = reachable(imports, "Solution")
    require(solution == {n for n, m in by_module.items() if m["in_solution_closure"]}, package)
    symbols = defaultdict(list)
    labels = []
    index_closure = reachable(imports, "PaperIndex") if package == "eth" else set()
    for mod, record in sorted(by_module.items()):
        row = by_id[record["source_id"]]
        text = checked(row).decode("utf-8-sig")
        masked, comments = lexical_lines(text)
        names = list(declarations(masked))
        for line, kind, name in names:
            symbols[name].append((mod, line, kind))
        if mod != "PaperIndex" and not (package == "vp-vnp" and mod.startswith("Paper.")):
            continue
        lines = text.splitlines()
        # The printed labels in these sources are whole doc comments immediately above their declarations.
        attached = {line: (kind, name) for line, kind, name in names}
        section = ""
        for start, end in comments:
            body = "\n".join(lines[start-1:end])
            if mod == "PaperIndex":
                if heading := re.fullmatch(r"/-! ## (.*?) -/", body.strip()):
                    section = heading[1]
                if not body.startswith("/--"):
                    continue
                index_line = end + 1
                alias = re.fullmatch(r"alias\s+(\S+)\s*:=\s*(\S+)\s*", masked[index_line-1])
                require(section and alias, (mod, start))
                labels.append({"paper_section": section, "index_name": alias[1], "target": alias[2],
                               "index_lines": [start, index_line]})
            elif matches := PAPER_LABEL.findall(body):
                require(len(matches) == 1 and body.startswith("/--"), (mod, start))
                index_line = end + 1
                while index_line <= len(lines) and not masked[index_line-1].strip():
                    index_line += 1
                require(index_line in attached, (mod, start))
                kind, name = attached[index_line]
                labels.append({"paper_label": " ".join(matches[0].split()), "target": name, "module": mod,
                               "declaration_line": index_line, "kind": kind, "label_lines": [start, end]})
    for item in labels:
        occurrences = symbols[item["target"]]
        if package == "eth":
            visible = [o for o in occurrences if o[0] in index_closure]
            require(len(visible) == 1, (item["target"], visible))
            item["module"], item["declaration_line"], item["kind"] = visible[0]
            if hidden := [o[0] for o in occurrences if o[0] not in index_closure]:
                item["same_spelling_outside_index_imports"] = sorted(hidden)
        else:
            require((item["module"], item["declaration_line"], item["kind"]) in occurrences, item["target"])
    return by_module, imports, solution, labels


def module_routes(by_module, imports, labels):
    """One shortest local import path from a paper-facing declaration's module, with stable ties."""
    direct = defaultdict(list)
    for row in labels:
        direct[row["module"]].append(row["target"])
    queue = deque(sorted(direct))
    parents = {m: None for m in queue}
    while queue:
        parent = queue.popleft()
        for child in sorted(imports[parent]):
            if child not in parents:
                parents[child] = parent
                queue.append(child)
    modules = {}
    for name, data in sorted(by_module.items()):
        row = {"source_id": data["source_id"], "in_solution_imports": data["in_solution_closure"]}
        if name in direct:
            row["paper_entry_count"] = len(direct[name])
        elif name in parents:
            row["imported_by"] = parents[name]
        else:
            row["paper_route"] = "no_path_from_indexed_declaration_module"
        modules[name] = row
    return modules


def occurrence_declarations(rows):
    result = {}
    for path, names in OCCURRENCE_DECLARATIONS.items():
        row = rows[ETH + path]
        code, _ = lexical_lines(checked(row).decode("utf-8-sig"))
        for line, kind, name in declarations(code):
            if name in names:
                require(name not in result, name)
                result[name] = {"path": path, "source_id": row["id"], "sha256": row["sha256"],
                                "line": line, "kind": kind}
        require(all(name in result and result[name]["path"] == path for name in names), path)
    return result


def build(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    for path in FULL:
        r = rows[path]
        require(r["review_status"] == "reviewed_in_full" and r["reviewed_ranges"] == [[1, r["line_count"]]]
                and NOTE in r["review_notes"], path)
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    raw = (root / ext["imports"]).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ext["imports_sha256"], "package import ledger")
    ledger = [json.loads(line) for line in raw.splitlines()]
    packages = {}
    for package in ("eth", "vp-vnp"):
        by_module, imports, solution, labels = scan(package, ledger, rows)
        require(len(labels) == {"eth": 493, "vp-vnp": 105}[package], package)
        modules = module_routes(by_module, imports, labels)
        packages[package] = {"modules": modules, "paper_entries": labels,
                             "direct_entry_modules": sum("paper_entry_count" in v for v in modules.values()),
                             "reachable_via_imports_only": sum("imported_by" in v for v in modules.values()),
                             "without_entry_route": sum("paper_route" in v for v in modules.values()),
                             "entries_outside_solution_imports": sum(e["module"] not in solution for e in labels)}
    guide = checked(rows[README]).decode("utf-8-sig")
    groups = guide_groups(guide, rows)
    require(len(groups) == 62 and sum(r["modules"] for r in groups.values()) == 1014, README)
    return {"authority_effect": "None", "credit": ext["credit"], "upstream_revision": ext["revision"],
            "import_ledger_sha256": ext["imports_sha256"], "readme_source": rows[README]["id"],
            "eth_paper_index_source": rows[INDEX]["id"], "eth_directory_guide": groups,
            "occurrence_declarations": occurrence_declarations(rows),
            "full_reading_sources": {p: rows[p]["sha256"] for p in FULL},
            "local_sha256": {p: hashlib.sha256((root / p).read_bytes()).hexdigest()
                             for p in [NOTE, LEAN, RUST, PROGRAM]},
            "packages": packages}


def validate(root, graph, sources):
    expected = build(root, graph, sources)
    record = json.loads((root / RECORD).read_bytes())
    native = record.pop("native")
    require(graph["external_paper_routes"] == RECORD and record == expected, RECORD)
    version = json.loads((root / graph["prediction_history_evidence"]).read_bytes())["lean_version"]
    axioms = {NAMESPACE + "." + n: [] for n in THEOREMS}
    for n in ("compact_domain_collision", "four_domains", "two_bits_recover"):
        axioms[NAMESPACE + "." + n] = ["propext"]
    axioms[NAMESPACE + ".one_bit_insufficient"] = ["Quot.sound", "propext"]
    require(native["lean"] == version and native["axioms"] == axioms and native["rust_tests"] == TESTS, "native receipt")
    for node in graph["nodes"]:
        if node["id"] in {"CMP-011", "CMP-013", "CMP-018", "CMP-019", "CMP-028", "CMP-029"}:
            link = node["supplemental_evidence"]["external_paper_routes"]
            require(link["receipt"] == RECORD and link["review_note"] == NOTE and link["authority_effect"] == "None"
                    and bool(link["scope"]) and set(link["source_refs"]) <= set(node["source_refs"]), node["id"])
    return {**expected, "native": native}


def native_replay(root):
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean toolchain pin")
    axioms = lean_dependencies(LEAN, NAMESPACE, THEOREMS, host)
    rust_controls(RUST, TESTS)
    return {"lean": subprocess.check_output(["lean", "--version"], cwd=host, text=True).strip(), "axioms": axioms,
            "rust": subprocess.check_output(["rustc", "--version"], text=True).strip(), "rust_tests": TESTS}


def describe(record, module):
    package, name = module.split(":", 1)
    pkg = record["packages"][package]
    path = [name]
    row = pkg["modules"][name]
    while "imported_by" in row:
        path.append(row["imported_by"])
        row = pkg["modules"][path[-1]]
    return {"source_id": pkg["modules"][name]["source_id"], "in_solution_imports": pkg["modules"][name]["in_solution_imports"],
            "entry_to_module": list(reversed(path)) if "paper_entry_count" in row else [],
            "entries_at_start": [r for r in pkg["paper_entries"] if r["module"] == path[-1]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", action="store_true")
    mode.add_argument("--replay", action="store_true", help="re-run the local Lean and Rust checks")
    mode.add_argument("--module", help="show one import route, e.g. eth:FromPrinted.Circuits")
    mode.add_argument("--claim", help="look up a paper label, index name or declaration by case-insensitive substring")
    args = parser.parse_args()
    if args.module:
        print(json.dumps(describe(json.loads((ROOT/RECORD).read_bytes()), args.module), ensure_ascii=False, indent=2))
    elif args.claim:
        saved = json.loads((ROOT / RECORD).read_bytes())
        needle = args.claim.casefold()
        hits = [{"package": package, "source_id": data["modules"][e["module"]]["source_id"],
                 "in_solution_imports": data["modules"][e["module"]]["in_solution_imports"], **e}
                for package, data in saved["packages"].items() for e in data["paper_entries"]
                if any(needle in e.get(k, "").casefold() for k in ("target", "index_name", "paper_label", "paper_section"))]
        print(json.dumps(hits, indent=2, ensure_ascii=False))
    else:
        graph = json.loads((ROOT/"computation_dag.json").read_bytes())
        sources = [json.loads(row) for row in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
        if args.record:
            result = {**build(ROOT, graph, sources), "native": native_replay(ROOT)}
            (ROOT/RECORD).write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                                     encoding="utf8", newline="\n")
        record = validate(ROOT, graph, sources)
        if args.replay:
            require(native_replay(ROOT) == record["native"], "replayed native result differs")
        for key, value in record["packages"].items():
            print(key, len(value["modules"]), "modules,", len(value["paper_entries"]), "entries,",
                  value["direct_entry_modules"], "direct,", value["reachable_via_imports_only"], "through imports,",
                  value["without_entry_route"], "outside these routes,", value["entries_outside_solution_imports"],
                  "entries outside Solution imports")
