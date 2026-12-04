"""Domain checks for weight profiles."""
from collections import Counter
from custody import digest
from custody import require
from published import PUBLISHED as ROOT
from support.external_imports import checked_text
import ast
import json
import re


NOTE = "derivations/weight_profiles.md"


RECORD = "derivations/weight_profile_evidence.json"


LEAN = "code/WeightProfile.lean"


RUST = "code/weight_profile.rs"


PROOFS = ["words_complete", "words_unique", "bucket_step", "full_profile", "recover_profile",
          "equal_totals_distinct_size_one", "patch_profiles"]


TESTS = ["affine_plane_patch_weights", "all_predicates_and_masks", "all_simple_graphs_through_five_vertices",
         "same_total_can_hide_different_profiles"]


FILES = [LEAN, RUST, "code/check_weight_profiles.py", "code/check_stack_projection.py",
         "code/check_lean_package.py", "code/external_imports.py"]


EXTERNAL = "experiments/anthropic_math_ideas/"


MARKERS = ("sorry", "sorryAx", "admit", "axiom", "native_decide", "ofReduceBool", "ofReduceNat",
           "trustCompiler", "unsafe", "implemented_by", "extern", "opaque")


MARKER = re.compile(r"\b(" + "|".join(MARKERS) + r")\b")


TARGETS = {"CMP-013", "CMP-015", "CMP-016", "CMP-018", "CMP-022", "CMP-028", "CMP-029"}


def publication_index(rows):
    index = rows[EXTERNAL + "eth/proof/PaperIndex.lean"]
    printer = rows[EXTERNAL + "eth/scripts/PrintAxiomsIndex.lean"]
    lines = checked_text(index).splitlines()
    aliases = []
    groups = {}
    for line_no, line in enumerate(lines, 1):
        heading = re.fullmatch(r"/-! ## (.+?) -/", line)
        if heading:
            group = heading[1]
            groups[group] = {"line": line_no, "aliases": 0}
        if line.startswith("alias "):
            entry = re.fullmatch(r"alias (PaperIndex\.\S+) := (\S+)", line)
            require(entry is not None and groups, "unexpected alias on line " + str(line_no))
            aliases.append((entry[1], entry[2]))
            groups[group]["aliases"] += 1
    printer_lines = checked_text(printer).splitlines()
    printed = [line.removeprefix("#print axioms ") for line in printer_lines if line.startswith("#")]
    require(printed == [a for a,_ in aliases] and len(set(printed)) == 493 and
            len({b for _,b in aliases}) == 493 and len(groups) == 28, "index and print orders differ")
    return {"aliases":len(aliases), "distinct_targets":len({b for _,b in aliases}),
            "print_requests_in_same_order":len(printed), "groups":groups,
            "index_source":index["id"], "printer_source":printer["id"]}


def external_scan(rows, root, graph):
    evidence = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    import_rows = [json.loads(l) for l in (root / evidence["imports"]).read_bytes().splitlines()]
    closure = {r["source_id"]:r["in_solution_closure"] for r in import_rows}
    result = {}
    for pkg in ("eth", "vp-vnp"):
        prefix = EXTERNAL + pkg + "/"
        modules = sorted((p,r) for p,r in rows.items() if p.startswith(prefix) and p.endswith(".lean"))
        census = []
        matches = []
        options = Counter()
        for path, row in modules:
            text = checked_text(row)
            in_closure = closure[row["id"]]
            census.append([path, row["sha256"], in_closure])
            for i,line in enumerate(text.splitlines(),1):
                for m in MARKER.finditer(line):
                    matches.append({"source":row["id"],"line":i,"marker":m[0],
                                    "whole_line_placeholder":line.strip() == "sorry",
                                    "in_solution_import_closure":in_closure})
                opt = re.match(r"^\s*set_option\s+(\S+)\s+(\S+)",line)
                if opt:
                    options[" ".join(opt.groups())] += 1
        holes = [h for h in matches if h["whole_line_placeholder"]]
        require(len(holes) == {"eth":2,"vp-vnp":5}[pkg] and
                all(h["source"] == rows[prefix+"Challenge.lean"]["id"] and
                    not h["in_solution_import_closure"] for h in holes), pkg + " challenge locations")
        result[pkg] = {"sources":len(census), "solution_import_closure":sum(c[2] for c in census),
                       "path_hash_closure_sha256":digest(json.dumps(census,ensure_ascii=False).encode()),
                       "raw_marker_occurrences":matches, "whole_line_placeholders":len(holes),
                       "line_initial_set_options":dict(sorted(options.items()))}
    return {"upstream":evidence["upstream"],"revision":evidence["revision"],"credit":evidence["credit"],
            "markers_including_comments":list(MARKERS), "packages":result, "eth_paper_index":publication_index(rows)}


def source_links(rows):
    return {p:{"id":r["id"], "sha256":r["sha256"], **r["weight_profile_reading"]}
            for p,r in rows.items() if "weight_profile_reading" in r}


def check_patch(rows):
    row = next(r for r in rows.values() if r["path"].endswith("/review_526_witnesses/check_526.py"))
    tree = ast.parse(checked_text(row))
    actual = next(ast.literal_eval(s.value) for s in tree.body if isinstance(s,ast.Assign)
                  and isinstance(s.targets[0],ast.Name) and s.targets[0].id == "PATCH")
    local = (ROOT / LEAN).read_text(encoding="utf8")
    listed = re.search(r"def patch : List \(Nat × Nat × Nat\) :=\s*(\[[\d\s,()\[\]]+\])",local)
    require(listed is not None and ast.literal_eval(listed[1]) == actual, "nine-port rows differ")
    return {"source":row["id"],"reports":len(actual),"boundary":[0,1,2],
            "accepted_codes":[79,432],"boundary_full_weights":[[3,5],[0,4]]}


def circuit_source(rows):
    path = EXTERNAL + "eth/proof/consequences/SizeCircuit/CircuitDefs.lean"
    row = rows[path]
    source = checked_text(row)
    block = source[source.index("def fullAdder ("):source.index("/-- **The circuit on n inputs")].rstrip()
    start = source.index("def sizeGates (")
    block += "\n\n" + source[start:source.index("\n\n",start)]
    declarations = re.findall(r"^(?:abbrev|def) (\w+)",block,re.M)
    require(declarations == ["fullAdder","halfAdder","AddState","addStep","addStart","added",
                             "compareGates","sizeGates"], "gate source boundaries")
    return row, block


def inputs(root, graph, rows):
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    import_rows = [json.loads(line) for line in (root / ext["imports"]).read_bytes().splitlines()]
    links = source_links(rows)
    reviewed_ids = {v["id"] for v in links.values()}
    imports = {r["source_id"]: {"module":r["module"], "imports":r["imports"],
               "in_solution_import_closure":r["in_solution_closure"]} for r in import_rows if r["source_id"] in reviewed_ids}
    return {"authority_effect":"None", "guide_revision":graph["guide"]["repository_revision"],"review_note":NOTE,
            "sources":links, "external_imports_for_reviewed_sources":imports, "external_source_scan":external_scan(rows,root,graph),
            "patch":check_patch(rows), "local_sha256":{f:digest((root/f).read_bytes()) for f in FILES}}


def validate(root, graph, inventory):
    rows = {r["path"]:r for r in inventory}
    record = json.loads((root / graph["weight_profile_evidence"]).read_bytes())
    for k,v in inputs(root,graph,rows).items():
        require(record[k] == v, "weight profile input " + k)
    circuit = record["size_circuit"]
    row, block = circuit_source(rows)
    require(circuit["source"] == row["id"] and circuit["source_sha256"] == row["sha256"] and
            circuit["definition_block_sha256"] == digest(block.encode()) and
            circuit["gate_length_widths"] == [1,256] and circuit["evaluated_input_widths"] == [1,8] and
            circuit["truth_table_rows"] == sum((n+3)*2**n for n in range(1,9)), "gate replay scope")
    proofs = record["axioms_by_declaration"]
    require(set(proofs) == {"ComputationReview.Weight."+n for n in PROOFS} and
            all(set(a) <= {"propext","Quot.sound"} for a in proofs.values()) and
            record["rust_tests"] == TESTS, "checks")
    linked = {n["id"]:n for n in graph["nodes"] if "weight_profile" in n.get("supplemental_evidence",{})}
    require(set(linked) == TARGETS, "DAG coverage")
    for key,n in linked.items():
        entry = n["supplemental_evidence"]["weight_profile"]
        require(entry["authority_effect"] == "None" and entry["receipt"] == RECORD and entry["review_note"] == NOTE,
                key)
    for path,binding in record["sources"].items():
        row = rows[path]
        require(all(any(x<=a<=b<=y for x,y in row["reviewed_ranges"]) for a,b in binding["spans"])
                and all(row["id"] in linked[n]["source_refs"] for n in binding["nodes"]), path)
    return len(proofs)
