"""Cross-check the Stage 29 index and the computation claims about point observations."""
import argparse
from collections import Counter
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess

from check_eth_statements import checked
from check_lean_package import ROOT, require
from check_reader_sources import git_tree
from check_stack_projection import lean_dependencies, rust_controls

STAGE = "dag/derivations/29_computation/README.md"
STAGE_NOTE = "derivations/stage_29_review.md"
POINT_NOTE = "derivations/point_observations.md"
RECORD = "derivations/stage_and_relabeling_evidence.json"
LOCAL_LEAN = "code/Relabeling.lean"
LOCAL_RUST = "code/relabeling.rs"
POINT_MODULES = ["PresentationTransportBoundary", "FiniteRelabelingWords", "FiniteRelabelingCongruence",
                 "R7NativeBoundary", "R7DisjointInterchange"]
POINT_NODES = ["CMP-003","CMP-004","CMP-007","CMP-008","CMP-012","CMP-013","CMP-020","CMP-021"]
DECLARATIONS = ["swap_twice", "determines_iff", "swap_preserves_report"]
TESTS = ["coarsening_collapses_maps_even_with_every_point_queried",
         "disjoint_occurrences_keep_offsets_and_a_reused_offset_fails",
         "exact_images_partition_permutations_by_unseen_factorial"]
# Each number names one existing local computation card, never an automatic dependency.
ROUTES = {
    "DER-182":[7], "DER-183":[4,6], "DER-184":[4,10], "DER-185":[6,17], "DER-186":[5,7],
    "DER-187":[7,10], "DER-188":[11,12], "DER-189":[8,9], "DER-190":[8,9,27],
    "DER-191":[13,14,15,17], "DER-192":[15,16], "DER-193":[18], "DER-194":[25],
    "DER-363":[9,13], "OWE-119":[13], "OWE-4075":[9], "OWE-4076":[9], "OWE-4077":[9],
    "OWE-4078":[9], "DER-11000":[16,18], "DER-12900":[7,13,15], "DER-12901":[18],
    "DER-12902":[14,15], "OWE-4264":[9], "OWE-9000":[16,18], "OWE-10900":[7,15],
    "DER-44977":[9,16], "DER-44978":[9,16], "DER-44979":[9,16,18], "DER-44980":[18],
    "DER-44981":[17], "DER-44982":[16,18], "DER-44983":[16,18], "DER-44984":[13,18],
    "DER-44985":[9,13], "DER-44986":[10,16], "DER-44987":[17], "DER-44988":[9,18],
    "DER-44989":[13,18], "DER-44990":[9,19], "DER-44991":[16,18], "DER-44992":[20,22],
}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()


class PinnedFiles:
    def __init__(self, repo, revision):
        self.repo = repo
        self.tree = git_tree(repo, revision)
        self.cache = {}

    def fetch(self, paths):
        names = sorted(set(paths) - self.cache.keys())
        if not names:
            return
        ids = [self.tree[name] for name in names]
        raw = subprocess.check_output(["git","-C",str(self.repo),"cat-file","--batch"],
                                      input=("\n".join(ids)+"\n").encode())
        stream = BytesIO(raw)
        for name, oid in zip(names, ids):
            actual, kind, length = stream.readline().split()
            require((actual.decode(),kind) == (oid,b"blob"),name)
            data = stream.read(int(length))
            require(len(data) == int(length) and stream.read(1) == b"\n",name)
            self.cache[name] = data
        require(stream.read() == b"","unexpected trailing Git data")

    def __getitem__(self, path):
        self.fetch([path])
        return self.cache[path]


def full_row(row, note):
    lines = checked(row).decode("utf-8-sig").splitlines()
    require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1,len(lines)]]
            and note in row["review_notes"],row["path"])
    return lines


def field(lines, prefix):
    matches = [line[len(prefix):] for line in lines if line.startswith(prefix)]
    require(len(matches) == 1,prefix)
    return matches[0]


def quoted(text):
    return re.findall(r"\x60([^\x60]+)\x60",text)


def declaration_receipt(archive, artifacts):
    path = artifacts.get("receipt_json")
    if not path:
        require(not artifacts.get("lean_theorems"),"declarations with no receipt")
        return None
    record = json.loads(archive[path])
    expected = {**record["import_closure"],record["source"]:record["source_sha256"]}
    archive.fetch(expected)
    require(record["verified"] is True and record["toolchain"] == "leanprover/lean4:v4.33.0"
            and record["source"] == artifacts["lean_file"]
            and all(digest(archive[name]) == value for name,value in expected.items()),path)
    deps = record["dependencies"]
    require(set(deps) == set(artifacts["lean_theorems"]) and len(deps) == record["theorems_checked"],path)
    return {"path":path,"sha256":digest(archive[path]),"source":record["source"],
            "source_sha256":record["source_sha256"],"import_closure":record["import_closure"],
            "declarations_checked":len(deps),"axioms":sorted({a for xs in deps.values() for a in xs})}


def stage_index(archive, guide, row):
    lines = full_row(row,STAGE_NOTE)
    require(checked(row) == archive[STAGE],STAGE)
    nodes = {n["id"]:n for n in guide["nodes"]}
    listed = [(i, m[1], m[2]) for i,l in enumerate(lines)
              if (m := re.fullmatch(r"### \x60((?:DER|OWE)-\d+)\x60 · (.+)",l))]
    referring = {i for i,n in nodes.items() if any(path.startswith("dag/derivations/29_computation/")
                 for path in n["artifacts"].get("doc_refs",[]))}
    require(referring == ROUTES.keys(),"folder dossier references")
    primary = {}
    edge_kinds = Counter()
    for ix,(start,key,title) in enumerate(listed):
        end = listed[ix+1][0] if ix+1<len(listed) else len(lines)
        section = lines[start+1:end]
        node = nodes[key]
        a = node["artifacts"]
        require(key not in primary and title == node["title"],key)
        metadata = quoted(field(section,"- **Code**: "))
        require(metadata[:3] == [node["code"],node["bucket"],node["status_detail"]]
                and quoted(field(section,"  *Terms required*: ")) == node["holds_on"],key)
        statement = node["statement"]
        require(section.count("  "+statement) == 1 and "\n".join(section).count(statement) == 2,key)
        require([int(m[1]) for line in section if (m:=re.match(r"- \*\*(\d+)\.",line))]==[1,2,3,4,5],key)
        found = [(m[1],m[2],m[3],m[4]) for line in section if (m:=re.fullmatch(
            r"  - \x60([^\x60]+)\x60 \(\x60([^\x60]+)\x60\) via \x60([^\x60]+)\x60 \(.*?\) — \*(.*?)\*",line))]
        edges = [e for e in guide["edges"] if e["to"]==key]
        require(sorted(found) == sorted((e["from"],nodes[e["from"]]["bucket"],e["kind"],e["note"])
                                         for e in edges),key)
        edge_kinds.update(e["kind"] for e in edges)
        names = a.get("lean_theorems",[])
        display = field(section,f"  - **Lean 4.33.0 declarations ({len(names)})**: ")
        displayed = quoted(display)
        resolved = [e["from"] for e in edges if e["kind"]=="extends_to"] if node["status_detail"]=="DISCHARGED_PROOF_OBLIGATION" else []
        if resolved:
            require(not names and displayed==resolved and "none on historical obligation node" in display,key)
        else:
            require(displayed == names[:25] and (len(names)<=25 or f"({len(names)} total declarations)" in display),key)
        checks = a.get("rust_checks",[])
        docs = a.get("doc_refs",[])
        require(quoted(field(section,f"  - **Executable Rust checks ({len(checks)})**: ")) == (resolved or checks)
                and quoted(field(section,"  - **Dossier / source references**: ")) == docs,key)
        receipt_line = field(section,"  - **Lean verification receipt**: ")
        if resolved:
            require(not a.get("receipt_json") and "see discharging node(s)" in receipt_line and
                    re.findall(r"(?:DER|OWE)-\d+",receipt_line)==resolved,key)
        else:
            require(quoted(receipt_line) == [a.get("receipt_json") or "none"],key)
        require(all(p in archive.tree for p in checks+docs),key)
        gate = quoted(field(section,"  - **Gated execution status & receipt**: "))[0]
        primary[key] = {"lines":[start+1,end],"status_detail":node["status_detail"],"holds_on":node["holds_on"],
                        "incoming":[[e["from"],e["kind"]] for e in edges],"receipt":declaration_receipt(archive,a),
                        "rust_checks":checks,"gate_displayed":gate}
    successors = {}
    for key in ["OWE-51","OWE-52","OWE-54","OWE-62","OWE-119","OWE-4076","OWE-9000","OWE-10900"]:
        ids = [e["from"] for e in guide["edges"] if e["to"] == key and e["kind"] == "extends_to"]
        successors[key] = {"status":nodes[key]["status_detail"],
                           "resolving_statements":{i:nodes[i]["statement"] for i in ids}}
    return {"source":row["id"],"sha256":row["sha256"],"total_references_printed":int(re.search(
            r"Total Referencing DAG Claims\*\*: (\d+)", "\n".join(lines[:10]))[1]),
            "primary":primary,"incoming_edge_kinds":dict(edge_kinds),"reading_routes":{k:[f"CMP-{i:03}" for i in v]
            for k,v in ROUTES.items()},"additional_references":sorted(referring-primary.keys()),
            "resolving_nodes":successors}


def imported_modules(raw):
    return [(line,m[1]) for line,s in enumerate(raw.decode("utf-8-sig").splitlines(),1)
            if (m:=re.fullmatch(r"import ([\w.]+)",s))]


def source_path(mod):
    return "lean4/"+mod.replace(".","/")+".lean"


def point_sources(archive, rows):
    summaries = {}
    todo = {"Computation."+x for x in POINT_MODULES}
    while todo:
        archive.fetch(source_path(m) for m in todo)
        added = set()
        for mod in sorted(todo):
            path = source_path(mod)
            raw = archive[path]
            deps = imported_modules(raw)
            require(sum(s.startswith("import ") for s in raw.decode().splitlines()) == len(deps),path)
            summaries[mod] = {"path":path,"sha256":digest(raw),"git_blob":archive.tree[path],
                              "imports":[{"line":i,"module":d} for i,d in deps]}
            if mod.removeprefix("Computation.") in POINT_MODULES:
                row = rows[path]
                full_row(row,POINT_NOTE)
                require(checked(row)==raw,path)
                summaries[mod]["source_id"] = row["id"]
                summaries[mod]["printed_declarations"] = re.findall(r"^#print axioms (\S+)",raw.decode(),re.M)
            added.update(d for _,d in deps)
        todo = added-summaries.keys()
    return summaries


def bindings(root, graph, sources):
    archive = PinnedFiles(graph["source_root"],graph["guide"]["repository_revision"])
    guide = archive[graph["guide"]["path"]]
    require(digest(guide) == graph["guide"]["sha256"],"guide")
    rows = {r["path"]:r for r in sources}
    stage = stage_index(archive,json.loads(guide),rows[STAGE])
    point = point_sources(archive,rows)
    packet = rows["experiments/computation/from_u0_to_computation/packets/from_u0_to_computation_packet.json"]
    context = json.loads(checked(packet))
    refs = [rows[source_path("Computation."+m)]["id"] for m in POINT_MODULES]
    local = {n["id"]:n for n in graph["nodes"]}
    for group,targets,ids,note in [
            ("point_observations",POINT_NODES,refs,POINT_NOTE),
            ("stage_29",sorted({n for values in stage["reading_routes"].values() for n in values}),
             [rows[STAGE]["id"]],STAGE_NOTE)]:
        for n in targets:
            entry = local[n]["supplemental_evidence"][group]
            require(entry["source_refs"]==ids and set(ids)<=set(local[n]["source_refs"]) and entry["authority_effect"]=="None"
                    and entry["review_note"]==note and entry["receipt"]==RECORD,n)
            if group=="stage_29":
                require(entry["claims"] == [k for k,v in stage["reading_routes"].items() if n in v],n)
    ledger = [json.loads(l) for l in (root/graph["import_ledger"]).read_bytes().splitlines()]
    for mod in POINT_MODULES:
        path = source_path("Computation."+mod)
        source = rows[path]
        actual = sorted((e for e in ledger if e["source_path"]==path),key=lambda e:e["line"])
        imports = point["Computation."+mod]["imports"]
        require([(e["line"],e["module"]) for e in actual] == [(v["line"],v["module"]) for v in imports],path)
        for e in actual:
            target = source_path(e["module"])
            require(e["source_id"]==source["id"] and e["authority_effect"]=="None" and e["review_note"]==POINT_NOTE,path)
            if target in rows:
                require(e["resolved_source_id"]==rows[target]["id"],target)
            else:
                require(e["resolved_source_id"] is None and e["external_binding"]["path"]==target and
                        e["external_binding"]["revision"]==graph["guide"]["repository_revision"],target)
    historical = ["dag/derivations/owe_350_r7_presentation_paths/"+p+".md" for p in
                  ["campaign","native_boundary","disjoint_interchange"]]
    archive.fetch(historical)
    files = [POINT_NOTE,STAGE_NOTE,LOCAL_LEAN,LOCAL_RUST,"code/check_stage_and_relabeling.py",
             "code/check_stack_projection.py","code/check_lean_package.py"]
    return {"authority_effect":"None","guide_revision":graph["guide"]["repository_revision"],
            "stage_index":stage,"point_import_closure":point,
            "atlas_packet":{"id":packet["id"],"sha256":packet["sha256"],"revision":context["snapshot_revision"],
                            "missing_evidence_warnings":context["missing_evidence_warnings"],"omitted":context["omitted_count"]},
            "historical_reports":{p:digest(archive[p]) for p in historical},
            "local_sha256":{p:digest((root/p).read_bytes()) for p in files}}


def native(graph):
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean","--version"],cwd=host,encoding="utf8").strip()
    require((host/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0"
            and version == json.loads((ROOT/graph["prediction_history_evidence"]).read_bytes())["lean_version"],version)
    axioms = lean_dependencies(LOCAL_LEAN,"ComputationReview.Relabeling",DECLARATIONS,host)
    rust_controls(LOCAL_RUST,TESTS)
    return {"lean":version,"axioms":axioms,"local_imports":["implicit Init","Rust standard library"],
            "rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),"rust_tests":TESTS}


def validate(root, graph, sources):
    record = json.loads((root/RECORD).read_bytes())
    require(graph["stage_and_relabeling_evidence"] == RECORD and record["inputs"] == bindings(root,graph,sources),RECORD)
    actual = record["native"]
    require(actual["rust_tests"]==TESTS and list(actual["axioms"])==["ComputationReview.Relabeling."+n for n in DECLARATIONS]
            and all(set(v)<={"propext","Quot.sound"} for v in actual["axioms"].values()),RECORD)
    return record


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    record = {"inputs":bindings(ROOT,graph,sources),"native":native(graph)}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(record,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    require(validate(ROOT,graph,sources)==record,"stored result differs")
    print("Compared the Stage 29 records and their receipts, the relabeling sources, three Lean proofs and three Rust checks.")
