"""Domain checks for stage and relabeling."""
from collections import Counter
from custody import digest
from custody import require
from support.eth_statements import checked
from support.stage_and_relabeling import PinnedFiles
from support.stage_and_relabeling import declaration_receipt
import json
import re


STAGE = "dag/derivations/29_computation/README.md"


STAGE_NOTE = "derivations/stage_29_review.md"


POINT_NOTE = "derivations/point_observations.md"


RECORD = "derivations/stage_and_relabeling_evidence.json"


LOCAL_LEAN = "code/Relabeling.lean"


LOCAL_RUST = "code/relabeling.rs"


POINT_MODULES = ["PresentationTransportBoundary", "FiniteRelabelingWords", "FiniteRelabelingCongruence",
                 "R7NativeBoundary", "R7DisjointInterchange"]


POINT_NODES = ["CMP-003","CMP-004","CMP-007","CMP-008","CMP-012","CMP-013","CMP-020","CMP-021"]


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
