"""Domain checks for vp clause sum."""
from custody import require
from support.eth_statements import checked
import hashlib
import json


ROOT_PATH = "experiments/anthropic_math_ideas/vp-vnp/"


MODULES = ["Nc/PermCoeff","Paper/Ryser","Paper/Grids","Paper/HcGrid","Paper/Fields",
           "Paper/Transfer","Paper/LowDeg","Paper/LowDegChains","Nc/PermValiant",
           "Nc/Rate/Transfer","Nc/Rate/Circuit","Nc/Rate/Defs"]


UPSTREAM = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


NOTE = "derivations/vp_clause_sum.md"


RECORD = "derivations/vp_clause_sum_evidence.json"


LEAN = "code/ClauseSum.lean"


RUST = "code/vp_clause_sum.rs"


NODES = ["CMP-015","CMP-018","CMP-028","CMP-029"]


CUT_NOTE = "derivations/cut_threshold.md"


CUT_LEAN = "code/CutThreshold.lean"


CUT_RUST = "code/cut_threshold.rs"


CUT_SOURCES = ["experiments/computation/p_vs_np_and_eth_from_genesis.md",
               "experiments/computation/from_u0_to_computation/sources/p_vs_np_and_eth_from_genesis.md"]


CUT_NODES = ["CMP-013","CMP-015","CMP-018","CMP-019","CMP-029"]


def bindings(root, graph, rows):
    by_path = {r["path"]:r for r in rows}
    imports = {v["source_id"]:v for l in (root/"derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (v:=json.loads(l))["package"] == "vp-vnp"}
    sources = {}
    refs = []
    for mod in MODULES:
        path = ROOT_PATH+mod+".lean"
        r = by_path[path]
        text = checked(r).decode("utf-8-sig").splitlines()
        rev = r["git_snapshot"]
        deps = imports[r["id"]]
        require(rev["revision"] == UPSTREAM and deps["in_solution_closure"] and
                [(i,l[7:]) for i,l in enumerate(text,1) if l.startswith("import ")] ==
                [(v["line"],v["module"]) for v in deps["imports"]],path)
        require(r["review_status"] == "reviewed_in_full" and r["reviewed_ranges"] == [[1,len(text)]]
                and NOTE in r["review_notes"],path)
        sources[mod] = {"id":r["id"],"sha256":r["sha256"],"blob":rev["blob"],"lines":[1,len(text)],
                        "imports":deps["imports"],"in_solution_closure":True}
        refs.append(r["id"])
    for key in NODES:
        n = next(n for n in graph["nodes"] if n["id"] == key)
        entry = n["supplemental_evidence"]["vp_clause_sum"]
        require(entry["source_refs"] == refs and set(refs) <= set(n["source_refs"]) and
                entry["authority_effect"] == "None" and entry["review_note"] == NOTE and entry["receipt"] == RECORD,key)
    manuscripts = {}
    for path in CUT_SOURCES:
        row = by_path[path]
        lines = checked(row).decode("utf-8-sig").splitlines()
        require(row["reviewed_ranges"] == [[1,len(lines)]] and row["review_status"] == "reviewed_in_full"
                and CUT_NOTE in row["review_notes"],path)
        manuscripts[path] = {"id":row["id"],"sha256":row["sha256"],"lines":[1,len(lines)]}
    require(len({v["sha256"] for v in manuscripts.values()}) == 1,"retained copies")
    manuscript_ids = [v["id"] for v in manuscripts.values()]
    for key in CUT_NODES:
        node = next(n for n in graph["nodes"] if n["id"] == key)
        entry = node["supplemental_evidence"]["cut_threshold"]
        require(entry["source_refs"] == manuscript_ids and set(manuscript_ids) <= set(node["source_refs"])
                and entry["authority_effect"] == "None" and entry["review_note"] == CUT_NOTE and entry["receipt"] == RECORD,key)
    files = [NOTE,LEAN,RUST,CUT_NOTE,CUT_LEAN,CUT_RUST,"code/check_vp_clause_sum.py","code/check_stack_projection.py"]
    return {"authority_effect":"None","upstream_revision":UPSTREAM,
            "credit":"Claude (Anthropic), Apache-2.0","sources":sources,
            "retained_manuscript":{"author":"Jeremy H. Carroll","license":"CC-BY-4.0","copies":manuscripts},
            "local_sha256":{p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in files}}
