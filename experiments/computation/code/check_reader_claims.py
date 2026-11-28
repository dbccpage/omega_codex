"""Trace obligation names in the five reader digests and replay the coloring-witness comparison."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_eth_statements import checked
from check_lean_package import ROOT, lean, require
from check_reach_witnesses import lean_modules
from check_stack_projection import rust_controls
from check_stage_and_relabeling import PinnedFiles, declaration_receipt, digest

RECORD = "derivations/reader_claims.json"
NOTE = "derivations/reader_claims.md"
LEAN = "code/ColouringWitnesses.lean"
RUST = "code/colouring_witnesses.rs"
NAMES = ["both_proper", "same_pins", "distinct_witnesses", "count_per_pin_assignment", "repeated_edges"]
TESTS = ["each_mixed_assignment_has_two_completions", "names_of_auxiliary_vertices_control_multiplicity"]
INTAKE = "experiments/z_jhc/_encyclopedia_intake/"
MODULE = "lean4/Computation/SATGraphGadgets.lean"
TABLEAU = "lean4/Computation/LocalTableau.lean"
RESOLUTIONS = {"OWE-18": "DER-14801", "OWE-19": "DER-14850", "OWE-43": "DER-16115"}
TARGETS = ["CMP-004", "CMP-008", "CMP-010", "CMP-013", "CMP-015", "CMP-016", "CMP-018"]
OBLIGATION = re.compile(r"(?<![\w-])OWE-\d+(?![\w-])", re.I)


def compare_readers(entries, rows, archives):
    readers = {letter: checked(rows[INTAKE+"reader_"+letter+".md"]).decode("utf-8-sig").splitlines()
               for letter in "ABCDE"}
    summary = {letter: Counter() for letter in readers}
    missing = []
    for e in entries:
        archive = archives[e["revision"]]
        path = e["canonical_path"]
        require(archive.tree[path] == e["git_blob"], path)
        original = archive[path].decode("utf-8-sig")
        a, b = e["lines"]
        block = readers[e["reader"]][a-1:b]
        values = {}
        for line in block:
            match = re.fullmatch(r"- (statement|scope|depends_on|gap): (.+)", line)
            if match:
                require(match[1] not in values, path)
                values[match[1]] = match[2]
        require(list(values) == ["statement", "scope", "depends_on", "gap"], path)
        listed = set(OBLIGATION.findall(" ".join(values.values()).upper()))
        original_ids = set(OBLIGATION.findall(original.upper()))
        stats = summary[e["reader"]]
        stats.update(cards=1, fields=len(values), distinct_ids_per_card=len(listed),
                     in_same_source=len(listed & original_ids))
        for key in sorted(listed-original_ids):
            missing.append({"id":key, "reader":e["reader"], "lines":[a,b], "source":path, "blob":e["git_blob"]})
    require([item["id"] for item in missing] == ["OWE-6399", "OWE-203", "OWE-05"], "explicit obligation spellings")
    return {"by_reader": summary, "names_absent_as_standalone_ids":missing}


ACCOUNTS = ["chatgpt_vs_jeremy_what_is_a_computation", "classical_computation_definitions", "deepseek",
            "fugu", "gemini_carbon_high"]
ACCOUNTS_NOTE = "derivations/five_computation_accounts.md"


def original_accounts(root, graph, rows, entries, archives):
    texts = {}
    for stem in ACCOUNTS:
        name = "experiments/z_jhc/"+stem+".md"
        row = rows[name]
        entry, = (e for e in entries if e["canonical_path"]==name)
        raw = checked(row)
        require(entry["reader"]=="E" and raw==archives[entry["revision"]][name]
                and row["review_status"]=="reviewed_in_full" and ACCOUNTS_NOTE in row["review_notes"]
                and row["reviewed_ranges"]==[[1,len(raw.decode("utf-8-sig").splitlines())]],name)
        texts[name] = {"sha256":digest(raw),"reader_lines":entry["lines"],"revision":entry["revision"],
                       "git_blob":entry["git_blob"]}
    owners = ["lean4/Research/UnnamedStructure/C2/UnnamedStructure.lean",
              "lean4/WitnessedDifference/PointedInitiality.lean", "lean4/Research/UnnamedStructure/C6/Rebuild.lean",
              "experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/QuantumCircuitBridge.lean"]
    sources = {k:checked(rows[k]) for k in owners}
    require(b"def orient (p : U0) (a : p.H) : PtdRel" in sources[owners[0]] and
            b"theorem occurrence_iff_ends {X : Type} [DecidableEq X]" in sources[owners[0]] and
            b"def matH2 : QMat 2 := fun i j => if i = 1" in sources[owners[3]],"account source signatures")
    h = [[1,1],[1,-1]]
    ident = [[1,0],[0,1]]
    square = [[sum(h[i][k]*h[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    aligned = [[2*ident[i][j]-square[i][j] for j in range(2)] for i in range(2)]
    raw_sum = [[ident[i][j]-square[i][j] for j in range(2)] for i in range(2)]
    require(aligned==[[0,0],[0,0]] and raw_sum==[[-1,0],[0,-1]],"relative scale")
    return {"originals":texts,"formal_sources":{k:digest(v) for k,v in sources.items()},
            "H_squared":square, "aligned_numerator_over_two":aligned,"unscaled_difference":raw_sum}


INDEX = "experiments/z_jhc/source_file_index.jsonl"


def words(text):
    return " ".join(re.findall(r"[^\W_]+", text.casefold()))


def check_index(rows, entries, archives):
    row = rows[INDEX]
    lines = checked(row).decode("utf-8-sig").splitlines()
    require(row["reviewed_ranges"] == [[1,len(lines)]] and row["review_status"] == "reviewed_in_full"
            and NOTE in row["review_notes"], INDEX)
    by_position = {e["index_line"]:e for e in entries}
    require(set(by_position) == set(range(1,len(lines)+1)), INDEX)
    groups = {}
    snippets = Counter()
    for i, line in enumerate(lines, 1):
        item = json.loads(line)
        e = by_position[i]
        src = archives[e["revision"]][e["canonical_path"]].decode("utf-8-sig")
        snippet = item["summary"]
        require(set(item) == {"name","path","summary"} and item["path"] == e["intake_path"] and
                item["name"] == Path(item["path"]).name and bool(snippet), (INDEX,i))
        snippets[snippet] += 1
        tokenized = " "+words(snippet)+" "
        if snippet in src:
            method = "literal"
        elif " ".join(snippet.split()) in " ".join(src.split()):
            method = "spacing"
        elif tokenized in " "+words(src)+" ":
            method = "words_only"
        elif tokenized in " "+words(re.sub(r"\[([^\]]+)\]\([^)]+\)",r"\1",src))+" ":
            method = "link_text_words"
        elif e["canonical_path"].endswith(".json"):
            keys = ", ".join(list(json.loads(src))[:8])
            require(snippet == "JSON object with keys "+keys+".", (INDEX,i))
            method = "json_key_description"
        elif e["canonical_path"].endswith(".sha256"):
            require(re.fullmatch("[0-9a-f]{64}",src.strip()) and
                    snippet == "SHA-256 digest for "+Path(e["canonical_path"]).stem+".", (INDEX,i))
            method = "digest_description"
        else:
            if i == 2:
                require("priced sequence of finite local rewrites" in snippet and
                        all(v in src for v in ("priced sequence of finite local rewrites","ancillas","grammar")),i)
            elif i == 34:
                for pair in ("249 bipartite and rephasable","177 bipartite and obstructed",
                             "672 nonbipartite and obstructed","0 nonbipartite and rephasable"):
                    require(pair in snippet and pair in src, i)
            elif i == 265:
                require("module TruncatedEdge where" in src and
                        "the path constructor makes inhabitation a proposition neither operation below projects a point"
                        in words(src),i)
            else:
                raise ValueError(("unreconciled index line",i))
            method = "editorial_description"
        groups.setdefault(method,[]).append(i)
    changes = {7:('.supply "<>"','.supply "< '),41:('|c|>1','|c| 1'),
               176:('r >= lam/((1-g)*kappa)','r = lam/((1-g)')}
    for i,(original,display) in changes.items():
        e = by_position[i]
        require(original in archives[e["revision"]][e["canonical_path"]].decode("utf8") and
                display in json.loads(lines[i-1])["summary"], (INDEX,i))
    # q(0)=0, lambda=1, g=0, kappa=1, r=2.  Zero is a fixed point.
    require(max(0,0+1+0*2-2)==0 and 2>1, "rate above the threshold")
    return {"sha256":row["sha256"],"rows_by_method":groups,
            "distinct_summaries":len(snippets),"largest_shared_summary_fiber":max(snippets.values()),
            "source_and_index_operators":{str(i):list(v) for i,v in changes.items()}}

def inputs(root, graph, sources):
    rows = {r["path"]:r for r in sources}
    entries = json.loads((root/graph["reader_source_evidence"]).read_bytes())["entries"]
    guide_rev = graph["guide"]["repository_revision"]
    archives = {rev:PinnedFiles(graph["source_root"],rev) for rev in {e["revision"] for e in entries} | {guide_rev}}
    for rev, archive in archives.items():
        archive.fetch(e["canonical_path"] for e in entries if e["revision"] == rev)
    provenance = compare_readers(entries, rows, archives)
    primary = json.loads(checked(rows[INTAKE+"source_pin_manifest.json"]))["pin_commit"]
    histories = {}
    for rev in (primary, guide_rev):
        archive = archives[rev]
        dag = json.loads(archive["dag/derivation_dag.json"])
        nodes = {n["id"]: n for n in dag["nodes"]}
        owners = {}
        for owe, owner in RESOLUTIONS.items():
            require(nodes[owe]["status_detail"] == "DISCHARGED_PROOF_OBLIGATION" and
                    any(e["kind"]=="extends_to" and e["from"]==owner and e["to"]==owe for e in dag["edges"]), owe)
            owners[owe] = owner
        receipts = {key:declaration_receipt(archive,nodes[key]["artifacts"])
                    for key in [*owners.values(), "DER-16210", "DER-16223"]}
        require(archive[MODULE] == checked(rows[MODULE]), MODULE)
        histories[rev] = {"owners":owners, "receipts":receipts}
    for k in (MODULE, INTAKE+"reader_B.md"):
        row = rows[k]
        require(row["review_status"]=="reviewed_in_full" and NOTE in row["review_notes"]
                and row["reviewed_ranges"]==[[1,len(checked(row).decode("utf-8-sig").splitlines())]],k)
    imports = [json.loads(l) for l in (root/graph["import_ledger"]).read_bytes().splitlines()]
    imports = [e for e in imports if e["source_id"] == rows[MODULE]["id"]]
    require([(e["line"],e["module"],e["resolved_source_id"]) for e in imports] ==
            [(1,"Computation.LocalTableau",rows[TABLEAU]["id"])],MODULE)
    routes = {n["id"]:n["supplemental_evidence"]["reader_claims"] for n in graph["nodes"]
              if "reader_claims" in n.get("supplemental_evidence",{})}
    require(list(routes)==TARGETS and all(e["receipt"]==RECORD and e["review_note"]==NOTE and
            e["authority_effect"]=="None" for e in routes.values()),"reading routes")
    files = [NOTE,ACCOUNTS_NOTE,LEAN,RUST,"code/check_reader_claims.py"]
    return {"authority_effect":"None", "reader_sha256":{k:rows[INTAKE+"reader_"+k+".md"]["sha256"] for k in "ABCDE"},
            "original_accounts":original_accounts(root, graph, rows, entries, archives),
            "source_index":check_index(rows, entries, archives),
            "source_comparison":provenance, "dag_at_reader_and_guide": histories,
            "input_hashes":{p:rows[p]["sha256"] for p in (TABLEAU,MODULE)}, "routes":routes,
            "local_sha256":{p:digest((root/p).read_bytes()) for p in files}}


def replay_lean(root, rows, version, host):
    prior = lean_modules(list(rows.values()))
    key = digest((version+"\n"+" ".join(bind["sha256"] for _, bind in prior.values())).encode())[:16]
    cache = Path(tempfile.gettempdir())/("omega-reach-witness-"+key)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work/"Computation").mkdir()
        libraries = [work]
        for path in (TABLEAU,MODULE):
            rel = Path(path).relative_to("lean4")
            raw = checked(rows[path])
            old = cache/"lib"/rel.with_suffix(".olean")
            stamped = old.with_suffix(".sha256")
            if (path==TABLEAU and old.is_file() and stamped.is_file() and
                    (cache/"src"/rel).read_bytes()==raw and digest(old.read_bytes())==stamped.read_text()):
                libraries.append(cache/"lib")
                continue
            (work/rel).write_bytes(raw)
            subprocess.run(["lean","-R",str(work),"-o",str((work/rel).with_suffix(".olean")),str(work/rel)],
                           cwd=host,env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libraries))),check=True)
        code = (root/LEAN).read_text(encoding="utf8")
        require(re.findall(r"^import (\S+)",code,re.M)==["Computation.SATGraphGadgets"] and
                re.findall(r"^theorem (\w+)",code,re.M)==NAMES,LEAN)
        names = ["ComputationReview.ColouringWitnesses."+n for n in NAMES]
        output = lean(code+"\n"+"\n".join("#print axioms "+n for n in names),host,os.pathsep.join(map(str,libraries)))
    result = {}
    for line in output.strip().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(m is not None,line)
        result[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    require(list(result)==names and all(set(v)<={"propext","Quot.sound"} for v in result.values()),LEAN)
    return result


def validate(root, graph, sources):
    rec = json.loads((root/RECORD).read_bytes())
    version = json.loads((root/graph["reach_witness_evidence"]).read_bytes())["lean_version"]
    require(graph["reader_claims"]==RECORD and rec["inputs"]==inputs(root,graph,sources) and
            rec["lean"]==version and rec["rust_tests"]==TESTS and
            list(rec["axioms"])==["ComputationReview.ColouringWitnesses."+n for n in NAMES] and
            all(set(v)<={"propext","Quot.sound"} for v in rec["axioms"].values()),RECORD)
    return rec


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean","--version"],cwd=host,encoding="utf8").strip()
    require(version==json.loads((ROOT/graph["reach_witness_evidence"]).read_bytes())["lean_version"] and
            (host/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.0",version)
    axioms = replay_lean(ROOT,{e["path"]:e for e in sources},version,host)
    rust_controls(RUST,TESTS)
    rec = {"inputs":inputs(ROOT,graph,sources),"lean":version,"axioms":axioms,
           "rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),"rust_tests":TESTS}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(rec,ensure_ascii=False,indent=2)+"\n",encoding="utf8",newline="\n")
    require(rec==validate(ROOT,graph,sources),RECORD)
    print("Compared 307 reader entries with pinned sources and replayed five Lean results and two Rust controls.")
