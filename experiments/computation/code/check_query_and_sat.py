"""Replay the algebraic reader, finite SAT encodings and their source bindings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import PACKAGE, ROOT, lean, require
from check_eth_statements import checked

MOD = "FromU0ToComputation.AlgebrizationQueryEvasion"
STEM = MOD.replace(".", "/")
SOURCE = PACKAGE + STEM + ".lean"
OBJECT = PACKAGE + ".lake/build/lib/lean/" + STEM + ".olean"
LOADER = PACKAGE + ".lake/build/ir/FromU0ToComputation.c"
PACKET = "experiments/computation/from_u0_to_computation/packets/owe_51_packet.json"
PROPAGATION = "dag/derivations/29_computation/comparison_propagation.md"
ETH = "experiments/anthropic_math_ideas/eth/proof/"
STATEMENT = ETH + "statements/KSatFreeCodeStatement.lean"
MODULES = "Behind Brute Code Defs Main Order Random Reader ReaderCert Tied".split()
FREE_CODE = [STATEMENT, *(ETH + "consequences/FreeCode/" + name + ".lean" for name in MODULES)]
UPSTREAM = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
QUERY_NOTE = "derivations/algebraic_queries.md"
SAT_NOTE = "derivations/eth_free_code.md"
RECORD = "derivations/query_and_sat_evidence.json"
LEAN = "code/AlgebraicQueries.lean"
TESTS = {
    "code/algebraic_queries.rs": ["every_f3_zero_query_record_has_exactly_the_predicted_boolean_tables",
                                  "two_f5_off_cube_values_recover_both_boolean_values"],
    "code/eth_free_code.rs": ["every_small_valid_code_ends_before_its_random_suffix",
                              "width_zero_formulas_have_distinct_words_and_answers"],
}
UPSTREAM_THEOREMS = ["aaronson_wigderson_query_evasion", "algebrizing_oracle_flip_evading_queries",
                     "degree_one_cannot_evade_off_cube_f3", "f3_n2_single_query_evasion_length",
                     "f3_n2_full_cube_evasion_empty"]
QUERY_NODES = ["CMP-008", "CMP-013", "CMP-015", "CMP-017"]
SAT_NODES = ["CMP-013", "CMP-016", "CMP-029", "CMP-031"]


def binding(row):
    raw = checked(row)
    result = {"source_id": row["id"], "sha256": row["sha256"]}
    if row["format"] == "utf8_text":
        span = [[1, len(raw.decode("utf-8-sig").splitlines())]]
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == span, row["path"])
        result["lines"] = span[0]
    version = row.get("git_snapshot")
    if version:
        result["revision"] = version["revision"]
        result["git_blob"] = version["blob"]
    else:
        result["checkout_revision"] = row["repository_revision"]
    return result


def inputs(root, graph, sources):
    by_path = {r["path"]: r for r in sources}
    data = {path: binding(by_path[path]) for path in [SOURCE, OBJECT, LOADER, PACKET, PROPAGATION, *FREE_CODE]}
    index = {v["source_id"]: v for line in (root/"derivations/external_package_imports.jsonl").read_bytes().splitlines()
             if (v := json.loads(line))["package"] == "eth"}
    for path in FREE_CODE:
        r = by_path[path]
        entry = index[r["id"]]
        lines = checked(r).decode("utf-8-sig").splitlines()
        expected = [(i, m[1] or "", m[2]) for i, line in enumerate(lines, 1)
                    if (m := re.fullmatch(r"(?:(public) )?import ([\w.]+)", line))]
        require([(v["line"], v["qualifier"], v["module"]) for v in entry["imports"]] == expected
                and entry["in_solution_closure"] is False and data[path]["revision"] == UPSTREAM, path)
        data[path]["imports"] = entry["imports"]
    archive = json.loads((root/graph["quantum_package_evidence"]).read_bytes())
    for path in [SOURCE, OBJECT, LOADER]:
        require(archive["checked_sources_and_artifacts"][path]["sha256"] == data[path]["sha256"], path)
    ax = archive["modules"][MOD]["axioms_by_declaration"]
    packet = json.loads(checked(by_path[PACKET]))
    card = next(c for c in packet["included_result_cards"] if c["result_id"] == "OWE-51")
    require(not card["discharged_by"] and card["bucket"] == "OWED", "OWE-51 packet")
    for group, nodes, note, required in [
        ("algebraic_queries", QUERY_NODES, QUERY_NOTE, [SOURCE, PROPAGATION, PACKET, LOADER]),
        ("eth_free_code", SAT_NODES, SAT_NOTE, FREE_CODE),
    ]:
        for key in nodes:
            n = next(n for n in graph["nodes"] if n["id"] == key)
            item = n["supplemental_evidence"][group]
            ids = [data[path]["source_id"] for path in required]
            require(item["receipt"] == RECORD and item["review_note"] == note and item["authority_effect"] == "None"
                    and item["source_refs"] == ids and set(ids) <= set(n["source_refs"]), key)
    files = [LEAN, *TESTS, QUERY_NOTE, SAT_NOTE, "code/check_query_and_sat.py"]
    return {"authority_effect":"None", "sources":data, "lean_version":archive["lean_version"],
            "packet_revision":packet["snapshot_revision"], "packet_terms":card["holds_on"],
            "upstream_axioms":{name:ax[MOD+"."+name] for name in UPSTREAM_THEOREMS},
            "eth_upstream_revision":UPSTREAM, "eth_in_solution_closure":False,
            "eth_verification":"Source and import review. External Lean modules were not executed.",
            "local_sha256":{p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in files}}


def theorem_names(root):
    src = (root/LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import ([.\w]+)$", src, re.M) == [MOD], LEAN)
    return ["ComputationReview.AlgebraicQueries." + n for n in re.findall(r"^theorem (\w+)", src, re.M)]


def check_native_record(root, result):
    deps = result["axioms_by_declaration"]
    require(list(deps) == theorem_names(root) and len(deps) == 18, "local declaration coverage")
    for name, axioms in deps.items():
        require(set(axioms) <= {"Quot.sound", "propext"}, (name, axioms))
    require(result["rust_tests"] == TESTS, "finite executable scope")


def replay(root, sources, bindings):
    rows = {r["path"]:r for r in sources}
    pkg = Path(rows[PACKAGE+"lakefile.toml"]["location"]).parent
    cache = pkg/".lake/build/lib/lean"
    require(hashlib.sha256((cache/(STEM+".olean")).read_bytes()).hexdigest() ==
            bindings["sources"][OBJECT]["sha256"], "actual cached import")
    version = subprocess.check_output(["lean","--version"],cwd=pkg,encoding="utf8").strip()
    require(version == bindings["lean_version"], "Lean version")
    source = (root/LEAN).read_text(encoding="utf8")
    names = theorem_names(root)
    log = lean(source+"\n"+"\n".join("#print axioms "+name for name in names),pkg,cache)
    deps = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        require(m is not None, line)
        deps[m[1]] = sorted(m[2].split(", ")) if m[2] else []
    rust_tests = {}
    for path, expected in TESTS.items():
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp)/("finite.exe" if os.name == "nt" else "finite")
            subprocess.run(["rustc","--edition=2021","--test",str(root/path),"-o",str(exe)],check=True)
            output = subprocess.check_output([str(exe),"--test-threads=1"],encoding="utf8")
            passed = sorted(re.findall(r"^test tests::(\w+) \.\.\. ok$",output,re.M))
            require(passed == expected,output)
            rust_tests[path] = passed
    result = {"lean":version,"rust":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
              "axioms_by_declaration":deps,"rust_tests":rust_tests}
    check_native_record(root,result)
    return result


def validate(root, graph, sources):
    result = json.loads((root/RECORD).read_bytes())
    require(graph["query_and_sat_evidence"] == RECORD and result["inputs"] == inputs(root,graph,sources),RECORD)
    require(result["native"]["lean"] == result["inputs"]["lean_version"],"recorded Lean version")
    check_native_record(root,result["native"])
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT/graph["source_inventory"]).read_bytes().splitlines()]
    bound = inputs(ROOT,graph,sources)
    result = {"inputs":bound,"native":replay(ROOT,sources,bound)}
    if args.record:
        (ROOT/RECORD).write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n",encoding="utf8",newline="\n")
    require(validate(ROOT,graph,sources)==result,"stored evidence differs from replay")
    print("Verified the adaptive query proofs, finite field cases and SAT suffix checks.")
