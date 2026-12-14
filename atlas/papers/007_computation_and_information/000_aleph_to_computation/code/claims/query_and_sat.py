"""Domain checks for query and sat."""
from custody import require
from support.eth_statements import checked
from support.lean_package import PACKAGE
from support.query_and_sat import MOD
from support.query_and_sat import OBJECT
from support.query_and_sat import SOURCE
from support.query_and_sat import UPSTREAM
from support.query_and_sat import binding
import hashlib
import json
import re


LOADER = PACKAGE + ".lake/build/ir/FromU0ToComputation.c"


PACKET = "experiments/computation/from_u0_to_computation/packets/owe_51_packet.json"


PROPAGATION = "dag/derivations/29_computation/comparison_propagation.md"


ETH = "experiments/anthropic_math_ideas/eth/proof/"


STATEMENT = ETH + "statements/KSatFreeCodeStatement.lean"


MODULES = "Behind Brute Code Defs Main Order Random Reader ReaderCert Tied".split()


FREE_CODE = [STATEMENT, *(ETH + "consequences/FreeCode/" + name + ".lean" for name in MODULES)]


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
