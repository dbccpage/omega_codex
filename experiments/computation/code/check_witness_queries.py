"""Replay the witness/query trade-off and check the source and import bindings."""
import argparse
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import PACKAGE, ROOT, lean, require
from check_query_and_sat import OBJECT, SOURCE, STEM, UPSTREAM, binding
from check_stack_projection import rust_controls
from external_imports import checked_text, digest, header

KEY = "witness_queries"
NOTE = "derivations/witness_queries.md"
RECORD = "derivations/witness_queries.json"
LEAN = "code/WitnessQueries.lean"
RUST = "code/witness_queries.rs"
EXT = "experiments/anthropic_math_ideas/eth/proof/rates/ExplicitCost/"
GROUP = "experiments/anthropic_math_ideas/eth/proof/rates/GeneralPieces/Group/"
PAPER = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"
CENTRAL = {"PolyTimeClasses": "poly_time_classes", "CostModelIndependence": "cost_model_independence",
           "ErasureCountingAndBarriers": "erasure_counting_and_barriers"}
THEOREMS = ["zero_cover", "capacity", "scan_accepts", "scan_budget", "block_budget", "blocks_correct",
            "certificate_query_tradeoff", "search_sizes_square_example"]
TESTS = ["all_small_adaptive_verifiers_give_the_predicted_threshold", "framed_variable_length_changes_the_number_of_certificates",
         "truncated_blocks_handle_padding_and_empty_ranges"]
NS = "ComputationReview.WitnessQueries."


def inputs(root, graph, sources):
    revision = graph["guide"]["repository_revision"]

    @lru_cache(maxsize=None)
    def blob(path):
        return subprocess.check_output(["git", "-C", graph["source_root"], "show", revision + ":" + path])

    rows = {r["path"]: r for r in sources}
    ext = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = {r["source_id"]: r for line in (root / ext["imports"]).read_bytes().splitlines()
              if (r := json.loads(line))["package"] == "eth"}
    require(ext["revision"] == UPSTREAM, "ETH revision")
    external = sorted(p for p in rows if p.startswith((EXT, GROUP)))
    require(sum(p.startswith(EXT) for p in external) == 11 and sum(p.startswith(GROUP) for p in external) == 4 and all(p.endswith(".lean") for p in external), EXT)
    modules = {}
    for path in [*external, *("lean4/Computation/" + s + ".lean" for s in CENTRAL)]:
        row = rows[path]
        item = binding(row)
        review = row["witness_query_review"]
        source = checked_text(row)
        name = review["declaration"]
        lines = [i for i, line in enumerate(source.splitlines(), 1)
                 if re.match(r"^(?:theorem|def) " + re.escape(name) + r"\b", line)]
        require(len(lines) == 1 and review["scope"] and NOTE in row["review_notes"], path)
        item.update(review, statement_line=lines[0])
        prelude, sites = header(source)
        if path.startswith((EXT, GROUP)):
            ent = ledger[row["id"]]
            require(item["revision"] == UPSTREAM and ent["implicit_init"] == (not prelude)
                    and sites == [(s["line"], s["qualifier"], s["module"]) for s in ent["imports"]], path)
            item.update({k: ent[k] for k in ("module", "implicit_init", "imports", "in_solution_closure")})
        else:
            archive = "dag/derivations/29_computation/evidence/lean_receipts/computation_" + CENTRAL[Path(path).stem] + "_verification.json"
            data = json.loads(blob(archive))
            require(data["verified"] and data["source"] == path and row["sha256"] == digest(blob(path)) == data["source_sha256"]
                    and data["toolchain"] == "leanprover/lean4:v4.33.0" and data["theorems_checked"] == len(data["dependencies"])
                    and name in data["dependencies"], archive)
            direct = {"lean4/" + s[2].replace(".", "/") + ".lean" for s in sites}
            require(set(data["direct_imports"]) == direct and all(data["import_closure"][p] == h for p, h in data["direct_imports"].items()), path)
            for p, expected in data["import_closure"].items():
                require(digest(blob(p)) == expected, p)
            item.update(archive=archive, archive_sha256=digest(blob(archive)),
                        **{k: data[k] for k in ("toolchain", "lean_version", "dependencies", "direct_imports", "import_closure")})
        modules[path] = item
    prior = json.loads((root / graph["query_and_sat_evidence"]).read_bytes())
    reader = "code/AlgebraicQueries.lean"
    require(digest((root / reader).read_bytes()) == prior["inputs"]["local_sha256"][reader], reader)
    cache_sources = {p: binding(rows[p]) for p in (SOURCE, OBJECT)}
    require(all(v == prior["inputs"]["sources"][p] for p, v in cache_sources.items()), OBJECT)
    files = [reader, LEAN, RUST, NOTE, "code/check_witness_queries.py", "code/check_lean_package.py",
             "code/check_query_and_sat.py", "code/external_imports.py", "code/check_stack_projection.py"]
    paper = binding(rows[PAPER])
    require(paper["sha256"] == digest(blob(PAPER)) and NOTE in rows[PAPER]["review_notes"], PAPER)
    return {"projection_paper": {"path": PAPER, "comparison_lines": [3175, 3288], **paper}, "guide_revision": revision, "upstream_revision": UPSTREAM, "upstream_credit": ext["credit"],
            "upstream_toolchain": ext["packages"]["eth"]["toolchain"], "upstream_packages": ext["packages"]["eth"]["package_pins"],
            "modules": modules, "reader_inputs": cache_sources, "lean_version": prior["inputs"]["lean_version"],
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}


def replay(root, sources, info):
    rows = {r["path"]: r for r in sources}
    pkg = Path(rows[PACKAGE + "lakefile.toml"]["location"]).parent
    cache = pkg / ".lake/build/lib/lean"
    require(digest((cache / (STEM + ".olean")).read_bytes()) == info["reader_inputs"][OBJECT]["sha256"], OBJECT)
    version = subprocess.check_output(["lean", "--version"], cwd=pkg, encoding="utf8").strip()
    require(version == info["lean_version"], version)
    source = (root / LEAN).read_text(encoding="utf8")
    require(header(source) == (False, [(1, "", "AlgebraicQueries")])
            and re.findall(r"^theorem (\w+)", source, re.M) == THEOREMS, LEAN)
    with tempfile.TemporaryDirectory() as tmp:
        code = (root / "code").resolve()
        env = {**os.environ, "LEAN_PATH": os.pathsep.join((tmp, str(cache)))}
        subprocess.run(["lean", "--root=" + str(code), "-o", str(Path(tmp) / "AlgebraicQueries.olean"),
                        str(code / "AlgebraicQueries.lean")], cwd=pkg, env=env, check=True)
        report = lean(source + "\n" + "\n".join("#print axioms " + NS + name for name in THEOREMS), pkg, env["LEAN_PATH"])
    deps = {}
    for line in report.splitlines():
        hit = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        require(hit, line)
        deps[hit[1]] = sorted(hit[2].split(", ")) if hit[2] else []
    rust_controls(RUST, TESTS)
    return {"lean_version": version, "axioms_by_declaration": deps, "rust_tests": TESTS,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()}


def validate(root, graph, sources, result=None):
    if result is None:
        result = json.loads((root / RECORD).read_bytes())
    require(graph[KEY] == RECORD and result["authority_effect"] == "None" and result["inputs"] == inputs(root, graph, sources), RECORD)
    native = result["local_replay"]
    deps = native["axioms_by_declaration"]
    choice = {"capacity", "certificate_query_tradeoff"}
    require(list(deps) == [NS+n for n in THEOREMS]
            and all(("Classical.choice" in deps[NS+n]) == (n in choice) for n in THEOREMS)
            and all(set(xs) <= {"propext", "Quot.sound", "Classical.choice"} for xs in deps.values())
            and native["lean_version"] == result["inputs"]["lean_version"] and native["rust_tests"] == TESTS, RECORD)
    modules = result["inputs"]["modules"]
    ids = {r["source_id"] for r in modules.values()}
    require([p for p in modules if p.startswith(EXT) and not modules[p]["in_solution_closure"]] == [EXT+"GroupingLemma.lean"], EXT)
    require(all(row["in_solution_closure"] for p, row in modules.items() if p.startswith(GROUP)), GROUP)
    paper_id = result["inputs"]["projection_paper"]["source_id"]
    ids.add(paper_id)
    require(any(e["from"] == "CMP-008" and e["to"] == "CMP-015" and e["kind"] == "provides_comparison"
                and paper_id in e.get("source_refs", []) for e in graph["edges"]), PAPER)
    linked = set()
    for n in graph["nodes"]:
        route = n.get("supplemental_evidence", {}).get(KEY)
        if route:
            refs = set(route["source_refs"])
            require(refs and refs <= ids and refs <= set(n["source_refs"]) and route["authority_effect"] == "None"
                    and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in n["review_notes"], n["id"])
            linked.update(refs)
    require(linked == ids, RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    info = inputs(ROOT, graph, sources)
    result = {"authority_effect": "None", "inputs": info, "local_replay": replay(ROOT, sources, info)}
    validate(ROOT, graph, sources, result)
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8", newline="\n")
    else:
        require(result == json.loads((ROOT / RECORD).read_bytes()), RECORD)
    print(f"{len(info['modules'])} complete readings, {len(THEOREMS)} local Lean theorems and {len(TESTS)} Rust controls checked.")


if __name__ == "__main__":
    main()
