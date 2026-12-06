"""Domain checks for witness queries."""
from custody import digest
from custody import require
from functools import lru_cache
from pathlib import Path
from support.external_imports import checked_text
from support.external_imports import header
from support.query_and_sat import OBJECT
from support.query_and_sat import SOURCE
from support.query_and_sat import UPSTREAM
from support.query_and_sat import binding
import json
import re
import subprocess


NOTE = "derivations/witness_queries.md"


LEAN = "code/WitnessQueries.lean"


RUST = "code/witness_queries.rs"


EXT = "experiments/anthropic_math_ideas/eth/proof/rates/ExplicitCost/"


GROUP = "experiments/anthropic_math_ideas/eth/proof/rates/GeneralPieces/Group/"


PAPER = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"


CENTRAL = {"PolyTimeClasses": "poly_time_classes", "CostModelIndependence": "cost_model_independence",
           "ErasureCountingAndBarriers": "erasure_counting_and_barriers"}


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
