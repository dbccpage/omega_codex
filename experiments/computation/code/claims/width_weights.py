"""Domain checks for width weights."""
from custody import digest
from custody import require
from support.external_imports import checked_text
from support.external_imports import header
from support.query_and_sat import UPSTREAM
from support.query_and_sat import binding
import json
import re


NOTE = "derivations/width_weights.md"


LEAN = "code/WidthWeights.lean"


RUST = "code/width_weights.rs"


BASE = "experiments/anthropic_math_ideas/eth/proof/"


GROUPS = ("consequences/Sat3Graph/", "consequences/FromPrinted/", "consequences/PrintedOrder/")


EXTRA = {"consequences/SplitCount/Width", "consequences/SplitSat/Leaf",
         "networks/Eight/Cor/Width", "networks/Eight/Cor/WidthProg", "networks/Eight/Cor/WidthDefs"}


def inputs(root, graph, sources):
    prior = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = {r["source_id"]: r for line in (root / prior["imports"]).read_bytes().splitlines()
              if (r := json.loads(line))["package"] == "eth"}
    modules = {}
    for row in sources:
        path = row["path"]
        if not path.startswith(BASE) or not path.endswith(".lean"):
            continue
        stem = path[len(BASE):-5]
        if not stem.startswith(GROUPS) and stem not in EXTRA:
            continue
        info = binding(row)
        require(info["revision"] == prior["revision"] == UPSTREAM and NOTE in row["review_notes"], path)
        focus = row["width_weight_review"]
        source = checked_text(row)
        lines = [i for i, line in enumerate(source.splitlines(), 1) if
                 re.match(r"^(?:def|theorem|abbrev) " + re.escape(focus["declaration"]) + r"\b", line)]
        entry = ledger[info["source_id"]]
        no_init, sites = header(source)
        require(len(lines) == 1 and focus["scope"] and entry["implicit_init"] == (not no_init)
                and sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]], path)
        modules[path] = {**info, **focus, "declaration_line": lines[0],
                         **{k: entry[k] for k in ("module", "implicit_init", "imports", "in_solution_closure")}}
    require(len(modules) == 31, "width-reduction reading set")
    files = [LEAN, RUST, NOTE, "code/check_width_weights.py", "code/check_stack_projection.py",
             "code/check_lean_package.py", "code/check_query_and_sat.py", "code/external_imports.py"]
    return {"revision": UPSTREAM, "credit": prior["credit"], "external_toolchain": prior["packages"]["eth"]["toolchain"],
            "package_pins": prior["packages"]["eth"]["package_pins"], "modules": modules,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}
