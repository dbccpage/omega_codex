"""Domain checks for width regime."""
from custody import digest
from custody import require
from pathlib import Path
from support.circuit_lengths import REVISION
from support.circuit_lengths import paths_from
from support.external_imports import header
import hashlib
import json
import re


NOTE = "derivations/width_regime.md"


RECORD = "derivations/width_regime.json"


LEAN = "code/WidthRegime.lean"


RUST = "code/width_regime.rs"


ANCHORS = {
    "ClauseBound.Alg.End": "length_enc",
    "FixedWidthSteps.RouteDefs": "EveryChoiceCounts",
    "FixedWidthSteps.Numbers": "rateOfThePairs",
    "FixedWidthSteps.Hypothesis": "hypothesisHoldsFrom",
    "FixedWidthSteps.Small": "smallCasesAreWithinTheBound",
    "FixedWidthSteps.Absorb": "absorb",
    "FixedWidthSteps.Choice": "everyChoiceCountsFrom",
    "FixedWidthSteps.Sentence": "sentenceFromTheSteps",
    "FixedWidthSteps.Main": "countsFromPieces",
    "PairsToBound.Defs": "EveryChoiceMeetsThmVariablesB",
    "PairsToBound.Width": "widthOr3Stmt",
    "PairsToBound.FrontEnd": "inMainRegime_tests",
    "PairsToBound.Exhaust": "triesAllWithin_of_computes",
    "PairsToBound.Pairs": "thePairsSatisfyTheHypothesis",
    "PairsToBound.Arith": "fallBackIsWithinTheBound",
    "PairsToBound.Main": "thmVariablesAImpliesThmVariablesB"
}


ROUTES = {
    "CMP-009": ["ClauseBound.Alg.End", "PairsToBound.Defs", "PairsToBound.FrontEnd", "PairsToBound.Width"],
    "CMP-013": [
        "ClauseBound.Alg.End",
        "FixedWidthSteps.Choice",
        "FixedWidthSteps.Small",
        "PairsToBound.Arith",
        "PairsToBound.Width"
    ],
    "CMP-018": [
        "FixedWidthSteps.Choice",
        "PairsToBound.Exhaust",
        "PairsToBound.FrontEnd"
    ],
    "CMP-029": []
}
ROUTES["CMP-029"] = list(ANCHORS)


def inputs(root, graph, sources):
    index = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    raw_ledger = (root / index["imports"]).read_bytes()
    require(index["revision"] == REVISION and digest(raw_ledger) == index["imports_sha256"], "upstream ledger")
    entries = {e["source_id"]: e for e in map(json.loads, raw_ledger.splitlines()) if e["package"] == "eth"}
    modules = {e["module"]: sid for sid, e in entries.items()}
    by_id = {row["id"]: row for row in sources}
    readings = {}
    for name, decl in ANCHORS.items():
        sid = modules[name]
        row, entry = by_id[sid], entries[sid]
        area = "rates" if name == "ClauseBound.Alg.End" else "variables"
        path = "eth/proof/" + area + "/" + name.replace(".", "/") + ".lean"
        data = Path(row["location"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest()
        snap = row["git_snapshot"]
        source = data.decode("utf-8-sig")
        lines = source.splitlines()
        prelude, sites = header(source)
        require(snap["revision"] == REVISION and snap["path"] == path and snap["blob"] == blob
                and row["sha256"] == digest(data) and row["size_bytes"] == len(data)
                and row["path"] == "experiments/anthropic_math_ideas/" + path, name)
        require(sites == [(s["line"], s["qualifier"], s["module"]) for s in entry["imports"]]
                and all(s["target"] for s in entry["imports"]) and entry["implicit_init"] == (not prelude)
                and row["authority_effect"] == entry["authority_effect"] == "None", name)
        require(row["review_status"] == "reviewed_in_full" and row["line_count"] == len(lines)
                and row["reviewed_ranges"] == [[1,len(lines)]] and NOTE in row["review_notes"]
                and row["width_regime_reading"].strip(), name)
        pattern = re.compile(r"^(?:theorem|def) " + re.escape(decl) + r"(?:\s|:)")
        hits = [i for i, line in enumerate(lines, 1) if pattern.match(line)]
        require(len(hits) == 1, (name, decl, hits))
        readings[name] = {"id": sid, "lines": [1,len(lines)], "sha256": digest(data), "git_blob": blob,
                          "source_url": f"{index['upstream']}/blob/{REVISION}/{path}#L{hits[0]}",
                          "declaration": decl, "reading": row["width_regime_reading"], "imports": entry["imports"]}
    paths = {}
    for top in ["Solution", "FixedWidthSteps.Main", "PairsToBound.Main", "FromPrinted.Circuits"]:
        route = paths_from(modules[top], entries)
        paths[top] = {m: route[modules[m]] for m in ANCHORS if modules[m] in route}
    fixed = {m for m in ANCHORS if m.startswith("FixedWidthSteps.")}
    uniform = {m for m in ANCHORS if m.startswith("PairsToBound.")}
    encoding = {"ClauseBound.Alg.End"}
    directory = {r["path"] for r in by_id.values()
                 if any(r["path"].startswith("experiments/anthropic_math_ideas/eth/proof/variables/" + d + "/")
                        for d in ("FixedWidthSteps", "PairsToBound"))}
    expected = {"experiments/anthropic_math_ideas/eth/proof/variables/" + m.replace(".", "/") + ".lean"
                for m in fixed | uniform}
    require(directory == expected, "source directory coverage")
    require(set(paths["Solution"]) == uniform | encoding and set(paths["PairsToBound.Main"]) == uniform | encoding
            and set(paths["FixedWidthSteps.Main"]) == encoding | fixed | (uniform - {"PairsToBound.Main"})
            and set(paths["FromPrinted.Circuits"]) == encoding, "upstream import paths")
    routes = {}
    for node in graph["nodes"]:
        key = node["id"]
        link = node.get("supplemental_evidence", {}).get("width_regime")
        if key not in ROUTES:
            require(link is None, key)
            continue
        ids = sorted(modules[m] for m in ROUTES[key])
        require(link and link["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and link["review_note"] == NOTE and link["receipt"] == RECORD and NOTE in node["review_notes"]
                and link["authority_effect"] == "None" and link["scope"].strip(), key)
        routes[key] = link
    require(set(routes) == set(ROUTES) and graph["width_regime"] == RECORD, RECORD)
    files = [NOTE, LEAN, RUST, "code/check_width_regime.py", "code/check_circuit_lengths.py",
             "code/check_lean_package.py", "code/check_round_prediction.py", "code/check_stack_projection.py",
             "code/external_imports.py"]
    return {"credit": index["credit"], "revision": REVISION, "reviewed_modules": readings,
            "entry_point_paths": paths, "routes": routes, "imports_sha256": digest(raw_ledger),
            "local_sha256": {p: digest((root/p).read_bytes()) for p in files}}
