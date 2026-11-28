"""Domain checks for cut words."""
from custody import digest as sha
from custody import require
from pathlib import Path
import json


NOTE = "derivations/cut_words.md"


RECORD = "derivations/cut_words.json"


IMPORTS = "derivations/external_package_imports.jsonl"


LEAN = "code/CutWords.lean"


RUST = "code/cut_words.rs"


CHECKER = "code/check_cut_words.py"


PREFIX = "experiments/anthropic_math_ideas/vp-vnp/Nc/Cut/"


REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


MODULES = "Blocks Codes Defs Exact Facts Groups Play Rows Slp StartA StartB Units".split()


ROUTES = {"CMP-008": ["Units", "Codes"], "CMP-013": ["Units", "Codes", "Facts"],
          "CMP-022": ["Units", "Play", "Groups", "Exact"], "CMP-028": MODULES}


def inputs(root, graph, rows):
    paths = {PREFIX + name + ".lean" for name in MODULES}
    require({key for key in rows if key.startswith(PREFIX)} == paths, "cut directory coverage")
    imports = {}
    for line in (root / IMPORTS).read_bytes().splitlines():
        entry = json.loads(line)
        module = entry["module"]
        if entry["package"] == "vp-vnp" and module.startswith("Nc.Cut."):
            name = module.removeprefix("Nc.Cut.")
            require(name not in imports and entry["authority_effect"] == "None", module)
            imports[name] = entry
    require(set(imports) == set(MODULES), "external import coverage")
    sources = {}
    for name in MODULES:
        row = rows[PREFIX + name + ".lean"]
        snapshot = row["git_snapshot"]
        require(snapshot["revision"] == REVISION and snapshot["path"] == "vp-vnp/Nc/Cut/" + name + ".lean"
                and sha(Path(row["location"]).read_bytes()) == row["sha256"], name)
        require(row["authority_effect"] == "None" and row["review_status"] == "reviewed_in_full"
                and row["reviewed_ranges"] == [[1, row["line_count"]]] and NOTE in row["review_notes"]
                and imports[name]["source_id"] == row["id"], name)
        sources[name] = {"id": row["id"], "path": snapshot["path"], "sha256": row["sha256"],
                         "lines": row["line_count"], "imports": imports[name]["imports"],
                         "implicit_init": imports[name]["implicit_init"]}
    require(graph["cut_words"] == RECORD, RECORD)
    routed = {n["id"]: n for n in graph["nodes"] if "cut_words" in n.get("supplemental_evidence", {})}
    require(set(routed) == set(ROUTES), "cut node coverage")
    for node_id, names in ROUTES.items():
        node = routed[node_id]
        route = node["supplemental_evidence"]["cut_words"]
        require(route["review_note"] == NOTE and NOTE in node["review_notes"] and route["receipt"] == RECORD
                and route["authority_effect"] == "None"
                and route["source_refs"] == [sources[name]["id"] for name in names], node_id)
    files = [NOTE, LEAN, RUST, CHECKER, "code/check_stack_projection.py", "code/check_lean_package.py"]
    return {"external_revision": REVISION, "reviewed_modules": sources,
            "local_sha256": {path: sha((root / path).read_bytes()) for path in files}}
