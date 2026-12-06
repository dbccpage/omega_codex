"""Domain checks for cogentic projections."""
from custody import digest
from custody import require
from pathlib import Path
import json


KEY = "cogentic_projections"


NOTE = "derivations/cogentic_projections.md"


RECORD = "derivations/cogentic_projections.json"


LEAN = "code/CogenticProjections.lean"


RUST = "code/cogentic_projections.rs"


FACT = "deterministic_factoring_l34"


NASH = "bimatrix_nash_equilibrium"


COUNTS = {FACT: 59, NASH: 41}


ROUTES = {"CMP-004": [NASH], "CMP-013": [FACT, NASH], "CMP-014": [NASH], "CMP-030": [FACT]}


def inputs(root, graph, sources):
    release = json.loads((root / "sources/google_cogentic_release.json").read_bytes())
    rows = {row["id"]: row for row in sources}
    files = {f["source_id"]: f for f in release["files"]}
    refs = {}
    for paper in release["papers"]:
        key = paper["id"]
        row = rows[paper["pdf_source"]]
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_pages"] == [[1, row["page_count"]]], key)
        if key in COUNTS:
            item = files[row["id"]]
            require(row["page_count"] == COUNTS[key] and NOTE in row["review_notes"]
                    and row["sha256"] == item["sha256"] == digest((root/item["local_path"]).read_bytes()), key)
            refs[key] = {"revision": release["revision"], "path": item["local_path"], "sha256": row["sha256"],
                         "id": row["id"], "pages": row["reviewed_pages"], "license": paper["license"],
                         "credit": paper["credit"]}
    require(len(release["papers"]) == 10 and sum(rows[p["pdf_source"]]["page_count"] for p in release["papers"]) == 389, KEY)
    origin = rows["SRC-2f5f7cf7e6f67eaf"]
    require(digest(Path(origin["location"]).read_bytes()) == origin["sha256"]
            and origin["credit"]["author"] == "Jeremy H. Carroll" and NOTE in origin["review_notes"], KEY)
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(graph[KEY] == RECORD and {n["id"] for n in graph["nodes"] if KEY in n.get("supplemental_evidence", {})} == set(ROUTES), KEY)
    for node_id, papers in ROUTES.items():
        node = nodes[node_id]
        route = node["supplemental_evidence"][KEY]
        ids = [refs[p]["id"] for p in papers] + [origin["id"]]
        require(route["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["receipt"] == RECORD and route["authority_effect"] == "None", node_id)
    local = [NOTE, LEAN, RUST, "code/check_cogentic_projections.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"projection_manuscript": {k: origin[k] for k in ("id", "path", "sha256", "credit")},
            "pdfs": refs, "local_sha256": {f: digest((root/f).read_bytes()) for f in local}}
