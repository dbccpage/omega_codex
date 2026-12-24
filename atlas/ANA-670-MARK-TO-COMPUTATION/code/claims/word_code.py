"""Domain checks for word code."""
from custody import digest
from custody import require
from pathlib import Path
import hashlib
import json
import subprocess


KEY = "word_code"


NOTE = "derivations/word_code.md"


RECORD = "derivations/word_code.json"


LEAN = "code/WordCode.lean"


RUST = "code/word_code.rs"


PREFIX = "experiments/anthropic_math_ideas/vp-vnp/"


REV = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


ORIGIN = "SRC-2f5f7cf7e6f67eaf"


MODULES = (
    "Paper/UniversalSteps.lean", "Nc/Uni/Bounds.lean", "Paper/CircuitPhi.lean",
    "Nc/RunMn.lean", "Nc/RunOne.lean", "Nc/RunPerm.lean", "Nc/RunSum.lean",
    "Nc/RunGood.lean", "Nc/RunWord.lean", "Nc/FinDom.lean", "Nc/Tape/Run.lean",
)


ROUTES = {
    "CMP-008": ("Paper/CircuitPhi.lean", "Nc/RunMn.lean"),
    "CMP-011": ("Paper/UniversalSteps.lean", "Nc/Uni/Bounds.lean", "Nc/Tape/Run.lean"),
    "CMP-013": ("Paper/CircuitPhi.lean", "Nc/RunPerm.lean", "Nc/RunWord.lean"),
    "CMP-028": MODULES,
}


def inputs(root, graph, sources):
    by_path = {r["path"]: r for r in sources}
    release = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    require(release["revision"] == REV, "proof package revision")
    ledger = (root / release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"], "import ledger")
    imports = {r["source_id"]: r for r in map(json.loads, ledger.splitlines())}
    paper = by_path[PREFIX + "paper.pdf"]
    repository = Path(by_path[PREFIX + MODULES[0]]["git_snapshot"]["repository"])
    tree = subprocess.check_output(["git", "-C", str(repository), "ls-tree", "-r", REV,
                                    "--", "vp-vnp/"], encoding="utf8")
    blobs = {line.split("\t", 1)[1]: line.split("\t", 1)[0].split()[2] for line in tree.splitlines()}
    bindings = {}
    for name in (*MODULES, "paper.pdf"):
        row = by_path[PREFIX + name]
        raw = Path(row["location"]).read_bytes()
        git_hash = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(git_hash == blobs["vp-vnp/" + name] and digest(raw) == row["sha256"]
                and row["authority_effect"] == "None" and NOTE in row["review_notes"], name)
        entry = {"source_id": row["id"], "sha256": row["sha256"], "git_blob": git_hash}
        if name != "paper.pdf":
            require(row["review_status"] == "reviewed_in_full"
                    and row["reviewed_ranges"] == [[1, row["line_count"]]], name)
            entry["direct_imports"] = imports[row["id"]]["imports"]
            entry["implicit_init"] = imports[row["id"]]["implicit_init"]
        else:
            require(row["review_status"] == "reviewed_in_full"
                    and row["reviewed_pages"] == [[1, 70]] and row["page_count"] == 70, name)
            entry["reviewed_pages"] = row["reviewed_pages"]
            entry["cited_pages"] = [6, 57]
        bindings[name] = entry
    origin = next(r for r in sources if r["id"] == ORIGIN)
    require(digest(Path(origin["location"]).read_bytes()) == origin["sha256"]
            and origin["credit"]["author"] == "Jeremy H. Carroll" and NOTE in origin["review_notes"], ORIGIN)
    nodes = {n["id"]: n for n in graph["nodes"]}
    require(graph[KEY] == RECORD and {n["id"] for n in graph["nodes"]
            if KEY in n.get("supplemental_evidence", {})} == set(ROUTES), KEY)
    for node_id, files in ROUTES.items():
        node = nodes[node_id]
        route = node["supplemental_evidence"][KEY]
        ids = [bindings[f]["source_id"] for f in files] + [paper["id"], ORIGIN]
        require(route["source_refs"] == ids and set(ids) <= set(node["source_refs"])
                and NOTE in node["review_notes"] and route["review_note"] == NOTE
                and route["receipt"] == RECORD and route["authority_effect"] == "None", node_id)
    local = [NOTE, LEAN, RUST, "code/check_word_code.py", "code/check_round_prediction.py",
             "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"upstream": release["upstream"], "revision": REV, "credit": release["credit"],
            "upstream_files": bindings, "projection_source": {k: origin[k] for k in ("id", "path", "sha256", "credit")},
            "local_sha256": {f: digest((root/f).read_bytes()) for f in local}}
