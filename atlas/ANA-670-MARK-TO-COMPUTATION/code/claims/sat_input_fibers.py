"""Domain checks for sat input fibers."""
from custody import digest as sha
from custody import require
from pathlib import Path
from support.query_and_sat import binding
import hashlib
import json
import re
import subprocess


NOTE = "derivations/sat_input_fibers.md"


IMPORTS = "derivations/external_package_imports.jsonl"


PACKAGE = "experiments/anthropic_math_ideas/"


MACHINES = "eth/proof/machines/"


STEP = MACHINES + "StepMachines/"


REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


LEAN = "code/SatInputFibers.lean"


RUST = "code/sat_input_fibers.rs"


def inputs(root, graph, sources):
    items = {s["path"].removeprefix(PACKAGE): s for s in sources if s["path"].startswith(PACKAGE + MACHINES)}
    holder = Path(items[STEP + "Prog/Decode.lean"]["git_snapshot"]["repository"])
    tree = subprocess.check_output(["git", "-C", str(holder), "ls-tree", "-rz", REVISION, "--", MACHINES])
    blobs = {}
    for entry in tree.decode("utf8").rstrip("\0").split("\0"):
        meta, path = entry.split("\t")
        require(meta.startswith("100644 blob "), path)
        blobs[path] = meta.split()[-1]
    require(set(items) == set(blobs), "machine directory coverage")
    imports = {e["source_id"]: e for raw in (root / IMPORTS).read_bytes().splitlines()
               if (e := json.loads(raw))["package"] == "eth"}
    modules = {}
    for p, row in sorted(items.items()):
        info = binding(row)
        if git := row.get("git_snapshot"):
            require(info["git_blob"] == blobs[p] and info["revision"] == REVISION and git["path"] == p, p)
        data = Path(row["location"]).read_bytes()
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(git_blob == blobs[p] and row["authority_effect"] == "None", p)
        if p.startswith(STEP):
            require(NOTE in row["review_notes"] and row.get("review_scope"), p)
            entry = imports[row["id"]]
            require(entry["module"] == p[len(MACHINES):-5].replace("/", ".") and entry["authority_effect"] == "None", p)
            direct = [(i, found[1] or "", found[2]) for i, line in enumerate(data.decode("utf-8-sig").splitlines(), 1)
                      if (found := re.fullmatch(r"(?:(public) )?import ([\w.]+)", line))]
            require([(x["line"], x["qualifier"], x["module"]) for x in entry["imports"]] == direct, p)
            modules[p[len(STEP):-5]] = {**info, "module": entry["module"], "imports": entry["imports"],
                                         "implicit_init": entry["implicit_init"], "review": row["review_scope"]}
    files = [NOTE, LEAN, RUST, "code/check_sat_input_fibers.py", "code/check_lean_package.py",
             "code/check_query_and_sat.py", "code/check_round_prediction.py", "code/check_stack_projection.py"]
    return {"revision": REVISION, "machines_tree_files": len(items), "step_modules": modules,
            "local_sha256": {p: sha((root / p).read_bytes()) for p in files}}
