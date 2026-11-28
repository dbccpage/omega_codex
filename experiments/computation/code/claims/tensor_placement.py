"""Domain checks for tensor placement."""
from custody import digest
from custody import require
from pathlib import Path
from support.external_imports import header
import hashlib
import json


KEY = "tensor_placement"


NOTE = "derivations/tensor_placement.md"


RECORD = "derivations/tensor_placement.json"


LEAN = "code/TensorPlacement.lean"


RUST = "code/tensor_placement.rs"


PREFIX = "experiments/anthropic_math_ideas/vp-vnp/"


REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


ALL_MODULES = (
    "Nc/Cross/Count",
    "Nc/Cross/Data",
    "Nc/Cross/Ident",
    "Nc/Cross/Inv",
    "Nc/Cross/Meix",
    "Nc/Cross/Near",
    "Nc/Cross/One",
    "Nc/Cross/Psi",
    "Nc/Cross/Split",
    "Nc/Plus/Interface",
    "Nc/Plus/UnitBits",
    "Nc/Price/Basic",
    "Nc/Price/BorderFew",
    "Nc/Price/BorderSum",
    "Nc/Price/Cover",
    "Nc/Price/Cross",
    "Nc/Price/Hyper",
    "Nc/Price/Law",
    "Nc/Price/LawF",
    "Nc/Price/Network",
    "Nc/Price/Norm",
    "Nc/Rate/Defs",
    "Ov/Core/Basic",
    "Ov/Core/Equi",
    "Ov/Core/Network",
    "Ov/Core/Spec",
    "Ov/Core/Tensor",
    "Ov/Core/Unit",
    "Ov/Core/Wire",
    "Ov/Duality/Abstract",
    "Ov/Duality/Cert",
    "Ov/Duality/Minimal",
    "Ov/Duality/PreSpec",
    "Paper/Crossing",
    "Paper/Extension",
    "Paper/Gauges",
    "Paper/Identity",
    "Paper/Prices",
    "Paper/States",
    "Paper/Tensors",
)


ROUTES = {
    "CMP-005": (
        "Ov/Core/Tensor",
        "Ov/Core/Basic",
        "Ov/Core/Equi",
        "Ov/Core/Network",
        "Ov/Core/Unit",
        "Ov/Core/Wire",
        "Nc/Price/Law",
        "Nc/Price/LawF",
        "Nc/Plus/Interface",
        "Paper/Tensors",
    ),
    "CMP-009": (
        "Nc/Plus/Interface",
        "Nc/Plus/UnitBits",
        "Ov/Duality/Minimal",
        "Paper/Tensors",
    ),
    "CMP-013": (
        "Ov/Core/Spec",
        "Ov/Duality/Abstract",
        "Ov/Duality/Cert",
        "Ov/Duality/PreSpec",
        "Nc/Price/Basic",
        "Nc/Price/Hyper",
        "Nc/Price/Cover",
        "Nc/Price/Norm",
        "Nc/Price/Network",
        "Nc/Rate/Defs",
        "Paper/Gauges",
        "Paper/Extension",
        "Paper/Prices",
    ),
    "CMP-018": (
        "Nc/Cross/Count",
        "Nc/Cross/Data",
        "Nc/Cross/Ident",
        "Nc/Cross/Inv",
        "Nc/Cross/Meix",
        "Nc/Cross/Near",
        "Nc/Cross/One",
        "Nc/Cross/Psi",
        "Nc/Cross/Split",
        "Paper/States",
        "Paper/Identity",
        "Paper/Crossing",
    ),
    "CMP-022": (
        "Ov/Core/Tensor",
        "Nc/Price/Cross",
        "Nc/Price/BorderSum",
        "Nc/Price/BorderFew",
        "Paper/Tensors",
        "Paper/Identity",
        "Paper/Crossing",
    ),
    "CMP-028": ALL_MODULES,
}


def inputs(root, graph, sources):
    rows = {s["path"]: s for s in sources}
    release = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"] and release["revision"] == REVISION, "external release")
    by_id = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    source_paths = {PREFIX + mod + ".lean" for mod in ALL_MODULES}
    require(source_paths == {p for p, r in rows.items() if NOTE in r["review_notes"]}, NOTE)
    audited = {}
    for mod in ALL_MODULES:
        path = PREFIX + mod + ".lean"
        row = rows[path]
        raw = Path(row["location"]).read_bytes()
        source = raw.decode("utf-8-sig")
        snap = row["git_snapshot"]
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, row["line_count"]]]
                and len(source.splitlines()) == row["line_count"] and len(raw) == row["size_bytes"]
                and digest(raw) == row["sha256"] and row["tensor_placement_reading"].strip()
                and row["authority_effect"] == "None" and snap["revision"] == REVISION
                and snap["path"] == "vp-vnp/" + mod + ".lean" and snap["blob"] == git_blob, path)
        entry = by_id[row["id"]]
        prelude, direct = header(source)
        actual = [(e["line"], e["qualifier"], e["module"]) for e in entry["imports"]]
        require(entry["package"] == "vp-vnp" and entry["module"] == mod.replace("/", ".")
                and entry["authority_effect"] == "None" and entry["implicit_init"] == (not prelude)
                and actual == direct and all(e["target"] for e in entry["imports"]), mod)
        audited[mod] = {"id": row["id"], "sha256": row["sha256"], "lines": [1, row["line_count"]],
                        "reading": row["tensor_placement_reading"], "upstream_path": snap["path"],
                        "git_blob": git_blob, "imports": entry["imports"], "implicit_init": not prelude}
    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route is None:
            continue
        key = node["id"]
        refs = sorted(audited[mod]["id"] for mod in ROUTES[key])
        require(route["source_refs"] == refs and set(refs) <= set(node["source_refs"])
                and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["scope"].strip() and route["authority_effect"] == "None", key)
        routes[key] = route
    require(set(routes) == set(ROUTES) and graph[KEY] == RECORD, KEY)
    prelude, direct = header((root / LEAN).read_text(encoding="utf8"))
    require(not prelude and direct == [(1, "", "Std")], LEAN)
    files = [NOTE, LEAN, RUST, "code/check_tensor_placement.py", "code/check_lean_package.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "upstream": release["upstream"], "revision": REVISION, "credit": release["credit"],
            "external_imports_sha256": release["imports_sha256"], "modules": audited, "routes": routes,
            "local_imports": {"lean": ["Init", "Std"], "rust": ["std"]},
            "local_sha256": {f: digest((root / f).read_bytes()) for f in files}}
