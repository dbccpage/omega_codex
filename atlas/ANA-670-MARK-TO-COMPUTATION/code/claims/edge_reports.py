"""Domain checks for edge reports."""
from custody import digest
from custody import require
from pathlib import Path
from support.external_imports import header
from support.guide_routes import read_guide
from support.phase_count import imports
from support.phase_count import source_bytes
from support.phase_count import source_path
import hashlib
import json


KEY = "edge_reports"


NOTE = "derivations/edge_reports.md"


RECORD = "derivations/edge_reports.json"


LEAN = "code/EdgeReports.lean"


RUST = "code/edge_reports.rs"


REVISION = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


PREFIX = "experiments/anthropic_math_ideas/eth/proof/networks/"


DEPENDENCIES = ("WitnessedDifference.SignedGraphBalance", "Computation.TagColouring")


GROUPS = {
    "Eight": "SecNetworks_Clique SecNetworks_Defs SecNetworks_Grouping SecNetworks_LemGrouping SecNetworks_Tables",
    "Eight/ViaGrouping": "Defs Display Keeps LemGrouping Main Search Table",
    "Groundwork/Cross": "Bit Cuts",
    "Groundwork/Net": "Calculus Colouring ColouringNet Defs Net",
    "SingleBitPieces/Level": "Arith Pieces Presents",
    "SingleBitPieces": "SecCrossing_PolyA SecNetworks_LemGrouping SecProof_Cost SecPseudocode_Levels",
    "Value": "Blocks Clique Defs End Joint Sums Words",
    "Variance": "Cov Defs Grouping Var",
}


EXTERNAL = tuple(f"{folder}/{name}" for folder, names in GROUPS.items() for name in names.split())


ROUTES = {
    "CMP-004": (
        "TagColouring",
        "SingleBitPieces/Level/Pieces",
        "Groundwork/Net/Colouring",
    ),
    "CMP-008": (
        "TagColouring",
        "Variance/Cov",
        "Variance/Var",
        "Groundwork/Net/Colouring",
    ),
    "CMP-009": (
        "Value/Blocks",
        "Value/Words",
        "Value/Clique",
        "Eight/SecNetworks_Tables",
        "Groundwork/Net/Net",
    ),
    "CMP-013": (
        "Eight/ViaGrouping/Defs",
        "Eight/ViaGrouping/Search",
        "Eight/ViaGrouping/Table",
        "Eight/ViaGrouping/Main",
        "Eight/ViaGrouping/Keeps",
        "SingleBitPieces/Level/Arith",
        "SingleBitPieces/Level/Presents",
        "Eight/SecNetworks_Clique",
        "SingleBitPieces/SecProof_Cost",
    ),
    "CMP-015": (
        "TagColouring",
        "Eight/SecNetworks_Defs",
        "Eight/ViaGrouping/Search",
        "Variance/Grouping",
    ),
    "CMP-016": (
        "TagColouring",
        "Eight/SecNetworks_LemGrouping",
        "Eight/ViaGrouping/LemGrouping",
    ),
    "CMP-018": (
        "TagColouring",
        "Value/Joint",
        "Value/Sums",
        "Value/End",
        "Value/Blocks",
        "Variance/Var",
        "Groundwork/Net/Calculus",
    ),
    "CMP-022": (
        "Groundwork/Cross/Bit",
        "Groundwork/Cross/Cuts",
        "Groundwork/Net/Net",
        "Groundwork/Net/Calculus",
        "Value/End",
        "Value/Sums",
    ),
    "CMP-031": (
        "Groundwork/Net/Colouring",
        "Eight/SecNetworks_Grouping",
        "Variance/Defs",
        "Variance/Cov",
        "Variance/Var",
        "Variance/Grouping",
        "TagColouring",
    ),
    "CMP-029": EXTERNAL,
}


def inputs(root, graph, sources):
    paths = {name: PREFIX + name + ".lean" for name in EXTERNAL}
    paths["TagColouring"] = source_path(DEPENDENCIES[-1])
    selected = {r["path"]: r for r in sources if NOTE in r["review_notes"]}
    require(set(selected) == set(paths.values()), NOTE)
    release = json.loads((root / graph["external_complexity_evidence"]).read_bytes())
    ledger = (root / release["imports"]).read_bytes()
    require(digest(ledger) == release["imports_sha256"] and release["revision"] == REVISION, "external release")
    by_id = {e["source_id"]: e for e in map(json.loads, ledger.splitlines())}
    modules = {}
    for mod, path in paths.items():
        row = selected[path]
        raw = Path(row["location"]).read_bytes()
        source = raw.decode("utf-8-sig")
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, row["line_count"]]]
                and len(source.splitlines()) == row["line_count"] and len(raw) == row["size_bytes"]
                and digest(raw) == row["sha256"] and row["edge_report_reading"].strip()
                and row["authority_effect"] == "None", path)
        binding = {"id": row["id"], "sha256": digest(raw), "lines": [1, row["line_count"]],
                   "reading": row["edge_report_reading"]}
        if mod == "TagColouring":
            require(raw == source_bytes(graph, path) and imports(raw) == [DEPENDENCIES[0]], path)
            binding["imports"] = imports(raw)
        else:
            snap = row["git_snapshot"]
            oid = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
            require(snap["revision"] == REVISION and snap["blob"] == oid
                    and snap["path"] == "eth/proof/networks/" + mod + ".lean", path)
            prelude, direct = header(source)
            entry = by_id[row["id"]]
            actual = [(e["line"], e["qualifier"], e["module"]) for e in entry["imports"]]
            require(entry["package"] == "eth" and entry["module"] == mod.replace("/", ".")
                    and entry["implicit_init"] == (not prelude) and entry["authority_effect"] == "None"
                    and actual == direct and all(e["target"] for e in entry["imports"]), mod)
            binding.update(upstream_path=snap["path"], git_blob=oid, imports=entry["imports"], implicit_init=not prelude)
        modules[mod] = binding

    card = next(n for n in read_guide(graph, sources)["nodes"] if n["id"] == "DER-192")
    artifacts = card["artifacts"]
    archive = source_bytes(graph, artifacts["receipt_json"])
    checked = json.loads(archive)
    dep = source_path(DEPENDENCIES[0])
    dep_bytes = source_bytes(graph, dep)
    require(checked["verified"] is True and checked["source"] == artifacts["lean_file"] == paths["TagColouring"]
            and checked["source_sha256"] == modules["TagColouring"]["sha256"]
            and checked["theorems_checked"] == len(checked["dependencies"]) == 78
            and checked["direct_imports"] == checked["import_closure"] == {dep: digest(dep_bytes)}
            and imports(dep_bytes) == [] and imports((root / LEAN).read_bytes()) == [DEPENDENCIES[-1]], "DER-192")

    routes = {}
    for node in graph["nodes"]:
        route = node.get("supplemental_evidence", {}).get(KEY)
        if route is None:
            continue
        key = node["id"]
        refs = sorted(modules[mod]["id"] for mod in ROUTES[key])
        require(route["source_refs"] == refs and set(refs) <= set(node["source_refs"])
                and route["receipt"] == RECORD and route["review_note"] == NOTE and NOTE in node["review_notes"]
                and route["scope"].strip() and route["authority_effect"] == "None", key)
        routes[key] = route
    require(set(routes) == set(ROUTES) and graph[KEY] == RECORD, KEY)
    files = [NOTE, LEAN, RUST, "code/check_edge_reports.py", "code/check_phase_count.py", "code/guide_routes.py",
             "code/restore_snapshot.py", "code/check_round_prediction.py", "code/check_stack_projection.py",
             "code/check_lean_package.py", "code/external_imports.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "guide_card": card["id"], "archive_path": artifacts["receipt_json"], "archive_sha256": digest(archive),
            "direct_omega_dependencies": checked["direct_imports"], "native_implicit_init": True,
            "rust_imports": ["std"], "upstream": release["upstream"], "external_revision": REVISION,
            "external_credit": release["credit"], "external_imports_sha256": release["imports_sha256"],
            "modules": modules, "routes": routes, "local_sha256": {f: digest((root / f).read_bytes()) for f in files}}
