"""Domain checks for fano section."""
from custody import digest
from custody import require
from pathlib import Path
from support.guide_routes import read_guide
from support.phase_count import imports
from support.phase_count import source_bytes
from support.phase_count import source_path
import json


NOTE = "derivations/fano_section.md"


RECORD = "derivations/fano_section.json"


LEAN = "code/FanoSection.lean"


RUST = "code/fano_section.rs"


CORE = "lean4/Computation/FanoRetractionAndMatchgates.lean"


PAPER = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"


NODES = {"CMP-008", "CMP-009", "CMP-015", "CMP-016", "CMP-017", "CMP-018", "CMP-019", "CMP-022"}


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    core, paper = rows[CORE], rows[PAPER]
    for row in (core, paper):
        raw = Path(row["location"]).read_bytes()
        require(digest(raw) == row["sha256"] and row["review_status"] == "reviewed_in_full"
                and row["authority_effect"] == "None" and row["reviewed_ranges"] == [[1, row["line_count"]]]
                and len(raw.decode("utf-8-sig").splitlines()) == row["line_count"], row["path"])
    card = next(n for n in read_guide(graph, sources)["nodes"] if n["id"] == "DER-44983")
    artifacts = card["artifacts"]
    archive = source_bytes(graph, artifacts["receipt_json"])
    checked = json.loads(archive)
    raw = source_bytes(graph, CORE)
    closure = {path: source_bytes(graph, path) for path in checked["import_closure"]}
    closure[CORE] = raw
    depmap = {path: [source_path(m) for m in imports(data)] for path, data in closure.items()}
    hashes = {path: digest(data) for path, data in closure.items()}
    require(artifacts["lean_file"] == checked["source"] == CORE and checked["verified"] is True
            and checked["source_sha256"] == core["sha256"] == hashes[CORE]
            and checked["direct_imports"] == {d: hashes[d] for d in depmap[CORE]}
            and checked["import_closure"] == {d: h for d, h in hashes.items() if d != CORE}
            and set(checked["dependencies"]) == set(artifacts["lean_theorems"])
            and checked["theorems_checked"] == len(checked["dependencies"]) == 39
            and imports((root / LEAN).read_bytes()) == [artifacts["lean_module"]], "guide receipt")
    used = set()
    def follow(path):
        if path not in used:
            used.add(path)
            for dep in depmap[path]:
                follow(dep)
    follow(CORE)
    require(used == set(closure), "transitive Lean imports")
    require(NOTE in core["review_notes"] and core["fano_section_reading"].strip(), CORE)
    routes = {}
    for n in graph["nodes"]:
        route = n.get("supplemental_evidence", {}).get("fano_section")
        if route is not None:
            refs = sorted([core["id"], paper["id"]])
            require(route["source_refs"] == refs and set(refs) <= set(n["source_refs"])
                    and route["authority_effect"] == "None" and route["review_note"] == NOTE
                    and route["receipt"] == RECORD and NOTE in n["review_notes"] and route["scope"].strip(), n["id"])
            routes[n["id"]] = route
    require(set(routes) == NODES and graph["fano_section"] == RECORD, RECORD)
    files = [LEAN, RUST, NOTE, "code/check_fano_section.py", "code/check_phase_count.py",
             "code/check_round_prediction.py", "code/check_stack_projection.py", "code/check_lean_package.py",
             "code/external_imports.py", "code/guide_routes.py", "code/restore_snapshot.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "guide_sha256": graph["guide"]["sha256"],
            "source": {"id": core["id"], "path": CORE, "full_range": [1, core["line_count"]],
                       "reading": core["fano_section_reading"]},
            "comparison": {"id": paper["id"], "sha256": paper["sha256"], "credit": paper["credit"],
                           "path": PAPER, "sections": ["7.5", "7.6"]},
            "guide_card": card["id"], "archived_receipt": artifacts["receipt_json"], "archived_sha256": digest(archive),
            "archived_axioms": checked["dependencies"], "lean_dependencies": depmap, "lean_sha256": hashes,
            "implicit_init": True, "rust_imports": ["std"], "routes": routes,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}
