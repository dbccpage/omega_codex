"""Bind the source readings on U0 to the archived Lean builds and the finite Rust controls."""
import argparse
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, require
from external_imports import digest

KEY = "orientation_readout"
NOTE = "derivations/orientation_readout.md"
RECORD = "derivations/orientation_readout.json"
CONTROL = "code/primitive_controls.rs"
RELOCATED = "dag/derivations/08_spine/unnamed_structure/lean_receipts/relocation/"
WDP = "lean4/WitnessedDifference/TwonessSupply.lean"
SOURCES = {
    WDP: ("dag/derivations/06_wdp/evidence/lean_receipts/wdp_twoness_supply_verification.json",
          ["floor_supply_iff_bool_embeds", "two_not_from_forward_property", "boolSeparation_wlem"]),
}
for name, anchors in {
    "C1/Yardstick": ["local_iff_initial", "oneOcc_not_atom", "u0_scope"],
    "C2/Presentations": ["free_single_orbit_is_involutive", "occurrence_roundtrips", "maps_to_bool_iff_decidable"],
    "C5/Reflective": ["prop_iso_iff_readout", "checker_realizes_pair"],
    "C5/ReflectionBridges": ["prop_readout_iff_unique_choice", "checker_image_iso", "checker_encoded_verdicts"],
}.items():
    SOURCES["lean4/Research/UnnamedStructure/" + name + ".lean"] = (
        RELOCATED + name.replace("/", "_") + ".replay-2026-11-24.json", anchors)


def inspect(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    revision = graph["guide"]["repository_revision"]

    @lru_cache(maxsize=None)
    def blob(path):
        return subprocess.check_output(["git", "-C", graph["source_root"], "show", revision + ":" + path])

    result = {}
    for path, (archive, anchors) in SOURCES.items():
        row = rows[path]
        raw = blob(path)
        require(raw == Path(row["location"]).read_bytes() and row["sha256"] == digest(raw), path)
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["reviewed_ranges"] == [[1, len(lines)]] and row["review_status"] == "reviewed_in_full"
                and row["line_count"] == len(lines) and NOTE in row["review_notes"], path)
        bindings = {}
        for anchor in anchors:
            found = [i for i, line in enumerate(lines, 1) if re.match(r"^theorem " + anchor + r"\b", line)]
            require(len(found) == 1, anchor)
            bindings[anchor] = found[0]
        recorded = json.loads(blob(archive))
        require(recorded["verified"] and recorded["source"] == path and recorded["source_sha256"] == digest(raw)
                and recorded["toolchain"] == "leanprover/lean4:v4.33.0"
                and recorded["theorems_checked"] == len(recorded["dependencies"])
                and set(anchors) <= {s.rsplit(".", 1)[-1] for s in recorded["dependencies"]}, archive)
        direct = {"lean4/" + mod.replace(".", "/") + ".lean" for mod in re.findall(r"^import ([\w.]+)$", raw.decode(), re.M)}
        require(direct == set(recorded["direct_imports"]), path)
        for dep, sha in recorded["import_closure"].items():
            require(digest(blob(dep)) == sha, dep)
        require(all(recorded["import_closure"][k] == v for k, v in recorded["direct_imports"].items()), archive)
        result[path] = {"source_id": row["id"], "sha256": digest(raw), "lines_read": [1, len(lines)], "anchors": bindings,
                        "scope": row["orientation_readout_review"], "archived_receipt": archive, "receipt_sha256": digest(blob(archive)),
                        **{k: recorded[k] for k in ("toolchain", "lean_version", "direct_imports", "import_closure", "dependencies")}}
    control = json.loads((root / graph["foundation_evidence"]).read_bytes())["current_checks"]["finite_relations"]
    require(control["source"] == CONTROL and digest((root / CONTROL).read_bytes()) == control["sha256"], CONTROL)
    return {"guide_revision": revision, "lean_archives": result, "finite_rust": control,
            "local_sha256": {p: digest((root / p).read_bytes()) for p in [NOTE, "code/check_orientation_readout.py"]}}


def validate(root, graph, sources):
    report = json.loads((root / RECORD).read_bytes())
    require(graph[KEY] == RECORD and report["authority_effect"] == "None" and report["inputs"] == inspect(root, graph, sources), RECORD)
    by_path = {s["path"]: s["id"] for s in sources}
    all_ids = {by_path[p] for p in SOURCES}
    linked = set()
    for n in graph["nodes"]:
        evidence = n.get("supplemental_evidence", {}).get(KEY)
        if evidence:
            ids = set(evidence["source_refs"])
            require(ids and ids <= all_ids and ids <= set(n["source_refs"]) and evidence["receipt"] == RECORD
                    and evidence["review_note"] == NOTE and NOTE in n["review_notes"] and evidence["authority_effect"] == "None", n["id"])
            linked.update(ids)
    require(all_ids == linked, RECORD)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    info = inspect(ROOT, graph, sources)
    control = info["finite_rust"]
    require(subprocess.check_output(["rustc", "--version"], encoding="utf8").strip() == control["toolchain"], CONTROL)
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / ("readouts.exe" if os.name == "nt" else "readouts")
        subprocess.run(["rustc", "--edition=2021", str(ROOT / CONTROL), "-o", str(test)], check=True)
        require(json.loads(subprocess.check_output([str(test)])) == control["result"], CONTROL)
    result = {"authority_effect": "None", "inputs": info}
    if args.record:
        (ROOT / RECORD).write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf8", newline="\n")
    else:
        require(json.loads((ROOT / RECORD).read_bytes()) == result, RECORD)
    validate(ROOT, graph, sources)
    count = sum(len(m["dependencies"]) for m in info["lean_archives"].values())
    print(f"{len(SOURCES)} matching Lean archives, {count} archived theorem reports, finite Rust controls replayed.")


if __name__ == "__main__":
    main()
