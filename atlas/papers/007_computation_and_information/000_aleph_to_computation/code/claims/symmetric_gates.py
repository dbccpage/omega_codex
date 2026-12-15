"""Domain checks for symmetric gates."""
from custody import digest
from custody import require
from functools import lru_cache
from support.external_imports import checked_text
from support.external_imports import header
from support.query_and_sat import binding
import json
import re
import subprocess


NOTE = "derivations/symmetric_gates.md"


LEAN = "code/SymmetricGates.lean"


RUST = "code/symmetric_gates.rs"


PATCH = "lean4/Computation/ParsimoniousPatchAlgebra.lean"


RECEIPTS = {
    "fm/lean/MirrorNonIdentification.lean": "01_pregenesis/lean_receipts/mirror_non_identification_verification.json",
    "fm/lean/TorsorAndOperations.lean": "01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json",
    "fm/lean/Studies/ZeroEquivalence.lean": "01_pregenesis/lean_receipts/zero_equivalence_verification.json",
    "lean4/Computation/LocalReplacementObstructions.lean": "29_computation/evidence/lean_receipts/computation_local_replacement_obstructions_verification.json",
    PATCH: "29_computation/evidence/lean_receipts/computation_parsimonious_patch_algebra_verification.json",
}


def inputs(root, graph, sources):
    revision = graph["guide"]["repository_revision"]
    rows = {row["path"]: row for row in sources}

    @lru_cache(maxsize=None)
    def blob(path):
        return subprocess.check_output(["git", "-C", graph["source_root"], "show", revision + ":" + path])

    modules = {}
    for path, suffix in RECEIPTS.items():
        row = rows[path]
        source = checked_text(row)
        info = binding(row)
        scope = row["symmetric_gate_review"]
        archive = "dag/derivations/" + suffix
        data = json.loads(blob(archive))
        require(NOTE in row["review_notes"] and scope["scope"] and data["verified"] is True
                and data["source"] == path and info["sha256"] == digest(blob(path)) == data["source_sha256"]
                and data["theorems_checked"] == len(data["dependencies"])
                and data["toolchain"] == "leanprover/lean4:v4.33.0", path)
        anchors = {}
        for name in scope["declarations"]:
            lines = [i for i, line in enumerate(source.splitlines(), 1) if re.match(r"^theorem " + re.escape(name) + r"\b", line)]
            require(len(lines) == 1 and name in data["dependencies"], name)
            anchors[name] = lines[0]
        _, sites = header(source)
        require(set(data["direct_imports"]) == {"lean4/" + m.replace(".", "/") + ".lean" for _, _, m in sites}
                and all(data["import_closure"][p] == h for p, h in data["direct_imports"].items()), path)
        for dep, expected in data["import_closure"].items():
            require(digest(blob(dep)) == expected, dep)
        modules[path] = {**info, **scope, "declaration_lines": anchors, "archive": archive,
                         "archive_sha256": digest(blob(archive)),
                         **{k: data[k] for k in ("direct_imports", "import_closure", "dependencies", "lean_version")}}
    section = "lean4/Computation/DifferencePatchAlgebra.lean"
    row = rows[section]
    path = "dag/derivations/29_computation/evidence/lean_receipts/computation_difference_patch_algebra_verification.json"
    archive = json.loads(blob(path))
    source = checked_text(row).splitlines()
    names = ["twoEdgeTree_boundary_iff", "twoEdgeTree_count_histogram"]
    require(all(any(lo <= i and hi >= j for lo, hi in row["reviewed_ranges"]) for i, j in [(870, 899)])
            and row["sha256"] == digest(blob(section)) == archive["source_sha256"] and archive["verified"]
            and archive["source"] == section and NOTE in row["review_notes"]
            and all(any(line.startswith("theorem " + name + " ") for line in source[869:899]) for name in names), section)
    modules[section] = {"source_id": row["id"], "sha256": row["sha256"], "section": [870, 899],
                        "archive": path, "archive_sha256": digest(blob(path)),
                        "declaration_dependencies": {name: archive["dependencies"][name] for name in names}}
    files = [NOTE, LEAN, RUST, "code/check_symmetric_gates.py", "code/check_lean_package.py",
             "code/check_query_and_sat.py", "code/check_stack_projection.py", "code/external_imports.py"]
    return {"guide_revision": revision, "credit": "Omega Codex, pinned project sources and their verification records",
            "modules": modules, "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}
