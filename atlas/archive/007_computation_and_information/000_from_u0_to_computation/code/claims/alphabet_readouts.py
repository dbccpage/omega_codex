"""Domain checks for alphabet readouts."""
from custody import digest
from custody import require
from support.query_and_sat import binding
from support.round_prediction import blob
import json
import re


NOTE = "derivations/alphabet_readouts.md"


GENESIS = "fm/lean/Studies/GenesisComputation.lean"


PROFILE = "fm/lean/Studies/ProfilePreorderAndGenerator.lean"


ARCHIVE = "dag/derivations/01_pregenesis/evidence/lean_receipts/profile_preorder_and_generator_verification.json"


LEAN = "code/AlphabetReadouts.lean"


RUST = "code/alphabet_readouts.rs"


MODULES = ["PrimitiveDifference", "MirrorNonIdentification", "TorsorAndOperations", "ZeroEquivalence", "ProfilePreorderAndGenerator"]


def inputs(root, graph, sources):
    rows = {r["path"]: r for r in sources}
    archive = blob(graph, ARCHIVE)
    archived = json.loads(archive)
    paths = {**archived["import_closure"], PROFILE: archived["source_sha256"], GENESIS: rows[GENESIS]["sha256"]}
    require(set(paths) == {GENESIS, *["lean4/" + name + ".lean" for name in MODULES]}, ARCHIVE)
    bindings = {p: binding(rows[p]) for p in paths}
    for p, expected in paths.items():
        require(digest(blob(graph, p)) == bindings[p]["sha256"] == expected, p)
    for p in [PROFILE, GENESIS]:
        require(NOTE in rows[p]["review_notes"], p)
    files = [NOTE, LEAN, RUST, "code/check_alphabet_readouts.py", "code/check_round_prediction.py",
             "code/check_query_and_sat.py", "code/check_stack_projection.py", "code/check_lean_package.py", "code/external_imports.py"]
    return {"guide_revision": graph["guide"]["repository_revision"], "source_bindings": bindings,
            "binary_source_imports": re.findall(r"^import (.+)$", blob(graph, GENESIS).decode("utf-8-sig"), re.M),
            "historical_profile_receipt": {"path": ARCHIVE, "sha256": digest(archive), "toolchain": archived["toolchain"]},
            "local_sha256": {p: digest((root / p).read_bytes()) for p in files}}
