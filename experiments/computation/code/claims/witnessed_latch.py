"""Domain checks for witnessed latch."""
from custody import source_bytes, tagged_digest
from published import PUBLISHED as ROOT
import hashlib
import json
import re


PREFIX = "experiments/z_jhc/pfp_classical_computation/"


FIXTURE = PREFIX + "evidence/replay_fixtures/fx_wit_fugu_construction/"


MODULES = {"WitnessedInternalTransition", "CanonicalU0Bridge",
           "ClassicalComputationDefinitive", "WitnessedTransitionSupportBridge"}


TARGETS = ("CanonicalU0Bridge", "WitnessedTransitionSupportBridge")


RUST = "code/witnessed_latch.rs"


TESTS = ["bare_exchange_has_only_permutations", "ordered_pairs_allow_several_irreversible_updates",
         "two_copy_latch_descends_without_an_invariant_equal_start"]


RECORD = "derivations/witnessed_latch_evidence.json"


PULSE_RECORD = "derivations/two_pulse_evidence.json"


PULSE_LEAN = "code/TwoPulseProjection.lean"


PULSE_RUST = "code/two_pulse_projection.rs"


PULSE_THEOREMS = ["same_marginals_after_one", "exact_second_pulse", "next_marginals_differ"]


PULSE_TESTS = ["identical_local_states_give_different_next_readouts"]


PAPER = "atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md"


def bindings(sources):
    rows = {row["path"]: row for row in sources}
    modules = {}

    def visit(name):
        if name == "Init" or name in modules:
            return
        key = (PREFIX + "lean4/" if name in MODULES else "lean4/") + name.replace(".", "/") + ".lean"
        row = rows[key]
        imports = re.findall(r"^import (\S+)\s*$", source_bytes(row).decode("utf-8-sig"), re.M)
        for dep in imports:
            visit(dep)
        modules[name] = dict(path=key, source_id=row["id"], sha256=row["sha256"], imports=imports)

    for target in TARGETS:
        visit(target)
    return modules


def fixture(sources):
    rows = {row["path"]: row for row in sources}
    data = {f: source_bytes(rows[FIXTURE + f]) for f in
            ("host_receipt.json", "replay_manifest.json", "raw_output.txt", "provider_meta.json", "rendered_prompt.json")}
    host, manifest, reply, provider = (json.loads(data[f]) for f in
                                      ("host_receipt.json", "replay_manifest.json", "raw_output.txt", "provider_meta.json"))
    receipt = json.dumps(host, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    config = reply["construction"]
    if (tagged_digest(receipt) != manifest["receipt_digest"] or tagged_digest(data["raw_output.txt"]) != manifest["raw_reply_sha256"]
            or tagged_digest(data["rendered_prompt.json"]) != manifest["prompt_sha256"]
            or provider["model_returned"] != "sanitized-fixture" or host["accepted"] is not True
            or host["authority_effect"] != "None" or host["checker_sha256"] != manifest["checker_digest"]
            or config["symmetry_action"] != {"aa": "bb", "bb": "aa", "mu": "mu"}
            or config["transition"] != dict.fromkeys(("aa", "bb", "mu"), "mu")
            or config["readout"] != {"aa": "equal", "bb": "equal", "mu": "different"}):
        raise ValueError("three-state fixture or its custody differs")
    return {f: rows[FIXTURE + f]["sha256"] for f in data}


def inputs(sources):
    return dict(authority_effect="None", modules=bindings(sources), fixture=fixture(sources),
                rust_tests=TESTS, rust_sha256=hashlib.sha256((ROOT / RUST).read_bytes()).hexdigest())


def validate(root, graph, sources):
    saved = json.loads((root / graph["witnessed_latch_evidence"]).read_bytes())
    counts = {k: len(v) for k, v in saved["theorem_axioms"].items()}
    if (graph["witnessed_latch_evidence"] != RECORD or any(saved[k] != v for k, v in inputs(sources).items())
            or counts != {"WitnessedInternalTransition": 40, "CanonicalU0Bridge": 12, "WitnessedTransitionSupportBridge": 7}
            or any(set(v) - {"propext", "Quot.sound"} for m in saved["theorem_axioms"].values() for v in m.values())):
        raise ValueError("witnessed latch evidence differs")
    pulse = json.loads((root / graph["two_pulse_evidence"]).read_bytes())
    if (graph["two_pulse_evidence"] != PULSE_RECORD or any(pulse[k] != v for k, v in pulse_inputs(sources).items())
            or set(pulse["theorem_axioms"]) != {"TwoPulseProjection." + n for n in PULSE_THEOREMS}
            or any(set(v) - {"propext", "Quot.sound"} for v in pulse["theorem_axioms"].values())):
        raise ValueError("two-pulse evidence differs")


def pulse_inputs(sources):
    paper = next(r for r in sources if r["path"] == PAPER)
    source_bytes(paper)
    return dict(authority_effect="None", author="Jeremy H. Carroll", source_id=paper["id"],
                source_sha256=paper["sha256"], source_lines=[[128, 141], [2244, 2252]],
                rust_tests=PULSE_TESTS, local_sha256={key: hashlib.sha256((ROOT / key).read_bytes()).hexdigest()
                                                     for key in (PULSE_LEAN, PULSE_RUST)})
