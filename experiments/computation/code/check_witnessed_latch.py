"""Replay the canonical U0 bridge and compare its three-state model with the fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_reader_sources import ROOT, source_bytes
from check_stack_projection import lean_dependencies, rust_controls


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
    def digest(raw):
        return "sha256:" + hashlib.sha256(raw).hexdigest()
    receipt = json.dumps(host, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    config = reply["construction"]
    if (digest(receipt) != manifest["receipt_digest"] or digest(data["raw_output.txt"]) != manifest["raw_reply_sha256"]
            or digest(data["rendered_prompt.json"]) != manifest["prompt_sha256"]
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


def replay(sources):
    result = inputs(sources)
    rows = {row["path"]: row for row in sources}
    pin = (ROOT.parents[1] / "lean-toolchain").read_text().strip()
    if pin != "leanprover/lean4:v4.33.0":
        raise ValueError(pin)
    env = dict(os.environ, ELAN_TOOLCHAIN=pin)
    result["lean_version"] = subprocess.check_output(["lean", "--version"], env=env, encoding="utf8").strip()
    if "version 4.33.0," not in result["lean_version"]:
        raise ValueError(result["lean_version"])
    result["theorem_axioms"] = {}
    with tempfile.TemporaryDirectory() as temp:
        env["LEAN_PATH"] = temp
        for name, item in result["modules"].items():
            path = Path(temp, name.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source_bytes(rows[item["path"]]))
            run = subprocess.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)], cwd=temp, env=env,
                                 encoding="utf8", capture_output=True)
            if run.returncode:
                raise ValueError(run.stdout + run.stderr)
            if name in MODULES - {"ClassicalComputationDefinitive"}:
                deps = {n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", run.stdout)}
                for n, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", run.stdout):
                    deps[n] = [ax.strip() for ax in names.split(",")]
                queries = sum(line.startswith("#print axioms ") for line in path.read_text(encoding="utf-8-sig").splitlines())
                if len(deps) != queries or not queries or any(set(v) - {"propext", "Quot.sound"} for v in deps.values()):
                    raise ValueError(f"unexpected axiom report for {name}: {run.stdout}")
                result["theorem_axioms"][name] = deps
    rust_controls(RUST, TESTS)
    result["rust_version"] = subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()
    return result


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


def replay_pulses(sources):
    host = ROOT.parents[1]
    result = pulse_inputs(sources)
    result["lean_version"] = subprocess.check_output(["lean", "--version"], cwd=host, encoding="utf8").strip()
    if (host / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.0" or "version 4.33.0," not in result["lean_version"]:
        raise ValueError(result["lean_version"])
    result["theorem_axioms"] = lean_dependencies(PULSE_LEAN, "TwoPulseProjection", PULSE_THEOREMS, host)
    rust_controls(PULSE_RUST, PULSE_TESTS)
    result["rust_version"] = subprocess.check_output(["rustc", "--version"], encoding="utf8").strip()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--two-pulse", action="store_true")
    args = parser.parse_args()
    sources = [json.loads(line) for line in (ROOT / "source_inventory.jsonl").read_bytes().splitlines()]
    result = replay_pulses(sources) if args.two_pulse else replay(sources)
    path = ROOT / (PULSE_RECORD if args.two_pulse else RECORD)
    if args.record:
        path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n")
    elif json.loads(path.read_bytes()) != result:
        raise ValueError("replay differs from the recorded latch check")
    print("Checked the two-pulse obstruction." if args.two_pulse else "Checked 59 Lean declarations and three finite Rust controls.")
