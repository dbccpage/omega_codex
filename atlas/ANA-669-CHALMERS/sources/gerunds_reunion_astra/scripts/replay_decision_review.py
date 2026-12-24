"""Replay the five decision-review controls with stdlib Python and two standalone Rust test binaries."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASELINE = "docs/evidence/lamp_module_replay.json"
RUST_ADDITIONS = {
    "living_decision": {
        "local_input_availability_and_gate_delivery_are_separate",
        "pre_cue_minimax_changes_with_the_branch_map",
    },
    "lamp_and_reserve": {
        "a_correct_forecast_can_be_refused_and_a_success_can_have_a_false_premise",
    },
}
PYTHON_CONTROLS = {
    "test_one_pulse_collision_and_two_pulse_affine_repair",
    "test_bounded_rate_or_timestamp_preserves_ambiguity",
    "test_integrated_films_collide_and_half_exposure_separates",
    "test_instantaneous_samples_miss_a_gesture_between_openings",
    "test_all_four_cue_to_branch_maps",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args):
    process = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, errors="replace")
    if process.returncode:
        raise RuntimeError(f"{args[0]} failed ({process.returncode})\n{process.stdout}")
    return process.stdout.strip()


def verify_names(output, pattern, expected):
    names = re.findall(pattern, output, re.MULTILINE)
    if set(names) != expected or len(names) != len(expected):
        raise ValueError(f"Expected {sorted(expected)}, observed {names}\n{output}")
    return sorted(names)


def replay():
    baseline = json.loads((ROOT / BASELINE).read_bytes())
    core = ROOT.parents[1] / baseline["core_box_path"]
    if digest(core) != baseline["core_box_sha256"]:
        raise ValueError("The binary-box source differs from the declared comparison revision")
    inputs = ["code/python/replay.py", "code/python/test_replay.py", "scripts/replay_decision_review.py"]
    inputs += [f"code/rust/tests/{suite}.rs" for suite in RUST_ADDITIONS]
    hashes = {name: digest(ROOT / name) for name in inputs}
    py_args = ["-B", "-I", "-m", "unittest", "discover", "-s", "code/python", "-p", "test_replay.py", "-v"]
    output = run([sys.executable, *py_args])
    py_names = verify_names(output, r"^(test_\w+) \([^\n]+\) \.\.\. ok$", PYTHON_CONTROLS)
    rust = {}
    with tempfile.TemporaryDirectory(prefix="reunion-review-rust-") as directory:
        for suite, additions in RUST_ADDITIONS.items():
            binary = Path(directory) / (suite + (".exe" if os.name == "nt" else ""))
            args = ["--edition=2021", "--test", f"code/rust/tests/{suite}.rs"]
            run(["rustc", *args, "-o", binary])
            output = run([binary, "--test-threads=1"])
            original = {row.removeprefix("test ").removesuffix(" ... ok") for row in baseline["rust"][suite]}
            names = verify_names(output, r"^test (\w+) \.\.\. ok$", original | additions)
            if f"test result: ok. {len(names)} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;" not in output:
                raise ValueError(f"Unexpected Rust summary for {suite}\n{output}")
            rust[suite] = {"compile_args": args, "run_args": ["--test-threads=1"],
                           "passed": len(names), "tests": names}
    if hashes != {name: digest(ROOT / name) for name in inputs} or digest(core) != baseline["core_box_sha256"]:
        raise ValueError("A verification input changed during the run")
    return {
        "scope": "Five review controls. Fresh Python and two Rust suites. Earlier Lean results belong to their recorded sources.",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "baseline_receipt_sha256": digest(ROOT / BASELINE),
        "core": {"revision": baseline["core_revision"], "path": baseline["core_box_path"], "sha256": digest(core)},
        "source_sha256": hashes,
        "python": {"version": sys.version.split()[0], "args": py_args, "passed": len(py_names), "tests": py_names},
        "rustc": run(["rustc", "--version"]).splitlines()[-1],
        "rust": rust,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, help="write a new JSON receipt at this path")
    args = parser.parse_args()
    if args.receipt and args.receipt.exists():
        parser.error("Choose a new receipt filename")
    try:
        record = replay()
        if args.receipt:
            with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
                out.write(json.dumps(record, indent=2) + "\n")
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(1, f"Decision review failed: {error}\n")
    print(f"Passed {record['python']['passed']} Python controls.")
    for suite, result in record["rust"].items():
        print(f"{suite}: {result['passed']} Rust tests passed.")


if __name__ == "__main__":
    main()
