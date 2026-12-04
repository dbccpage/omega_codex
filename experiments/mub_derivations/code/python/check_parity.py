"""Compare independent exact Python calculations with JSON from the Rust CLI."""
import argparse
import copy
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys

import ct_seed_geometry as geometry
import reference

RUNNER = Path(__file__).with_name("mub_invariant_systems.py")


def compare(arguments):
    expected = reference.report(arguments)
    output = subprocess.check_output([sys.executable, str(RUNNER), *arguments])
    actual = json.loads(output)
    if actual != expected:
        raise ValueError(f"{arguments}: Rust {actual!r} differs from Python {expected!r}")
    print("PASS", *arguments)


def check_geometry():
    binary = os.environ.get("MUB_CT_GEOMETRY_BIN")
    command = [binary] if binary else [
        "cargo", "run", "--quiet", "--locked", "--offline", "--manifest-path",
        str(RUNNER.resolve().parents[4] / "code/rust/Cargo.toml"),
        "-p", "omega_mub_math", "--bin", "ct_seed_geometry",
    ]
    packet = geometry.read_packet()
    origin = [0]*4

    def check(label, data, expected, code):
        actual = geometry.replay(data)
        rust = subprocess.run(command, input=json.dumps(data), capture_output=True, text=True)
        if rust.returncode != code or actual != expected or json.loads(rust.stdout) != expected:
            raise ValueError(f"{label}: Python {actual}, Rust {rust.returncode}: {rust.stdout} {rust.stderr}")
        print("PASS", label)

    check("seed-2312-geometry", packet, dict(seed=2312, scope="all", splits=1,
          cells_contained=16, center_side_roots=32, normal_form_leaves_replayed=0), 0)
    for value in ("0x0.0p+0", "-0x1.0p-10"):
        invalid_seed = copy.deepcopy(packet)
        invalid_seed["seed"]["r"] = value
        check(f"nonpositive_seed_radius_{value}", invalid_seed,
              dict(seed=2312, refusal="nonpositive_seed_radius", cell=None), 1)
    for label in ("seed", "leaf"):
        invalid = copy.deepcopy(packet)
        chart = invalid["seed"] if label == "seed" else invalid["leaves"][0]["chart"]
        chart["theta0"].append("0x0.0p+0")
        try:
            geometry.replay(invalid)
        except ValueError as error:
            if str(error) != f"expected a four-dimensional {label} chart":
                raise
        else:
            raise ValueError(f"Python accepted a five-dimensional {label} center")
        rust = subprocess.run(command, input=json.dumps(invalid), capture_output=True, text=True)
        if rust.returncode != 1 or rust.stdout or not rust.stderr.strip():
            raise ValueError(f"unexpected Rust {label} shape result: {rust}")
        print("PASS", f"invalid_{label}_dimension")
    smaller = copy.deepcopy(packet)
    smaller["leaves"][0]["chart"]["r"] = packet["seed"]["r"]
    check("invalid_leaf_rejected", smaller, dict(seed=2312, refusal="cell_not_contained", cell=origin), 1)
    wrong_phase = copy.deepcopy(packet)
    phases = wrong_phase["leaves"][0]["horizontal_phases"]
    phases[9] = phases[10]
    check("center_side_rejected", wrong_phase, dict(seed=2312, refusal="center_side_not_certified", cell=origin), 1)
    wrong_sign = copy.deepcopy(packet)
    wrong_sign["seed"]["o"] *= -1
    for leaf in wrong_sign["leaves"]:
        leaf["chart"]["o"] *= -1
    check("center_orientation_rejected", wrong_sign, dict(seed=2312, refusal="center_side_not_certified", cell=origin), 1)
    gap = copy.deepcopy(packet)
    # Bounds are stored in units of seed radius. Remove 10^-12 in chart coordinates.
    gap["leaves"][0]["bounds"][0][1] = str(-Fraction(1, 10**12) / geometry.rational(packet["seed"]["r"]))
    check("incomplete_split_rejected", gap, dict(seed=2312, refusal="incomplete_split", cell=origin), 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ct-seed-geometry", action="store_true", help="run only the seed 2312 geometry controls")
    args = parser.parse_args()
    check_geometry()
    if args.ct_seed_geometry:
        return
    compare(["cube-fibers"])
    compare(["quaternionic-quartet"])
    compare(["two-circulant"])
    compare(["frame-potential"])
    for inputs in (("6671528671451/39062500000000", "1/40", "1/1000"),
                   ("64021/375000", "1/40", "1/1000"), ("0", "0", "0")):
        compare(["agreement-margin", *inputs])


if __name__ == "__main__":
    main()
