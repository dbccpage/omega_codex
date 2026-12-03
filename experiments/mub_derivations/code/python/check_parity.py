"""Compare independent exact Python calculations with JSON from the Rust CLI."""
import json
from pathlib import Path
import subprocess
import sys

import reference

RUNNER = Path(__file__).with_name("mub_invariant_systems.py")


def compare(arguments):
    expected = reference.report(arguments)
    output = subprocess.check_output([sys.executable, str(RUNNER), *arguments])
    actual = json.loads(output)
    if actual != expected:
        raise ValueError(f"{arguments}: Rust {actual!r} differs from Python {expected!r}")
    print("PASS", *arguments)


def main():
    compare(["cube-fibers"])
    compare(["quaternionic-quartet"])
    compare(["two-circulant"])
    compare(["frame-potential"])
    for inputs in (("6671528671451/39062500000000", "1/40", "1/1000"),
                   ("64021/375000", "1/40", "1/1000"), ("0", "0", "0")):
        compare(["agreement-margin", *inputs])


if __name__ == "__main__":
    main()
