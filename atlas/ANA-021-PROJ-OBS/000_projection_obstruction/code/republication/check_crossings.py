"""Independently evaluate sampled quadratic-error threshold brackets at 65 digits."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import platform
import socket

import mpmath as mp


def check_case(row):
    # Every selected relative detuning is exactly representable in binary64.
    delta = mp.mpf(float(row["relative_detuning"]))
    h = (1 + delta) / mp.sqrt(2)
    hamiltonian = mp.matrix([[1, h, h, 0], [h, -1, 0, h], [h, 0, -1, h], [0, h, h, 1]])
    initial = mp.matrix([(2+mp.sqrt(3))/4, mp.mpf(1)/4, mp.mpf(1)/4, (2-mp.sqrt(3))/4])
    hi = int(row["first_grid_index_2"])
    errors = []
    for index in (hi-1, hi):
        t = mp.mpf(index)/4096
        state = mp.expm(-mp.j*t*hamiltonian)*initial
        if abs(mp.fsum(abs(value)**2 for value in state)-1) > mp.mpf("1e-60"):
            raise ValueError("State normalization check failed")
        entropy = 2*abs(state[0]*state[3]-state[1]*state[2])**2
        quadratic = t*t/8
        errors.append(abs(entropy-quadratic)/quadratic)
    if not errors[0] <= mp.mpf("0.01") < errors[1]:
        raise ValueError(f"Independent threshold bracket failed at detuning {delta}")
    return {"delta": mp.nstr(delta, 32), "before_index": hi-1, "after_index": hi,
            "relative_errors": [mp.nstr(value, 36) for value in errors]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    args = parser.parse_args()
    mp.mp.dps = 65
    with args.sweep.open(encoding="utf-8-sig", newline="") as stream:
        cases = [check_case(row) for row in csv.DictReader(stream)]
    if len(cases) != 24:
        raise ValueError("Expected 24 threshold brackets")
    print(json.dumps({"status":"pass", "host":socket.gethostname(), "python":platform.python_version(),
                      "mpmath":mp.__version__, "digits":mp.mp.dps, "grid_denominator":4096,
                      "source_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
                      "sweep_sha256":sha256(args.sweep.read_bytes()).hexdigest(), "cases":cases},indent=2))
