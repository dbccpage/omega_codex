"""Emit results from the two Python reference functions for the Rust integration test."""

import math
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.bspline_basis import cubic_bspline_centered
from src.panel_search import PanelSearchExhausted, first_feasible_panel


def panel_case(lower, upper, step, threshold):
    try:
        result = first_feasible_panel(lambda n: n >= threshold, lower, upper, step=step)
        verdict = f"found={result}"
    except PanelSearchExhausted as exc:
        verdict = f"exhausted={exc.last_checked}"
    except ValueError as exc:
        verdict = "empty" if "no admissible" in str(exc) else "invalid"
    print("panel", lower, upper, step, threshold, verdict)


def bits(x):
    return struct.pack(">d", x).hex()


def main():
    for step in (1, 2, 3):
        for lower in range(1, 10):
            for upper in range(lower, 14):
                for threshold in range(16):
                    panel_case(lower, upper, step, threshold)
    maximum = 2**64 - 1
    for case in ((0, 4, 1, 1), (5, 4, 1, 4), (1, 4, 0, 1),
                 (maximum - 3, maximum, 2, maximum - 1), (maximum, maximum, maximum, maximum)):
        panel_case(*case)

    samples = [n / 32 for n in range(-96, 97)]
    samples += [math.nextafter(k, direction) for k in (-2., -1., 0., 1., 2.)
                for direction in (-math.inf, math.inf)]
    samples += [-0.0, math.inf, -math.inf, math.nan]
    for x in samples:
        print("spline", bits(x), bits(cubic_bspline_centered(x)))


if __name__ == "__main__":
    main()
