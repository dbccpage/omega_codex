# SPDX-License-Identifier: Apache-2.0
"""Replay Erlwein's disk partition using integer Newton proposals and exact ball checks."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys


def trunc(num, den):
    """Divide by a positive denominator, rounding toward zero."""
    return num // den if num >= 0 else -((-num) // den)


def integer_centers(ball, sign):
    from curvature import B, Q
    scale = 10 * Q

    def mul(z, w):
        x, y = z
        a, b = w
        return trunc(x*a-y*b, scale), trunc(x*b+y*a, scale)

    def rounded(x):
        return trunc(x + (5 if x >= 0 else -5), 10)

    height = isqrt(3 * scale**2) // 2
    centers = []
    for x, y in ((-scale//2, -height), (scale, 0), (-scale//2, height)):
        for step in range(1, 9):
            a = trunc(10 * sign * step * ball.x, 8)
            b = trunc(10 * sign * step * ball.y, 8)
            for _ in range(10):
                z = (x, y)
                dx, dy = mul((3*x-2*a, 3*y-2*b), z)
                dx, dy = dx+a, dy-b
                norm = dx*dx + dy*dy
                if norm < 10**8:
                    raise ArithmeticError("Newton proposal collision")
                rx, ry = mul((x-a, y-b), z)
                rx, ry = mul((rx+a, ry-b), z)
                rx -= scale
                x -= trunc((rx*dx+ry*dy)*scale, norm)
                y -= trunc((ry*dx-rx*dy)*scale, norm)
        centers.append(B(rounded(x), rounded(y)))
    return centers


def load_disk(grid):
    # The caller has authenticated the archive and verified the original family kit.
    sys.path.insert(0, str(grid))
    import verify_disk
    import curvature
    curvature.center_root = integer_centers
    return verify_disk


def replay(grid):
    disk = load_disk(grid)
    node_args = [(i, j, 3) for i in range(16) for j in range(16) if disk.active(i, j)]
    with ProcessPoolExecutor(max_workers=4, initializer=load_disk, initargs=(grid,)) as workers:
        cells = [cell for batch in workers.map(disk.one, node_args) for cell in batch]
    stored = json.loads((grid / "disk-receipt.json").read_bytes())

    def partition(rows):
        return sorted((r["i"], r["j"], r["den"], r["status"], r["nearest_radius_squared"]) for r in rows)

    if partition(cells) != partition(stored["partition"]):
        raise ValueError("fixed-point disk partition differs")
    radius = min([Fraction(1)] + [Fraction(c["nearest_radius_squared"]) for c in cells if c["status"] != "proved"])
    if radius != Fraction(stored["radius_squared"]):
        raise ValueError("fixed-point disk radius differs")
    lower = min(Fraction(c["lower"]) for c in cells if c["status"] == "proved" and Fraction(c["nearest_radius_squared"]) < radius)
    if lower <= Fraction(stored["target_upper"]):
        raise ValueError("fixed-point disk lower bound does not exceed target")
    return lower


if __name__ == "__main__":
    print(replay(Path(sys.argv[1]).resolve()))
