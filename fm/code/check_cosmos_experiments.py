"""Check the native experiment export with exact fractions and a periodic grid."""
import json
import sys
from collections import Counter
from fractions import Fraction as F


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def probability(projector, state):
    product = multiply(projector, state)
    return product[0][0] + product[1][1]


def encoded(x):
    return [x.numerator, x.denominator]


def preparation(sign):
    half = F(1, 2)
    state = [[half, sign * half], [sign * half, half]]
    xs = [[[half, s * half], [s * half, half]] for s in (1, -1)]
    zs = [[[1, 0], [0, 0]], [[0, 0], [0, 1]]]
    projected = [multiply(multiply(z, state), z) for z in zs]
    joint = [probability(x, branch) for branch in projected for x in xs]
    return {
        "z": [encoded(probability(z, state)) for z in zs],
        "x": encoded(probability(xs[0], state)),
        "afterZ": encoded(joint[0] + joint[2]),
        "jointZX": [encoded(p) for p in joint],
        "unfunded": 0,
        "paid": [encoded(probability(xs[0], state))],
    }


def torus(mask):
    def edge(vertical, row, col):
        return bool(mask & (1 << (4 * vertical + 2 * (row % 2) + (col % 2))))

    faces = []
    for row in range(2):
        for col in range(2):
            faces.append(edge(0, row, col) ^ edge(1, row, col + 1) ^
                         edge(0, row + 1, col) ^ edge(1, row, col))
    return faces + [edge(0, 0, 0) ^ edge(0, 0, 1), edge(1, 0, 0) ^ edge(1, 1, 0)]


def main():
    actual = json.load(sys.stdin)
    expected_edges = [torus(i) for i in range(256)]
    expected = {
        "qubits": [preparation(1), preparation(-1)],
        "edgeRecords": expected_edges,
        "hinges": [[4 - n for n in group] for group in ([4, 4], [5, 3])],
        "clock": [10 + sum([2, -3, 1]), 10 + sum([1, 0, 0])],
    }
    for key in expected:
        if actual.get(key) != expected[key]:
            raise SystemExit(f"Native and independent evaluations differ for {key}")
    counts = Counter(tuple(row[4:]) for row in expected_edges if not any(row[:4]))
    if len(counts) != 4 or set(counts.values()) != {8}:
        raise SystemExit(f"Unexpected closed-class counts {counts}")
    print("Matched both preparations, all eight sequential outcomes, 256 edge records, "
          "four closed classes of eight, two hinge tables and two clock circuits.")


if __name__ == "__main__":
    main()
