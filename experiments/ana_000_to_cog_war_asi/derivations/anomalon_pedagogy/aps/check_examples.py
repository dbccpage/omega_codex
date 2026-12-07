"""Independent finite checks of the recovered drafts, not a derivation of QM."""

from fractions import Fraction as F
from itertools import product
from math import cos, pi, sqrt
from pathlib import Path
import cmath
import json
import re

ROOT = Path(__file__).resolve().parent


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def run_checks():
    checks = []
    costs = []
    for heights in product(range(-2, 4), repeat=3):
        a, b, c = map(F, heights)
        r = (1 - (b - a), 1 - (c - b), -(c - a))
        assert r[0] + r[1] - r[2] == 2
        costs.append(sum(abs(x) for x in r))
    assert min(costs) == 2
    checks.append(
        "S1: exact residual identity and attaining witnesses; real lower bound remains the prose triangle-inequality argument"
    )

    def normalize(scores):
        if any(x < 0 for x in scores) or sum(scores) == 0:
            raise ValueError("nonnegative scores with positive total required")
        return [F(x, sum(scores)) for x in scores]

    assert normalize([3, 1]) == normalize([6, 2]) == [F(3, 4), F(1, 4)]
    for bad in ([0, 0], [-1, 2]):
        try:
            normalize(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid score accepted")
    assert normalize([1, 2]) != normalize([1, 4])
    checks.append(
        "S2: normalization and rejected undefined/negative scores, without a physical probability claim"
    )

    def mixed(state):
        a, b = state
        return [(a + b) / sqrt(2), (a - b) / sqrt(2)]

    for sign, expected in ((1, [1, 0]), (-1, [0, 1])):
        result = mixed([1 / sqrt(2), sign / sqrt(2)])
        assert all(
            abs(abs(z) ** 2 - target) < 1e-12 for z, target in zip(result, expected)
        )
    checks.append("S3: equal path weights, distinct Hadamard readouts")
    for w in (0.1, 0.5, 0.9):
        for phase in (0, pi / 2, pi):
            result = mixed([sqrt(w), sqrt(1 - w) * cmath.exp(1j * phase)])
            assert (
                abs(abs(result[0]) ** 2 - (0.5 + sqrt(w * (1 - w)) * cos(phase)))
                < 1e-12
            )
    checks.append("S4: stated phase/mixer formula in the admitted two-state model")

    for w in (0.1, 0.5, 0.9):
        for g in (0, 0.5, 1):
            # Explicit marker amplitudes and recombination, independent of V's formula.
            e0, e1 = [1, 0], [g, sqrt(1 - g * g)]
            p = [
                sum(
                    abs(sqrt(w) * x + sign * sqrt(1 - w) * y) ** 2 / 2
                    for x, y in zip(e0, e1)
                )
                for sign in (1, -1)
            ]
            v = (max(p) - min(p)) / (max(p) + min(p))
            a = w - (1 - w) * g * g
            b = -(1 - w) * g * sqrt(1 - g * g)
            d = -(1 - w) * (1 - g * g)
            gap = sqrt((a - d) ** 2 + 4 * b * b)
            distinguishability = abs((a + d + gap) / 2) + abs((a + d - gap) / 2)
            assert abs(v - 2 * sqrt(w * (1 - w)) * g) < 1e-12
            assert abs(v * v + distinguishability**2 - 1) < 1e-12
    checks.append(
        "S5: unequal-prior visibility and pure-marker trace-norm distinguishability"
    )

    k = [[[F(1), F(0)], [F(0), F(3, 5)]], [[F(0), F(0)], [F(0), F(4, 5)]]]
    u = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    u[2][2], u[2][3], u[3][2], u[3][3] = F(3, 5), F(-4, 5), F(4, 5), F(3, 5)
    assert matmul(transpose(u), u) == [
        [F(int(i == j)) for j in range(4)] for i in range(4)
    ]

    def channel(rho):
        terms = [matmul(matmul(op, rho), transpose(op)) for op in k]
        return [[sum(t[i][j] for t in terms) for j in range(2)] for i in range(2)]

    for i, j in product(range(2), repeat=2):
        basis = [[F(int(a == i and b == j)) for b in range(2)] for a in range(2)]
        joint = [[F(0) for _ in range(4)] for _ in range(4)]
        joint[2 * i][2 * j] = 1
        evolved = matmul(matmul(u, joint), transpose(u))
        reduced = [
            [sum(evolved[2 * a + e][2 * b + e] for e in range(2)) for b in range(2)]
            for a in range(2)
        ]
        assert reduced == channel(basis)
        assert matmul(matmul(transpose(u), evolved), u) == joint
    rho = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    coherence, readout = [], []
    for _ in range(4):
        coherence.append(rho[0][1])
        readout.append(sum(map(sum, rho)) / 2)
        rho = channel(rho)
    assert coherence == [F(1, 2), F(3, 10), F(9, 50), F(27, 250)]
    assert readout == [F(1), F(4, 5), F(17, 25), F(76, 125)]
    for phase in (0, pi / 2, pi):
        assert abs(0.5 * ((1 + cos(phase)) / 2 + (1 - cos(phase)) / 2) - 0.5) < 1e-12
    checks.append(
        "S6: exact channel/dilation on the matrix basis, coherent inverse, decay and complementary eraser subsets"
    )

    amplitude = 1j * sqrt(0.3)
    assert abs(amplitude / abs(amplitude) - 1j) < 1e-12
    checks.append("S7: relative-vector normalization retains its phase convention")
    for candidate in (F(1), F(-1), F(1, 5), F(-1, 5)):
        assert 5 * candidate * candidate - 5 * candidate + 1 != 0
    roots = [(5 + sqrt(5)) / 10, (5 - sqrt(5)) / 10]
    assert abs(sum(roots) - 1) < 1e-12
    assert all(abs(5 * r * r - 5 * r + 1) < 1e-12 for r in roots)
    checks.append(
        "S8: exact rational-candidate exclusions and numerical roots; not a new irrationality or classification proof"
    )
    plus, minus = [1 / sqrt(2)] * 2, [1 / sqrt(2), -1 / sqrt(2)]
    bell = [
        (plus[i] * plus[j] + minus[i] * minus[j]) / sqrt(2)
        for i, j in product(range(2), repeat=2)
    ]
    assert all(
        abs(a - b) < 1e-12 for a, b in zip(bell, [1 / sqrt(2), 0, 0, 1 / sqrt(2)])
    )
    checks.append(
        "S9: Bell-vector basis identity, not a conclusion about interpretation"
    )
    posts = re.findall(
        r"```text\n(.*?)\n```",
        (ROOT / "qm/threads.md").read_text(encoding="utf-8"),
        re.S,
    )
    assert len(posts) == 5 and all(
        p.startswith(f"{i}/5 ") for i, p in enumerate(posts, 1)
    )
    assert all(len(p) <= 500 and len(p.encode("utf-16-le")) // 2 <= 500 for p in posts)
    return {
        "checks": checks,
        "draft_post_lengths": [len(p) for p in posts],
        "scope": "Finite arithmetic/numerical checks only; no empirical, upstream Lean, source-approval or ontology validation.",
    }


if __name__ == "__main__":
    print(json.dumps(run_checks(), indent=2))
