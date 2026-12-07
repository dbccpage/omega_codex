"""Check the side quadratic and corner invariants on unit phases, then bind to seed 2312."""

import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import permutations
import json
from math import prod
from pathlib import Path
import sys


class Laurent(dict):
    """Integer coefficients keyed by full tuples of six signed exponents."""

    def __add__(self, other):
        if isinstance(other, int):
            other = constant(other)
        result = defaultdict(int, self)
        for exponent, value in other.items():
            result[exponent] += value
        return Laurent((e, v) for e, v in result.items() if v)

    __radd__ = __add__

    def __neg__(self):
        return Laurent((e, -v) for e, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = constant(other)
        result = defaultdict(int)
        for e, a in self.items():
            for f, b in other.items():
                result[tuple(x + y for x, y in zip(e, f))] += a * b
        return Laurent((e, v) for e, v in result.items() if v)

    __rmul__ = __mul__

    def conjugate(self):
        return Laurent((tuple(-x for x in e), v) for e, v in self.items())

    def norm_sq(self):
        return self * self.conjugate()


def constant(n):
    return Laurent({(0,) * 6: n}) if n else Laurent()


def invariants(s, t, r):
    x, y, z = s.norm_sq(), t.norm_sq(), r.norm_sq()
    j0 = s * r * t.conjugate()
    j = j0 + j0.conjugate()
    p = x + y + z
    w = x * y + x * z + y * z - x * y * z
    return (27 - 3 * p + j, 9 - p + j, w - (p - 9) * (p - 18) + (p - 15) * j)


def check_identities():
    u = [Laurent({tuple(int(i == j) for j in range(6)): 1}) for i in range(6)]
    x, y = u[:3], u[3:]
    r = sum(b * a.conjugate() for a, b in zip(x, y))
    g, eta, chi = invariants(sum(x), sum(y), r)
    det, perm = constant(0), constant(0)
    for i, j, k in permutations(range(3)):
        term = x[j] * y[k]
        inversions = (i > j) + (i > k) + (j > k)
        det += (-1) ** inversions * term
        perm += term
    signature = -perm * det * det * prod(u).conjugate()
    assert det.norm_sq() == g
    assert signature + signature.conjugate() == chi
    assert signature.norm_sq() == g * g * eta
    assert chi and signature != signature.conjugate()
    # A sign flip must break the trace equation.
    assert -signature - signature.conjugate() != chi
    a, b, c, d = u[:4]

    def corner(a, b, c, d):
        return invariants(
            -(1 + a + b), -(1 + c + d), -(1 + c * a.conjugate() + d * b.conjugate())
        )

    horizontal = corner(a, b, c, d)
    vertical = corner(a, c, b, d)
    assert horizontal == vertical
    # A different corner need not have the same coefficient data.
    assert horizontal != corner(a, b, c, a)
    return dict(
        side_trace_terms=len(chi),
        side_product_terms=len(signature.norm_sq()),
        corner_invariant_terms=[len(poly) for poly in horizontal],
    )


OMEGA_CHECKERS = {
    "ct_center_sides.py": {"00e474657105a1d5237f238b75fae9d08d4d41faebeb627f94f371e20a91aa9a"},
    "ct_seed_geometry.py": {
        "6a956ceca18b57df55c1e8a752a1cd53c6f184ba61373216cef32933bb0cbf56",  # original pinned loader
        "b1ab777f2cb18728b69dab93928b6a75072af610be4a23431f826b6f6048cb5b",  # also binds raw packets
    },
    "ct_side_continuation.py": {"9bb7f227c36b9d1ecf6b852de10df7f08434a60de43b00ee73ca6cfe333d5d0d"},
}


def run(omega):
    if not __debug__:
        raise ValueError("run with Python assertions enabled")
    identities = check_identities()
    base = omega / "atlas/papers/006_quantum_mechanics_and_gravity/006_mub"
    src = base / "code/python"
    for name, digests in OMEGA_CHECKERS.items():
        if sha256((src / name).read_bytes()).hexdigest() not in digests:
            raise ValueError(f"unexpected Omega checker {name}")
    sys.path.insert(0, str(src))
    import ct_seed_geometry as geometry

    packet = geometry.read_packet(base / "evidence/ct/b2312")
    replay = geometry.replay(packet)
    assert replay["cells_contained"] == 16
    assert replay["whole_ball_side_branches"] == replay["parent_side_overlaps"] == 32
    # verify() checks +o for Psi on B and -o for Psi on C transpose.
    # The sign of T = -Psi is consequently -o and +o.
    cell_signs = {}
    for leaf in packet["leaves"]:
        sign = leaf["chart"]["o"]
        assert sign in (-1, 1) and sign == packet["seed"]["o"]
        cell_signs["".join(map(str, leaf["cell"]))] = [-sign, sign]
    return dict(
        tree_digest=geometry.TREE_HASH,
        identities=identities,
        geometry=replay,
        actual_signature_imaginary_signs=cell_signs,
        flat_corner_dependency="CWT W_zero + F_valid + flat_of_W at ab10f340",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("omega", type=Path)
    print(json.dumps(run(p.parse_args().omega.resolve()), indent=2))
