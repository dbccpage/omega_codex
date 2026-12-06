"""Check phase-difference enclosures and two-product certificates on the two closed tiles."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import isqrt
from pathlib import Path

from fourier_tile import cliques, graph
from verify import require

HERE = Path(__file__).resolve().parent
KIT = HERE / "region-pairs"
ROOT = HERE.parents[4]
TURN = 512
UNIT = 1 << 52
FILES = {
    "reflected": ("fm/lean/Math/MUB/dita_torus_lean_slice.json",
                  "83f64f57ee0efd4088e00d29e1b5637630997937516da3c102cfbeb1459edccf"),
    "near_fourier": ("code/rust/math/mub/dita_fourier_tile.json",
                     "4c8d47b37b6ad0d7d7008753889aa461268e52bc783cc721d275f0d9288d8074"),
}


@cache
def cos_point(tick):
    """Outward integer bounds for UNIT*cos(2π*tick/TURN), by the half-angle identity."""
    k = tick % TURN
    if k > TURN // 2:
        return cos_point(TURN - k)
    if k == 0:
        return UNIT, UNIT
    if k == TURN // 2:
        return -UNIT, -UNIT
    if k == TURN // 4:
        return 0, 0
    if k > TURN // 4:
        lo, hi = cos_point(TURN // 2 - k)
        return -hi, -lo
    lo, hi = cos_point(2 * k)
    a = isqrt((UNIT + lo) * (UNIT // 2))
    square = (UNIT + hi) * (UNIT // 2)
    b = isqrt(square)
    return a, b + (b * b < square)


@cache
def cosine(lo, hi):
    require(lo <= hi, "reversed phase interval")
    endpoints = (cos_point(lo), cos_point(hi))
    lower = -UNIT if lo + ((TURN // 2 - lo) % TURN) <= hi else min(p[0] for p in endpoints)
    upper = UNIT if lo + (-lo % TURN) <= hi else max(p[1] for p in endpoints)
    return lower, upper


def angular_bounds(delta, directions, offset):
    """Bounds on the unnormalized |S|². The regular direction grid has covering angle π/n."""
    require(directions >= 4 and TURN % (2 * directions) == 0, "off-grid direction count")
    maximum_lower = maximum_upper = 0
    for k in range(directions):
        theta = offset + k * (TURN // directions)
        projections = [cosine(lo-theta, hi-theta) for lo, hi in delta]
        maximum_lower = max(maximum_lower, sum(p[0] for p in projections))
        maximum_upper = max(maximum_upper, sum(p[1] for p in projections))
    cosine_lower = cos_point(TURN // (2 * directions))[0]
    return Fraction(maximum_lower, UNIT)**2, min(Fraction(36), Fraction(maximum_upper, cosine_lower)**2)


def cosine_sum_bounds(delta):
    lo = hi = 6 * UNIT
    for (a, b), (c, d) in combinations(delta, 2):
        lower, upper = cosine(a-d, b-c)
        lo += 2 * lower
        hi += 2 * upper
    return Fraction(lo, UNIT), Fraction(hi, UNIT)


def exact_interval(data):
    return tuple(Fraction(int(data[f"{key}_num"]), int(data[f"{key}_den"])) for key in ("lo", "hi"))


def read_tile(name, spec, repo, inputs):
    rel, expected = FILES[name]
    path = inputs / Path(rel).name if inputs is not None else repo / rel
    if inputs is None and not path.exists() and name == "near_fourier":
        # The pinned source revision predates the flat MUB layout.
        path = repo / "code/rust/math/mub_n6_cover/tests/fixtures/dita_fourier_tile.json"
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == expected, f"incorrect fixture bytes for {name}")
    tree = json.loads(raw)["tree"]
    leaf = tree["Split"]["left"]["Leaf"] if name == "reflected" else tree["Leaf"]
    require([exact_interval(x) for x in leaf["box_bounds"]] ==
            [tuple(map(Fraction, axis)) for axis in spec["tile"]], "wrong parameter domain")
    w = leaf["witness"]
    require(leaf["tag"] == "QuartetBipartiteCliqueExclusion" and w["kind"] == "Bipartite6Clique",
            "wrong witness")
    rays = []
    for label in w["labels"]:
        ticks = [(0, 0)]
        for coordinate in label["bounds"]:
            a, b = (x * TURN for x in exact_interval(coordinate))
            require(0 <= a <= b <= TURN and a.denominator == b.denominator == 1, "invalid label box")
            ticks.append((int(a), int(b)))
        require(len(ticks) == 6, "expected five varying phases")
        rays.append(ticks)
    require(len(rays) == w["label_count"], "incorrect label count")
    return rays, w


def overlap_table(rays, directions, offset, use_cosine_sum):
    table = {}
    for i, j in combinations_with_replacement(range(len(rays)), 2):
        delta = [(c-b, d-a) for (a, b), (c, d) in zip(rays[i], rays[j])]
        lo, hi = angular_bounds(delta, directions, offset)
        if use_cosine_sum:
            a, b = cosine_sum_bounds(delta)
            lo, hi = max(lo, a), min(hi, b)
        require(0 <= lo <= hi <= 36, "empty or invalid overlap interval")
        table[i, j] = lo, hi
    return table


def possible(table, target):
    edges = {pair for pair, (lo, hi) in table.items() if lo <= target <= hi}
    require(all(i != j for i, j in edges), f"unresolved self-label at target {target}")
    return edges


def candidates(n, edges):
    return list(cliques(graph(n, edges), 6, (1 << n) - 1))


def pair_key(i, j):
    return (i, j) if i <= j else (j, i)


def region_gaps(table, regions, eta):
    minima = []
    for left, right in regions:
        def guaranteed(i, j):
            lo, hi = table[pair_key(i, j)]
            return Fraction(max(0, lo-6, 6-hi), 36)
        gap, i, j = min((guaranteed(i, j), i, j) for i, j in product(left, right))
        require(gap > eta, f"region pair {i},{j} fails the stated strict gap")
        minima.append({"lower_bound": str(gap), "labels": [i, j]})
    return minima


TYPES = ("1100", "0111", "1011")


def product_choices(a, b):
    return tuple(k // 2 + 1 for k in (0, 2)
                 if a[k] == b[k+1] == "1" or b[k] == a[k+1] == "1")


def check_pairings(cand, regions):
    signatures = ["".join("1" if set(c).intersection(side) else "0"
                          for sides in regions for side in sides) for c in cand]
    require(set(signatures) <= set(TYPES), "unexpected basis signature")
    for a, b in combinations_with_replacement(TYPES, 2):
        require(product_choices(a, b), "signature pair misses both products")
    n = len(cand)
    return dict(sorted(Counter(signatures).items())), n * (n + 1) // 2


def rule_out_one_product(cand, unb, left, right):
    """Every left selection has a right candidate blocked at all six labels."""
    cliques_set = set(cand)
    require(len(left) == 2 and right and all(tuple(c) in cliques_set for c in left + right),
            "single-product control needs genuine candidate six-cliques")
    checks = 0
    for x, y in product(*left):
        require(any(all(pair_key(x, z) in unb or pair_key(y, z) in unb for z in c) for c in right),
                "single-product counterexample fails")
        checks += 1
    return checks


def replay(name, spec, repo, inputs):
    rays, w = read_tile(name, spec, repo, inputs)
    n = len(rays)
    regions, eta = spec["regions"], Fraction(spec["gap"])
    require(len(regions) == 2 and all(len(sides) == 2 for sides in regions) and
            all(side and len(set(side)) == len(side) and all(0 <= i < n for i in side)
                for sides in regions for side in sides), "invalid region labels")
    original_o, original_u = (set(map(tuple, w[k])) for k in ("ortho_edges", "unbiased_edges"))
    original_cliques = candidates(n, original_o)
    full = overlap_table(rays, 64, 0, True)
    ortho, unb = possible(full, 0), possible(full, 6)
    require(ortho <= original_o and unb <= original_u, "refined edges outside the deposited masks")
    cand = candidates(n, ortho)
    require(cand == original_cliques, "a candidate clique changed")
    signatures, pairings = check_pairings(cand, regions)
    small = overlap_table(rays, 32, TURN // 64, False)
    reduced_ortho = possible(small, 0)
    require(candidates(n, reduced_ortho) == cand, "short proof has a different clique list")
    return {
        "labels": n, "original_ortho_edges": len(original_o), "refined_ortho_edges": len(ortho),
        "original_unbiased_edges": len(original_u), "refined_unbiased_edges": len(unb),
        "removed_unbiased_edges": len(original_u - unb), "cliques": len(cand),
        "unordered_with_diagonal": pairings, "types": signatures,
        "64_direction_region_gaps": region_gaps(full, regions, eta),
        "32_direction_ortho_edges": len(reduced_ortho),
        "32_direction_region_gaps": region_gaps(small, regions, eta),
        "one_product_refuted_selections": rule_out_one_product(
            cand, unb, spec["single_product_left_cliques"], spec["single_product_right_cliques"]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--inputs", type=Path, help="look up the two pinned inputs by basename here")
    parser.add_argument("--print", action="store_true", help="print recomputed bounds without comparing the report")
    args = parser.parse_args()
    spec = json.loads((KIT / "regions.json").read_bytes())
    require(set(spec) == set(FILES), "wrong tile inventory")
    result = {name: replay(name, spec[name], args.repo, args.inputs) for name in FILES}
    if not args.print:
        require(result == json.loads((KIT / "edge-results.json").read_bytes()), "stored results differ")
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
