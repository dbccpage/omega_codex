"""Square-root-free overlap certificates on the two pinned Fourier–Diţă label sets."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from region_pairs import FILES, KIT, ROOT, TYPES, candidates, check_pairings, product_choices, read_tile
from verify import require

TURN = 1024
UNIT = 1 << 32
PI_LO, PI_HI = F(3141592653, 10**9), F(3141592654, 10**9)
PAIRS = tuple(combinations(range(6), 2))


def pi_check():
    def atan(q, count):
        return sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(count))
    # Machin's identity, with alternating remainders.
    require(PI_LO < 16*atan(5, 10) - 4*atan(239, 5) and
            16*atan(5, 11) - 4*atan(239, 4) < PI_HI, "invalid π bracket")


@cache
def cos_tick(t):
    t %= TURN
    t = min(t, TURN-t)
    if t == 0:
        return UNIT, UNIT
    if t == TURN//4:
        return 0, 0
    if t > TURN//4:
        lo, hi = cos_tick(TURN//2-t)
        return -hi, -lo

    def partial(x, n):
        term = total = F(1)
        for k in range(1, n+1):
            term *= -x*x / ((2*k-1)*(2*k))
            total += term
        return total
    # The true angle is in [0, π/2]. Odd/even Taylor truncations bound the cosine.
    angle = F(2*t, TURN)
    return (UNIT*partial(PI_HI*angle, 11)).__floor__(), (UNIT*partial(PI_LO*angle, 10)).__ceil__()


def cos_range(a, b):
    require(a <= b, "reversed arc")
    l, r = cos_tick(a), cos_tick(b)
    lo = -UNIT if a+(TURN//2-a)%TURN <= b else min(l[0], r[0])
    hi = UNIT if a+(-a)%TURN <= b else max(l[1], r[1])
    return lo, hi


def differences(a, b):
    # The fixtures use 512 ticks. Doubling puts endpoints and midpoints on one grid.
    return tuple((2*(c-y), 2*(d-x)) for (x, y), (c, d) in zip(a, b))


def possible_orthogonal(delta):
    for shift in (0, TURN//4):
        lows, highs = zip(*(cos_range(a-shift, b-shift) for a, b in delta))
        if sum(lows) > 0 or sum(highs) < 0:
            return False
    return True


def vertices(a, b):
    radius = (b-a)//2
    require((b-a)%2 == 0 and 0 <= radius < TURN//4, "arc needs a midpoint and positive cosine")
    if radius == 0:
        return ((a, 0),)
    # A pair (angle, r) denotes the vector exp(i angle)/cos(r).
    return (a, 0), (a+radius, radius), (b, 0)


@cache
def dot_bounds(angle, r, s):
    lo, hi = cos_tick(angle)
    a, b = cos_tick(r)
    c, d = cos_tick(s)
    require(a > 0 and c > 0, "invalid tangent triangle")
    small, large = a*c, b*d
    return ((lo*UNIT**2)//(small if lo < 0 else large),
            -((-hi*UNIT**2)//(small if hi > 0 else large)))


def vertex_bounds(delta):
    triangles = [vertices(a, b) for a, b in delta]
    # Q=6+2 Σ v_j·v_k is affine in each chosen vector. Only the arc itself assumes unit length.
    bounds = []
    for j, k in PAIRS:
        bounds.append([[dot_bounds((u-v)%TURN, r, s) for v, s in triangles[k]]
                       for u, r in triangles[j]])
    lower, upper = None, None
    for choices in product(*(range(len(v)) for v in triangles)):
        lo = hi = 6*UNIT
        for (j, k), table in zip(PAIRS, bounds):
            a, b = table[choices[j]][choices[k]]
            lo += 2*a
            hi += 2*b
        lower = lo if lower is None else min(lo, lower)
        upper = hi if upper is None else max(hi, upper)
    return F(lower, UNIT), F(upper, UNIT)


def midpoint_test(delta, eta):
    centers = [(a+b)//2 for a, b in delta]
    q = [cos_tick(centers[j]-centers[k]) for j, k in PAIRS]
    qlo = max(0, 6 + F(2*sum(a for a, _ in q), UNIT))
    qhi = 6 + F(2*sum(b for _, b in q), UNIT)
    total_width = F(sum(b-a for a, b in delta), TURN)
    below, above = 6-36*eta, 6+36*eta

    def low(qc, radius):
        t = below-qc-radius**2
        return t > 0 and t*t > 4*qc*radius**2

    def high(qc, radius):
        t = qc-above-radius**2
        return t > 0 and t*t > 4*above*radius**2

    # The optimistic endpoint tests also certify when the proposed test cannot decide.
    if low(qhi, PI_HI*total_width):
        return "below"
    if high(qlo, PI_HI*total_width):
        return "above"
    require(not low(qlo, PI_LO*total_width) and not high(qhi, PI_LO*total_width),
            "increase precision for midpoint test")
    return "unresolved"


def outside_chart_distance(rays):
    # At (1/2,0) swap Fourier rows 1 and 4 in the product ray (1,i) ⊗ (1,ω,ω).
    exponents = (0, 7, 4, 3, 4, 7)
    phases = [F(k,12) for k in exponents]
    for c in range(6):
        reference = [4*(r%3)*(c%3) + 6*(c >= 3 and r >= 3)
                     + 6*(c >= 3 and r%3 == 1) for r in range(6)]
        differences = [k-h for k, h in zip(exponents, reference)]
        polynomial = [0]*12
        for j, k in product(differences, repeat=2):
            polynomial[(j-k)%12] += 1
        # Reduce the squared column sum modulo Φ₁₂(X) = X⁴ - X² + 1.
        for k in range(11, 3, -1):
            polynomial[k-2] += polynomial[k]
            polynomial[k-4] -= polynomial[k]
        require(polynomial[:4] == [6,0,0,0], "counterexample fails a Fourier–Diţă column")
    def distance(t, lo, hi):
        return min(max(0, lo-v, v-hi) for v in (t-1, t, t+1))
    return min(max(distance(t, F(a,512), F(b,512)) for t, (a,b) in zip(phases, label))
               for label in rays)


def run_tile(name, spec):
    rays, fixture = read_tile(name, spec, ROOT, None)
    eta = F(spec["gap"])
    edges = {p for p in combinations_with_replacement(range(len(rays)), 2)
             if possible_orthogonal(differences(rays[p[0]], rays[p[1]]))}
    require(all(i != j for i, j in edges), "unresolved self-orthogonality")
    cand = candidates(len(rays), edges)
    require(cand == candidates(len(rays), fixture["ortho_edges"]), "candidate lists differ")
    types, pairings = check_pairings(cand, spec["regions"])
    midpoint, triangles = Counter(), Counter()
    minima, seen = [], {}
    for left, right in spec["regions"]:
        gaps = []
        for i, j in product(left, right):
            key = tuple(sorted((i, j)))
            if key not in seen:
                delta = differences(rays[key[0]], rays[key[1]])
                seen[key] = midpoint_test(delta, eta), vertex_bounds(delta)
            result, (lo, hi) = seen[key]
            midpoint[result] += 1
            gap = max(lo-6, 6-hi)/36
            require(gap > eta, f"{name}: triangle bound misses labels {i},{j}")
            triangles["below" if hi < 6 else "above"] += 1
            gaps.append((gap, i, j))
        gap, i, j = min(gaps)
        minima.append({"gap_at_least": str(gap), "labels": [i,j]})
    disjoint = sum(set(a).isdisjoint(b) for a, b in combinations(cand, 2))
    outside = outside_chart_distance(rays)
    require(outside > 0, "fixed-label counterexample is contained")
    return {"product_instances": sum(midpoint.values()), "distinct_label_pairs": len(seen),
            "midpoint": dict(midpoint), "triangles": dict(triangles), "product_minima": minima,
            "orthogonality_edges": len(edges), "candidate_types": types,
            "all_candidate_pairings": pairings, "distinct_candidate_pairings": pairings-len(cand),
            "disjoint_candidate_pairings": disjoint, "outside_label_distance_turns": str(outside)}


def main():
    pi_check()
    endpoint = 2*PI_LO/4096-(2*PI_HI/4096)**3/6
    require(endpoint > F(3,2000), "Fourier entry fails to clear the original collar")
    result = {"sine_endpoint_lower_bound": str(endpoint),
              "unordered_type_pairs": {a+"/"+b: list(product_choices(a,b))
                                       for a,b in combinations_with_replacement(TYPES,2)}}
    specs = json.loads((KIT/"regions.json").read_bytes())
    result["tiles"] = {name: run_tile(name, specs[name]) for name in FILES}
    if sys.argv[1:] != ["--print"]:
        require(not sys.argv[1:] and result == json.loads((KIT/"box-results.json").read_bytes()),
                "box replay differs from stored results")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
