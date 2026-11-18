"""Exhaustive Boolean coarse-graining census for elementary cellular automata.

Fine rule f, block size N, projection P: {0,1}^N -> {0,1}. Time is rescaled so
one coarse step equals N fine steps. A coarse elementary rule g exists exactly
when P(F(x)) is constant on every fiber of (P, P, P) over the 3N-cell
neighbourhood x; otherwise the script returns a collision certificate: two
neighbourhoods with the same coarse presentation and different coarse futures.

Standard library only:  python -B coarse_grain_check.py
"""
import itertools

def step(rule, cells):
    return tuple((rule >> (cells[i - 1] * 4 + cells[i] * 2 + cells[i + 1])) & 1
                 for i in range(1, len(cells) - 1))

def evolve(rule, n, x):
    for _ in range(n):
        x = step(rule, x)
    return x

def check(rule, n, p):
    """Return ('rule', g) or ('collision', coarse_key, x, y)."""
    seen = {}
    for x in itertools.product((0, 1), repeat=3 * n):
        key = (p(x[:n]), p(x[n:2 * n]), p(x[2 * n:]))
        future = p(evolve(rule, n, x))
        if key in seen and seen[key][0] != future:
            return ("collision", key, seen[key][1], x)
        seen.setdefault(key, (future, x))
    if len(seen) < 8:
        return ("partial", None)
    return ("rule", sum(seen[k][0] << (k[0] * 4 + k[1] * 2 + k[2]) for k in seen))

def projections(n):
    blocks = list(itertools.product((0, 1), repeat=n))
    for bits in range(1, 2 ** (2 ** n) - 1):  # exclude the two constant maps
        table = {b: (bits >> i) & 1 for i, b in enumerate(blocks)}
        yield bits, table.__getitem__

def census(rule, n):
    return sorted({r[1] for _, p in projections(n)
                   if (r := check(rule, n, p))[0] == "rule"})

if __name__ == "__main__":
    print("Census: nonconstant Boolean projections, N = 2 and 3")
    for rule in (30, 45, 54, 90, 105, 110, 146, 150):
        print(f"  rule {rule:3d}: N=2 -> {census(rule, 2)}  N=3 -> {census(rule, 3)}")
    print("\nCertificates for the block-OR projection, N = 2")
    any_ = lambda b: int(any(b))
    for rule in (30, 110, 90):
        r = check(rule, 2, any_)
        if r[0] == "collision":
            _, key, x, y = r
            fx, fy = any_(evolve(rule, 2, x)), any_(evolve(rule, 2, y))
            print(f"  rule {rule}: coarse {key}; {''.join(map(str,x))} -> {fx}, "
                  f"{''.join(map(str,y))} -> {fy}")
        else:
            print(f"  rule {rule}: {r}")
