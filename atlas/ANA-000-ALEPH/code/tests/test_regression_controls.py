"""Independent exact-arithmetic brute-force controls (Slice C).

Recomputes, from first principles and with Fraction (no floats), the
finite facts behind the Lean controls: countdown sharpness, shortest
separating words (incl. non-uniqueness), maximal separating equivalences
on 3 elements (exhaustive over all 2^9 relations), unrestricted vs
refused reachability on small states (BFS), persistence-clause
necessity fixtures, and budget/exhaustion outcomes.
Run: python3 test_controls.py   (exit 0 = all pass)
"""
from fractions import Fraction
from itertools import product

# --- countdown / profile / extraction -------------------------------------
def profile(m, a, n):
    """countdown m, constant report, word length n (single action)."""
    if n <= a:
        return (True, Fraction(n, 3))
    return (None, None)

def extract_countdown(m, x, y, depth):
    for n in range(depth + 1):
        if profile(m, x, n) != profile(m, y, n):
            return n
    return None

def test_countdown_sharp():
    for m in range(2, 9):
        x, y = m - 2, m - 1
        assert extract_countdown(m, x, y, m - 1) == m - 1, m
        assert extract_countdown(m, x, y, m - 2) is None, m
        # exact cost at separation: x refuses, y pays (m-1)/3
        assert profile(m, x, m - 1) == (None, None)
        assert profile(m, y, m - 1) == (True, Fraction(m - 1, 3))
    # degenerate m=1: single state, nothing separates
    assert extract_countdown(1, 0, 0, 5) is None

# --- generic table extraction: two shortest words -------------------------
# states {0,1}, actions {0,1}; step a from i succeeds iff a == i.
def prof2(i, w):
    cur = i
    for a in w:
        if a != cur:
            return (None, None)
        # stays
    return (True, Fraction(len(w)))

def test_shortest_not_unique():
    words = [(), (0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)]
    sep = [w for w in words if prof2(0, w) != prof2(1, w)]
    shortest = min(len(w) for w in sep)
    assert shortest == 1
    assert sorted(w for w in sep if len(w) == 1) == [(0,), (1,)]

# --- maximal separating equivalences on Tri, exhaustive -------------------
def test_sep_maximal_exhaustive():
    cells = [(i, j) for i in range(3) for j in range(3)]
    admissible = []
    for mask in range(1 << 9):
        rel = {c for k, c in enumerate(cells) if mask >> k & 1}
        refl = all((i, i) in rel for i in range(3))
        symm = all((j, i) in rel for (i, j) in rel)
        trans = all((i, k) in rel for (i, j) in rel for (j2, k) in rel if j == j2)
        if refl and symm and trans and (0, 1) not in rel:
            admissible.append(rel)
    maximal = [r for r in admissible
               if not any(r < s for s in admissible)]
    # exactly two maximal, incomparable, no greatest, eq not maximal
    assert len(maximal) == 2, maximal
    a, b = maximal
    assert not a <= b and not b <= a
    assert not any(all(r <= g for r in admissible) for g in admissible)
    eq = {(i, i) for i in range(3)}
    assert eq in admissible and eq not in maximal
    # join of the two maximals identifies 0 and 1 (transitive closure)
    union = a | b
    reach = {(i, i) for i in range(3)} | union
    changed = True
    while changed:
        changed = False
        for (i, j) in list(reach):
            for (j2, k) in list(reach):
                if j == j2 and (i, k) not in reach:
                    reach.add((i, k)); changed = True
    assert (0, 1) in reach

# --- reachability BFS on small states -------------------------------------
# state = (n, frozenset-of-atoms-with-multiplicity-as-tuple-sorted)
def steps(state, refused, cap_n=3, cap_atoms=3):
    n, atoms = state
    out = set()
    if n < cap_n:
        out.add((n + 1, atoms))
    if len(atoms) < cap_atoms:
        for x in range(n):
            for y in range(n):
                if refused and x == y:
                    continue
                out.add((n, tuple(sorted(atoms + ((x, y),)))))
    if not refused:
        for a in set(atoms):
            lst = list(atoms); lst.remove(a)
            out.add((n, tuple(lst)))
    for x in range(n):
        for y in range(x + 1, n):
            if refused and any((a == (x, y) or a == (y, x)) for a in atoms):
                continue
            def idmap(t, x=x, y=y):
                return x if t == y else (t - 1 if t > y else t)
            out.add((n - 1, tuple(sorted((idmap(a), idmap(b)) for a, b in atoms))))
    return out

def reachable(src, refused, cap_n=3, cap_atoms=3):
    seen, frontier = {src}, [src]
    while frontier:
        s = frontier.pop()
        for t in steps(s, refused, cap_n, cap_atoms):
            if t not in seen:
                seen.add(t); frontier.append(t)
    return seen

def test_reachability_collapse_and_refusal():
    obstructed = (2, ((0, 1),))
    unr = reachable(obstructed, refused=False)
    assert (1, ()) in unr                      # collapse clears obstruction
    assert (1, ((0, 0),)) in unr               # ... and reaches illegal states
    assert all(n >= 1 for (n, _) in unr)       # nonempty never reaches empty
    assert obstructed in reachable((0, ()), refused=False)  # empty reaches all
    ref = reachable(obstructed, refused=True)
    assert (1, ()) not in ref
    assert all(len(atoms) >= 1 for (_, atoms) in ref)       # atom persists
    assert all(all(x != y for (x, y) in atoms) for (_, atoms) in ref)  # legal
    # exact criterion spot-check on WF states with n<=2, atoms<=2 (bounded BFS
    # caps are above the targets, so reachability verdicts are not cap artifacts
    # for these small targets: unrestricted paths need <= max(n)+atoms steps)
    def wf(s):
        n, atoms = s
        return all(x < n and y < n for (x, y) in atoms)
    states = [(n, tuple(sorted(a))) for n in range(3)
              for k in range(3)
              for a in product([(x, y) for x in range(2) for y in range(2)], repeat=k)]
    states = sorted(set(s for s in states if wf(s)))
    for g in states:
        r = reachable(g, refused=False, cap_n=4, cap_atoms=4)
        for h in states:
            expect = (g[0] == 0) or (h[0] > 0)
            assert (h in r) == expect, (g, h)

def test_persistence_clause_fixtures():
    # count clause necessary: removal preserving legality, count drops
    g = (4, ((0, 1), (2, 3), (2, 3)))
    h = (4, ((2, 3), (2, 3)))
    assert h in steps(g, refused=False) and h not in steps(g, refused=True)
    assert len(h[1]) < len(g[1])
    assert all(x != y for (x, y) in h[1])
    # legal clause necessary: loop add, count grows, legality destroyed
    g2, h2 = (1, ()), (1, ((0, 0),))
    assert h2 in steps(g2, refused=False) and h2 not in steps(g2, refused=True)
    assert len(h2[1]) >= len(g2[1])
    # illegal source: both clauses hold, step not refused (scope fence)
    g3, h3 = (1, ((0, 0),)), (1, ((0, 0), (0, 0)))
    assert h3 in steps(g3, refused=False) and h3 not in steps(g3, refused=True)
    assert len(h3[1]) >= len(g3[1])  # count clause; legal clause vacuous

# --- budget vs exhaustion --------------------------------------------------
def search(fuel, cands):
    if fuel == 0:
        return "pending"
    return "found" if True in cands else "noneInList"

def test_budget():
    assert search(0, [True]) == "pending"
    assert search(0, []) == "pending"          # zero budget even if empty
    assert search(1, []) == "noneInList"
    assert search(100, [False]) == search(1, [False])  # fuel magnitude ignored
    # exhaustion is algebra-relative: const-only continuations cannot
    # factor id on Bool; unrestricted continuations can (p = d = id).
    def factors(p, d):
        return all(b == d(p(b)) for b in (False, True))
    consts = [lambda b, c=c: c for c in (False, True)]
    allf = [lambda b, t=t: t[b] for t in product((False, True), repeat=2)]
    assert not any(factors(p, d) for p in consts for d in allf)
    assert any(factors(p, d) for p in allf for d in allf)

if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"PASS {t.__name__}")
    print(f"{len(tests)}/{len(tests)} python controls pass")
