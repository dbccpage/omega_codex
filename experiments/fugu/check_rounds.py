"""Independent integer controls for ANA-666. Run with python, without -O."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")


def bits(n):
    return list(product(range(2), repeat=n))


def root():
    # Exhaust all Bool-valued readers on two Bool slots against every
    # Bool endomap. Only the two projections commute with all four.
    slots = bits(2)
    def read(r, x):
        return r[2*x[0]+x[1]]
    natural = [r for r in bits(4)
               if all(read(r, (f[x], f[y])) == f[read(r, (x, y))]
                      for x, y in slots for f in slots)]
    assert natural == [(0, 0, 1, 1), (0, 1, 0, 1)]
    assert not any(read(r, (0, 1)) == read(r, (1, 0)) for r in natural)


def local():
    # No match, matched deletion and a self-loop are three different outcomes.
    def step(cuts, rules):
        for i, c in enumerate(cuts):
            if c in rules:
                return cuts[:i] + rules[c] + cuts[i+1:]
        return None
    for n in range(5):
        for xs in bits(n):
            for outputs in product([None, (), (0,), (1,)], repeat=2):
                table = {k: v for k, v in enumerate(outputs) if v is not None}
                assert (step(xs, table) is None) == all(x not in table for x in xs)
    assert step((0,), {0: ()}) == ()
    assert step((0,), {0: (0,)}) == (0,)
    assert all((r + c > r) and (r + c - c == r)
               for r in range(12) for c in range(1, 5))
    assert 5**2 == 4**2 + 3**2 and 4 - 4 == 0 and 10 != 6
    assert all((10 + j - i) - (6 + j - i) == 4
               for i, j in product(range(-3, 4), repeat=2))


def bell():
    for table, expected in [([15, 20, 20, -15], 70), ([25, 25, 25, -25], 100)]:
        total = 0
        for (x, y), e in zip(bits(2), table):
            p = {(a, b): 25 + (-1)**(a ^ b) * e for a, b in bits(2)}
            assert min(p.values()) >= 0 and sum(p.values()) == 100
            for i in (0, 1):
                assert p[i, 0] + p[i, 1] == p[0, i] + p[1, i] == 50
            total += (-1)**(x*y) * sum((-1)**(a ^ b)*p[a, b] for a, b in bits(2))
        assert total == 4*expected > 200
    assert max(sum((r[x] ^ r[2+y]) == x*y for x, y in bits(2))
               for r in bits(4)) == 3
    assert 70**2 <= 8*25**2 < 100**2
    # Real local symmetric probes miss J tensor J. The two PSD numerators
    # I +/- J tensor J square to twice themselves and have trace 4.
    j = [[0, 1], [-1, 0]]
    for sign in [-1, 1]:
        m = [[int(r == c) + sign*j[r//2][c//2]*j[r%2][c%2]
              for c in range(4)] for r in range(4)]
        assert sum(m[i][i] for i in range(4)) == 4
        assert all(sum(m[i][k]*m[k][l] for k in range(4)) == 2*m[i][l]
                   for i, l in product(range(4), repeat=2))


I = [[1, 0], [0, 1]]
Z = [[1, 0], [0, -1]]
X = [[0, 1], [1, 0]]


def tensor(*ms):
    indices = bits(len(ms))
    return [[prod(m[i][j] for m, i, j in zip(ms, r, c))
             for c in indices] for r in indices]


def add(a, b, s=1):
    return [[x+s*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def pair(w, a, b):
    return sum(w[i][j]*a[j//4][i//4]*b[j%4][i%4] for i, j in product(range(16), repeat=2))


def tp(a, s):
    return all(a[2*i][2*j]+a[2*i+1][2*j+1] == s*(i == j) for i, j in bits(2))


def basis():
    # Four independent partial-trace equations leave 12 free matrix units.
    # Include the scale direction. Bilinearity extends the check to complex
    # linear combinations, without assuming Hermiticity or positivity.
    yield tensor(I, [[1, 0], [0, 0]]), 1
    for i, o, j, p in bits(4):
        if o == p == 1:
            continue
        a = [[0]*4 for _ in range(4)]
        a[2*i+o][2*j+p] = 1
        if o == p:
            a[2*i+1][2*j+1] = -1
        yield a, 0


def process():
    i4 = tensor(I, I, I, I)
    w = add(add(add([[0]*16 for _ in range(16)], i4, 5),
                tensor(I, Z, Z, I), 3), tensor(Z, I, X, Z), 4)
    assert sum(w[i][i] for i in range(16)) == 80
    for i, j in product(range(16), repeat=2):
        assert w[i][j] == w[j][i]
        assert sum(w[k][i]*w[k][j] for k in range(16)) == 10*w[i][j]
    bs = list(basis())
    assert len(bs) == 13 and all(tp(a, s) for a, s in bs)
    for (a, s), (b, t) in product(bs, repeat=2):
        assert pair(w, a, b) == 20*s*t
    # Bad process 5(I+ZZZZ) is diagonal PSD but fails normalization.
    bad = add(i4, tensor(Z, Z, Z, Z))
    copy, inv = [[[int(i == j and (i//2 ^ i%2) == f) for j in range(4)]
                  for i in range(4)] for f in range(2)]
    assert tp(copy, 1) and tp(inv, 1) and 5*pair(bad, copy, inv) == 0

    # Scaled Choi factors I +/- X, I +/- Z and I are PSD.
    z = lambda b: add(I, Z, (-1)**b)
    total = 0
    for x, y, task in bits(3):
        alice = [tensor(z(a), z(x)) for a in range(2)]
        bob = [tensor(z(b), I) if task else tensor(add(I, X, (-1)**b), z(b ^ y))
               for b in range(2)]
        assert tp(add(*alice), 4) and tp(add(*bob), 4)
        norm = 0
        for a, b in bits(2):
            p = pair(w, alice[a], bob[b])
            won = b == x if task else a == y
            assert p == 80 + (48 if task else 64)*(1 if won else -1)
            norm += p
            total += p*won
        assert norm == 320
    assert total == 2176 and Fraction(total, 2560) == Fraction(17, 20) > Fraction(3, 4)
    # Grant the later party all possible wins in either order.
    assert max(4 + sum(f[x] == y for x, y in bits(2)) for f in bits(2)) == 6
    assert max(4 + sum(g[y] == x for x, y in bits(2)) for g in bits(2)) == 6


def signs():
    for (x, y, z), (a, b, c) in product(bits(3), repeat=2):
        assert ((x ^ a ^ b) ^ (y ^ b ^ c) ^ (z ^ c ^ a)) == (x ^ y ^ z)
    for u, v in product(range(-4, 5), repeat=2):
        rot = lambda p: (-p[1], p[0])
        assert rot(rot((u, v))) == (-u, -v)


def horizon():
    enc = {(a, b, c, d): (a ^ c, b ^ d, a ^ b ^ c, b ^ c ^ d)
           for a, b, c, d in bits(4)}
    assert len(set(enc.values())) == 16
    for t in range(5):
        counts = Counter(r[:t] for r in enc.values())
        assert len(counts) == 2**t and set(counts.values()) == {2**(4-t)}
        decoded = [i for i in range(4) if all(m[i] == n[i] or enc[m][:t] != enc[n][:t]
                   for m, n in product(enc, repeat=2))]
        assert decoded == [[], [], [], [1, 3], [0, 1, 2, 3]][t]


def mixed():
    def evaluate(s, c, z):
        f = lambda x, y: (x + s*y, y)
        g = lambda x, y: (x, y + c*x)
        return tuple((-1)**z * (a-b) for a, b in zip(f(*g(1, 0)), g(*f(1, 0))))
    assert [evaluate(*args) for args in [(4,20,1),(0,20,1),(4,0,1),(4,20,0)]] == [
        (-80,0),(0,0),(0,0),(80,0)]


if __name__ == "__main__":
    for check in (root, local, bell, process, signs, horizon, mixed):
        check()
        print(check.__name__, "PASS")
