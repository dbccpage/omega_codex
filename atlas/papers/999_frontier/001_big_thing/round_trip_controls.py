#!/usr/bin/env python3
"""Finite F/U controls, not a Lean or Monster construction receipt."""
from itertools import product

def maps(n, m):
    return product(range(m), repeat=n)

def check():
    pairs = sections = upper = chains = demands = 0
    for a, b in product(range(4), repeat=2):
        for f in maps(b, a):
            for u in maps(a, b):
                pairs += 1
                fu = all(f[u[i]] == i for i in range(a))
                uf = all(u[f[i]] == i for i in range(b))
                upper += uf
                if not fu:
                    continue
                sections += 1
                assert uf == (len(set(f)) == b)
                for d in maps(b, 2):
                    demands += 1
                    constant = all(f[i] != f[j] or d[i] == d[j]
                                   for i, j in product(range(b), repeat=2))
                    decoded = all(d[u[f[i]]] == d[i] for i in range(b))
                    assert constant == decoded
                for c in range(4):
                    for g in maps(c, b):
                        for v in maps(b, c):
                            if not all(g[v[i]] == i for i in range(b)):
                                continue
                            chains += 1
                            comp = all(v[u[f[g[i]]]] == i for i in range(c))
                            assert comp == (uf and all(v[g[i]] == i for i in range(c)))
    assert (pairs, sections, upper, chains, demands) == (901, 27, 27, 189, 187)
    print(f"map pairs={pairs}; sections={sections}; upper inverses={upper}; chains={chains}; demands={demands}")

def spin_controls():
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))
    def mul(x, y):
        return (x[0]*y[0]+dot(x[1:], y[1:]),
                *(x[0]*b+y[0]*a for a,b in zip(x[1:], y[1:])))
    count = 0
    for n in range(3, 9):
        basis = [tuple(int(i==j) for j in range(n)) for i in range(n)]
        e,x,y = basis[:3]
        assert mul(mul(x,x),y) == y
        assert mul(x,mul(x,y)) == (0,)*n
        for a,b,c in product(basis,repeat=3):
            count += 1
            assert dot(mul(a,b),c) == dot(a,mul(b,c))
        for a,b in product(basis,repeat=2):
            assert mul(a,b) == mul(b,a)
            assert mul(e,a) == a
    assert count == 1287
    print(f"spin factors: {count} basis-triple checks, n=3..8")

if __name__ == "__main__":
    check()
    spin_controls()
    print("PASS (finite controls only)")
