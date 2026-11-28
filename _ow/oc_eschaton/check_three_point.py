from itertools import product

X = range(3)
pairs = list(product(X, repeat=2))
live, retained = set(X), set(pairs)
D = guarded = {(1, 2), (2, 1)}
g = (0, 2, 1)
maps = (tuple(X), g)
old, new = (0, 0, 0), (0, 0, 1)

def kernel(view):
    return {(x, y) for x, y in pairs if view[x] == view[y]}

def image(r, f):
    return {(f[x], f[y]) for x, y in r}

z_old, z_new = kernel(old), kernel(new)
diag = {(x, x) for x in X}
assert all(f[x] in live for f in maps for x in live)
assert all(image(r, f) <= r for f in maps for r in (retained, guarded, z_old, D))
assert D == {(y, x) for x, y in D} and not (D & diag)
assert (retained & z_old & guarded) == D
assert z_new <= z_old
assert not (retained & z_new & guarded)
assert (0, 1) in z_new and (g[0], g[1]) not in z_new
assert len(set(new)) == 2

def is_equivalence(r):
    return (
        diag <= r
        and all((y, x) in r for x, y in r)
        and all((x, z) in r for x, y, z in product(X, repeat=3)
                if (x, y) in r and (y, z) in r)
    )

relations = ({p for p, bit in zip(pairs, bits) if bit}
             for bits in product((False, True), repeat=len(pairs)))
equivalences = [r for r in relations if is_equivalence(r)]
assert len(equivalences) == 5
assert [r for r in equivalences if (1, 2) not in r and image(r, g) <= r] == [diag]
