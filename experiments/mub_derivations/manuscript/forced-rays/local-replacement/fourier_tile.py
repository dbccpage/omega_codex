"""Find a three-clique obstruction to a common safe set of these saved labels."""
import gzip
from hashlib import sha256
from itertools import combinations, product
import json

from graphs import validate
from verify import HERE, require


TILE_SHA = "4c8d47b37b6ad0d7d7008753889aa461268e52bc783cc721d275f0d9288d8074"


def graph(n, edges):
    rows = [0]*n
    for a,b in edges:
        require(0 <= a < n and 0 <= b < n and a != b, "invalid label pair")
        require(not (rows[a] >> b & 1), "duplicate label pair")
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    validate(rows)
    return rows


def cliques(rows, need, pool, chosen=()):
    if not need:
        yield chosen
        return
    while pool.bit_count() >= need:
        bit = pool & -pool
        pool ^= bit
        i = bit.bit_length()-1
        yield from cliques(rows, need-1, pool & rows[i], chosen+(i,))


def audit():
    raw = gzip.decompress((HERE/"data"/"dita_fourier_tile.json.gz").read_bytes())
    require(sha256(raw).hexdigest() == TILE_SHA, "wrong published tile")
    leaf = json.loads(raw)["tree"]["Leaf"]
    w = leaf["witness"]
    require(leaf["tag"]=="QuartetBipartiteCliqueExclusion" and w["kind"]=="Bipartite6Clique",
            "wrong tile witness")
    n = w["label_count"]
    require(n == len(w["labels"]) == 68, "label count")
    o, u = graph(n,w["ortho_edges"]), graph(n,w["unbiased_edges"])
    full = (1<<n)-1
    cand = list(cliques(o,6,full))
    require(len(cand)==310, "six-clique count")
    for a,b in combinations(cand,2):
        require(any(not(u[x]>>y & 1) for x in a for y in b), "compatible pair survives")
    # For each (x,y), which candidate third cliques contain at least one
    # label safe against both? Self-pairs are safe on the tile's recorded terms.
    masks = [sum(1<<z for z in a) for a in cand]
    extensions = {}
    for x in range(n):
        for y in range(x+1):
            if u[x]>>y & 1:
                continue
            safe = full & ~(u[x]|u[y])
            extensions[x,y] = sum(1<<i for i,m in enumerate(masks) if m & safe)
    for i,a in enumerate(cand):
        for j in range(i+1,len(cand)):
            b = cand[j]
            possible = 0
            for x,y in product(a,b):
                possible |= extensions.get((max(x,y),min(x,y)),0)
            missing = ((1<<len(cand))-1) & ~((1<<(j+1))-1) & ~possible
            if missing:
                c = cand[(missing & -missing).bit_length()-1]
                choices = list(product(a,b,c))
                require(len(choices) == 216 and all(any(u[x]>>y & 1 for x,y in combinations(t,2))
                        for t in choices), "triple admits a safe selection")
                return {"labels":n, "six_cliques":len(cand), "compatible_pairs":0,
                        "cliques":[a,b,c], "obstructed_selections":len(choices)}
    raise ValueError("no triple obstruction found")


if __name__ == "__main__":
    print(json.dumps(audit()))
