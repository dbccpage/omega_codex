"""Check the finite exterior graphs, including undirected edges and self-loops."""
import gzip
import hashlib
import json
from pathlib import Path

from verify import HERE, require


def validate(rows):
    n = len(rows)
    for i, row in enumerate(rows):
        require(0 <= row < 1 << n and not (row >> i & 1), "invalid vertex or self-loop")
        rest = row
        while rest:
            bit = rest & -rest
            require(rows[bit.bit_length()-1] >> i & 1, "asymmetric edges")
            rest ^= bit


def digest(rows):
    width = (len(rows)+7)//8
    return hashlib.sha256(b"".join(r.to_bytes(width, "little") for r in rows)).hexdigest()


def find_six(rows):
    """Greedy independent classes bound clique size in each remaining suffix."""
    def visit(pool, need, prefix):
        if need == 0:
            return prefix
        left, color = pool, 0
        order = []
        while left:
            color += 1
            available = left
            while available:
                bit = available & -available
                i = bit.bit_length()-1
                order.append((i, color))
                left ^= bit
                available &= ~bit & ~rows[i]
        for i, bound in reversed(order):
            if bound < need:
                break
            choice = visit(pool & rows[i], need-1, prefix+(i,))
            if choice is not None:
                return choice
            pool ^= 1 << i
        return None
    return visit((1 << len(rows))-1, 6, ())


def read_graph(key, kind, expected):
    with gzip.open(HERE/"data"/"graphs"/f"{key}.{kind}.json.gz", "rt") as handle:
        rows = [int(x, 16) for x in json.load(handle)]
    validate(rows)
    require(len(rows) == expected["labels"] and digest(rows) == expected[kind]["sha256"], "graph binding")
    require(sum(r.bit_count() for r in rows) == 2*expected[kind]["edges"], "edge count")
    require(find_six(rows) is None, "six-clique in exterior")
    return rows


def main():
    manifest = json.loads((HERE/"data"/"normal-form.json").read_text())
    for key, record in manifest.items():
        for kind in ("stagec", "integer"):
            read_graph(key, kind, record)
        print(key, record["bins"], record["inside"], record["labels"],
              record["stagec"]["edges"], record["integer"]["edges"], "no exterior K6")

if __name__ == "__main__":
    main()
