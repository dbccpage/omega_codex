"""Replay the two seed-1912 cuts using the fixed-cap kit and the pinned CWT certifier."""

import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch


def clique_count_and_intersection(adj):
    common = (1 << len(adj)) - 1

    def visit(pool, chosen, need):
        nonlocal common
        if need == 0:
            common &= chosen
            return 1
        total = 0
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            total += visit(pool & adj[bit.bit_length() - 1], chosen | bit, need - 1)
        return total

    count = visit(common, 0, 6)
    return count, {i for i in range(len(adj)) if count and common >> i & 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cwt", type=Path)
    parser.add_argument("kit", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("the upstream certifier requires assertions")
    kit = args.kit.resolve()
    if sha256((kit / "fixed_cap.py").read_bytes()).hexdigest() != "2431051fe275047222b0f16a7003180f66d08cff9e49db591e79ea044f8cd50b":
        parser.error("the kit's fixed_cap.py differs from the pinned source")
    sys.path.insert(0, str(kit))
    import fixed_cap

    cases = [
        ((15, 15, 29, 13, 11), 1674, 1454, 120290, 1461, {1021},
         "f745205c988e5cea4b1d9fcd2738462fd6514b26a7ae342c0c24979f1686b80c"),
        ((15, 16, 29, 13, 11), 1716, 1453, 120027, 0, set(),
         "b655ad35dcb9f5b90faa9525d1f233f7ebb73965c2ba4d7848d2a60081d2f113"),
    ]
    for widths, inside, vertices, edges, count, common, digest in cases:
        with TemporaryDirectory() as tmp, patch.object(fixed_cap, "HALF", widths):
            row = fixed_cap.check_cell((args.cwt.resolve(), 1912, None, None, Path(tmp), False, 0))
            raw = gzip.decompress((Path(tmp) / "seed-1912.json.gz").read_bytes())
        adjacency = [int(bits, 16) for bits in json.loads(raw)]
        direct = row["direct"]
        assert (row["bins"], row["cap_bins"]) == (44913, inside)
        assert (direct["nodes"], direct["edges"], direct["graph_sha256"]) == (vertices, edges, digest)
        assert clique_count_and_intersection(adjacency) == (count, common)
        print(f"{widths}: {vertices} vertices, {edges} edges, {count} six-cliques")
    assert fixed_cap.cap_floor(cases[1][0]) == Fraction(1289456281, 7169347584) > Fraction(1, 6)


if __name__ == "__main__":
    main()
