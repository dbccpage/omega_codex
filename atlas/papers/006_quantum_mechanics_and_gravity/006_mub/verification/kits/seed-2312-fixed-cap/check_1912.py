"""Replay the two seed-1912 cuts using the fixed-cap kit and the pinned CWT certifier."""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_cap
from audit import receipt_directory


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


def check_saved(saved, regenerated, name):
    for key in ("bins", "cap_bins", "outside_bins", "overlap_floor", "direct", "final"):
        if saved[key] != regenerated[key]:
            raise ValueError(f"{name}: saved {key} differs from geometry replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cwt", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("the upstream certifier requires assertions")
    cases = [
        ((15, 15, 29, 13, 11), "seed-1912-pad-7", 1674, 1454, 120290, 1461, {1021},
         "f745205c988e5cea4b1d9fcd2738462fd6514b26a7ae342c0c24979f1686b80c"),
        ((15, 16, 29, 13, 11), "seed-1912-second-16", 1716, 1453, 120027, 0, set(),
         "b655ad35dcb9f5b90faa9525d1f233f7ebb73965c2ba4d7848d2a60081d2f113"),
    ]
    kit = Path(__file__).resolve().parent
    narrow = [json.loads(line) for line in (receipt_directory(kit) / "neighbors-expanded.jsonl").read_text().splitlines()]
    wide = json.loads((kit / "seed-1912-second-16.json").read_text())
    saved = {record["cell"]: record for record in [*narrow, wide]}
    saved_graphs = kit / "graphs"
    for widths, name, inside, vertices, edges, count, common, digest in cases:
        with TemporaryDirectory() as tmp:
            row = fixed_cap.check_cell(
                (args.cwt.resolve(), 1912, None, None, Path(tmp), False, 0),
                base_half=widths,
            )
            raw = gzip.decompress((Path(tmp) / "seed-1912.json.gz").read_bytes())
        if name == wide["cell"] and wide["half_widths"] != list(widths):
            raise ValueError("saved second-coordinate cap width differs")
        check_saved(saved[name], row, name)
        assert raw == gzip.decompress((saved_graphs / (name + ".json.gz")).read_bytes())
        adjacency = [int(bits, 16) for bits in json.loads(raw)]
        direct = row["direct"]
        assert (row["bins"], row["cap_bins"]) == (44913, inside)
        assert (direct["nodes"], direct["edges"], direct["graph_sha256"]) == (vertices, edges, digest)
        assert clique_count_and_intersection(adjacency) == (count, common)
        print(f"{widths}: {vertices} vertices, {edges} edges, {count} six-cliques")
    assert fixed_cap.cap_floor(cases[1][0]) == Fraction(1289456281, 7169347584) > Fraction(1, 6)


if __name__ == "__main__":
    main()
