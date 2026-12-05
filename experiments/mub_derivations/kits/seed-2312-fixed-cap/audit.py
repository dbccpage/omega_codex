"""Replay the saved graphs and the witness tests using standard-library Python."""

import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sqlite3
import subprocess

from fixed_cap import CENTER, DEN, HALF, cap_floor, six_clique


def packed(adj):
    width = (len(adj) + 7) // 8
    return b"".join(row.to_bytes(width, "little") for row in adj)


def signoff_test(folder):
    signatures = [frozenset(pair) for pair in combinations("pqrs", 2)]
    pairs = list(combinations(range(3), 2))

    def report(history):
        return tuple(len(history[i] & history[j]) for i, j in pairs)

    def decision(history):
        return bool(frozenset.intersection(*history))

    examples = [
        tuple(map(frozenset, h)) for h in [("pq", "pr", "ps"), ("pq", "pr", "qr")]
    ]
    assert all(report(h) == (1, 1, 1) for h in examples)
    assert [decision(h) for h in examples] == [True, False]
    tally = [0, 0]
    histories = 0
    for history in product(signatures, repeat=3):
        histories += 1
        if report(history) == (1, 1, 1):
            tally[decision(history)] += 1
    assert histories == 216 and tally == [24, 24]
    with sqlite3.connect(":memory:") as db:
        joined = db.execute((folder / "signoffs.sql").read_text()).fetchall()
    assert joined == [("A", "p"), ("B", None)]
    return dict(
        examples=dict(joined),
        histories=histories,
        pairwise_one=sum(tally),
        eligible=tally[1],
        ineligible=tally[0],
    )


def geometry_inventory(rows):
    """Bind each saved bin partition to its named graph and overlap bound."""
    entries = sorted((r["cell"], r["bins"], r["cap_bins"], r["outside_bins"],
                      r["direct"]["graph_sha256"], r["overlap_floor"]) for r in rows)
    if len({entry[0] for entry in entries}) != len(entries):
        raise ValueError("duplicate geometry receipt")
    return sha256(json.dumps(entries, separators=(",", ":")).encode()).hexdigest()


def audit_graph(folder, receipt, floor, rust):
    graph = folder / "graphs" / (receipt["cell"] + ".json.gz")
    with gzip.open(graph, "rt") as stream:
        adj = [int(row, 16) for row in json.load(stream)]
    info = receipt["direct"]
    assert info == receipt["final"]
    assert Fraction(receipt["overlap_floor"]) == floor
    assert receipt["cap_bins"] + receipt["outside_bins"] == receipt["bins"]
    n = len(adj)
    assert n == info["nodes"]
    assert all(0 <= row < 1 << n and not (row >> i) & 1 for i, row in enumerate(adj))
    assert all(
        (row >> j) & 1 == (adj[j] >> i) & 1
        for i, row in enumerate(adj)
        for j in range(i)
    )
    assert sum(row.bit_count() for row in adj) == 2 * info["edges"]
    assert sha256(packed(adj)).hexdigest() == info["graph_sha256"]
    witness, calls = six_clique(adj)
    assert witness == info["witness"] and calls == info["calls"]
    if witness is not None:
        assert len(set(witness)) == 6
        assert all((adj[i] >> j) & 1 for i, j in combinations(witness, 2))
    count = rust_count(adj, rust) if rust else None
    if count is not None:
        assert (count == 0) == (witness is None)
    return adj, count


def rust_count(adj, rust):
    return int(subprocess.check_output([rust, str(len(adj))], input=packed(adj)))


def receipt_directory(folder):
    if (folder / "parent.jsonl").is_file():
        return folder
    return folder.resolve().parents[1] / "docs" / "seed-2312-fixed-cap"


def audit(folder, rust):
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    receipts = receipt_directory(folder)
    parent = json.loads((receipts / "parent.jsonl").read_text())
    assert parent["cell"] == "parent"
    children = [
        json.loads(s) for s in (receipts / "fixed-cap.jsonl").read_text().splitlines()
    ]
    expected = ["".join(map(str, bits)) for bits in product((0, 1), repeat=4)]
    assert [r["cell"] for r in children] == expected

    neighbor_files = [
        ([json.loads(s) for s in (receipts / name).read_text().splitlines()], padding)
        for name, padding in [("neighbors.jsonl", 0), ("neighbors-expanded.jsonl", 7)]
    ]
    widened = json.loads((folder / "seed-1912-second-16.json").read_text())
    reference = json.loads((folder / "audit.json").read_text())
    rows = [parent, *children, widened]
    for group, _ in neighbor_files:
        rows.extend(group)
    inventory_digest = geometry_inventory(rows)
    if inventory_digest != reference["geometry_inventory_sha256"]:
        raise ValueError("saved bin partitions or their graph bindings differ from the geometry inventory")

    floor = cap_floor(HALF)
    assert floor == Fraction(32293, 6 * 7056) ** 2 > Fraction(1, 6)
    for invalid in ([DEN // 2] * 5, [15], [8] * 6, [8, 8, 22, 6, -4]):
        try:
            cap_floor(invalid)
        except ValueError:
            pass
        else:
            raise ValueError(f"accepted an invalid cap: {invalid}")
    differences = [Fraction(5, 6)] + 5 * [Fraction(-1, 6)]
    assert sum(differences) == 0 and sum(x * x for x in differences) == Fraction(5, 6)

    adj, _ = audit_graph(folder, parent, floor, rust)
    assert parent["direct"]["witness"] is None
    for r in children:
        assert r["direct"]["witness"] is None
        audit_graph(folder, r, floor, rust)

    neighbors = {}
    for receipts, padding in neighbor_files:
        suffix = f"-pad-{padding}" if padding else ""
        assert [r["cell"] for r in receipts] == [
            f"seed-{i}{suffix}" for i in (2343, 2206, 1912)
        ]
        overlap = cap_floor(tuple(h + padding for h in HALF))
        for r in receipts:
            _, count = audit_graph(folder, r, overlap, rust)
            neighbors[r["cell"]] = dict(
                status="forced_hit"
                if r["direct"]["witness"] is None
                else "inconclusive",
                six_cliques=count,
            )

    assert widened["cell"] == "seed-1912-second-16"
    assert widened["half_widths"] == [15, 16, 29, 13, 11]
    floor_1912 = cap_floor(widened["half_widths"])
    assert floor_1912 == Fraction(1289456281, 7169347584) > Fraction(1, 6)
    assert all(h + 7 <= w for h, w in zip(HALF, widened["half_widths"]))
    assert widened["direct"]["witness"] is None
    _, count = audit_graph(folder, widened, floor_1912, rust)
    neighbors[widened["cell"]] = dict(status="forced_hit", six_cliques=count)

    # Both searches must detect a deliberately planted six-clique.
    mutant = list(adj)
    for i in range(6):
        mutant[i] |= 63 ^ (1 << i)
    assert six_clique(mutant)[0] is not None
    if rust:
        assert rust_count(mutant, rust) > 0

    result = dict(
        geometry_inventory_sha256=inventory_digest,
        parent_bins=parent["bins"],
        parent_inside=parent["cap_bins"],
        parent_vertices=len(adj),
        parent_edges=parent["direct"]["edges"],
        children=len(children),
        child_bin_total=sum(r["bins"] for r in children),
        child_inside_total=sum(r["cap_bins"] for r in children),
        parent_original_cap_outside_six_cliques=0,
        parent_enlarged_cap_hit="by_inclusion",
        neighboring_seeds=neighbors,
        center=list(CENTER),
        half_width=list(HALF),
        phase_denominator=DEN,
        squared_overlap_floor=str(floor),
        rust_checked=bool(rust),
        planted_clique_detected=True,
        full_width_rejected=True,
        self_comparison_squared_sum="5/6",
        signoffs=signoff_test(folder),
    )
    expected = reference
    if rust is None:
        expected["rust_checked"] = False
        for neighbor in expected["neighboring_seeds"].values():
            neighbor["six_cliques"] = None
    if json.dumps(result, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError("graph replay differs from the recorded audit")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "folder", type=Path, nargs="?", default=Path(__file__).resolve().parent
    )
    parser.add_argument("--rust", type=Path)
    args = parser.parse_args()
    audit(args.folder, args.rust.resolve() if args.rust else None)
