"""Reconstruct and check the 215 normal-form patterns of CWT seed 2312."""

import argparse
from collections import Counter
from functools import cache
import gzip
import hashlib
from io import BytesIO
from itertools import product
import json
import os
from pathlib import Path
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1]
CELLS = ["".join(bits) for bits in product("01", repeat=4)]


def check_leaf(path, cell, hints, pinned, table, controls):
    import numpy as np
    from certifier import cells, overlap
    from pattern_geometry import pair_rows, row_intervals, row_margin, supported_bins
    from pattern_symmetry import contraction, localize

    bits = tuple(map(int, cell))
    leaf = json.loads(gzip.decompress(path.read_bytes()))
    record = cells.record(path, 2312, 1, bits)
    cells.contains(2312, record, 1, bits)
    overlap.identify(2312, record, 1, bits)
    pinned.stagec_guard.check(pinned.native, record)
    cert = leaf["normal_form"]
    rc = pinned.normal_form
    if cert["format_version"] != 2 or "setup_roots" not in cert:
        raise ValueError("missing bound pattern proposals")
    n = rc.setup(path, cert)
    state = rc.STATE
    bins = state["cover"]["bin_indices"]
    patterns = [list(map(int, c)) for c in state["cliques"]]
    domain = json.dumps({"cliques": patterns, "bin_indices": bins}, sort_keys=True).encode()
    if (hashlib.sha256(domain).hexdigest() != cert["pattern_sha256"]
            or cert["pattern_count"] != n or set(cert["patterns"]) != set(map(str, range(n)))
            or set(hints) - set(cert["patterns"])):
        raise ValueError("pattern or domain binding failed")
    pairs = pair_rows(state, rc)

    @cache
    def intervals(c):
        return row_intervals(bins[c], table)

    @cache
    def completion(key):
        rec = cert["completions"][key]
        if rc.fingerprint(rc.W.unpack(rec["y"])) != key:
            raise ValueError("completion proposal identity")
        return rc.W.from_record(state["model"], rec)

    @cache
    def rate(key, target):
        shared = completion(key)
        return contraction(rc.W, shared, target, shared["native"][target])

    results = []
    for i, colors in enumerate(patterns):
        row = cert["patterns"][str(i)]
        if colors != row["colours"]:
            raise ValueError(f"wrong colours in {cell}/{i}")
        if str(i) in hints:
            margin = row_margin(colors, intervals, hints[str(i)])
            if margin <= 0:
                raise ValueError(f"nonpositive row separator in {cell}/{i}")
            result = {"method": "row", "margin_units": margin}
        else:
            columns = supported_bins(colors, bins, pairs)
            if columns is None:
                result = {"method": "graph"}
            else:
                if "completion" not in row:
                    raise ArithmeticError(f"surviving pattern without a symmetry proposal: {cell}/{i}")
                key, perm, plan = row["completion"], row["perm"], row["plan"]
                if any(type(j) is not int for j in perm) or sorted(perm) != list(range(6)):
                    raise ValueError("invalid column order")
                shared = completion(key)
                order = sorted(range(6), key=perm.__getitem__)
                terminals = localize(rc.W, shared, [columns[j] for j in order],
                                     state["cover"]["bin_radius"], plan)
                if not terminals.get("tube"):
                    result = {"method": "empty_boxes", "terminals": terminals}
                else:
                    target = plan["t"]
                    result = {"method": "symmetry", "q_millionths": rate(key, target),
                              "terminals": terminals}
                    if controls and (cell, i) == ("0010", 9):
                        # Same centre, action, shapes and localization; break the inverse.
                        bad = dict(shared["native"][target])
                        bad["pinv"] = np.zeros_like(bad["pinv"])
                        try:
                            contraction(rc.W, shared, target, bad)
                        except ArithmeticError as exc:
                            if str(exc) != "moving inverse defect":
                                raise
                            result["control"] = "zero moving inverse rejected"
                        else:
                            raise ValueError("false inverse accepted")
        actual = "CLASSIFIED" if result["method"] == "symmetry" else "EXCLUDED"
        if actual != row["status"]:
            raise ValueError(f"{cell}/{i}: derived {actual}, deposited {row['status']}")
        results.append(result)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cwt", type=Path, help="pinned NoFourMUBS source checkout")
    parser.add_argument("--cell", choices=CELLS, action="append", help="check one child (repeatable)")
    parser.add_argument("--controls", action="store_true", help="challenge the moving inverse in cell 0010 if selected")
    parser.add_argument("--output", type=Path, help="write the derived per-pattern results")
    args = parser.parse_args()
    for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[name] = "1"
    sys.path.insert(0, str(PAPER / "code/python"))
    sys.path.insert(0, str(PAPER / "manuscript/forced-rays/local-replacement"))
    import ct_seed_geometry as geometry
    from integer_edges import phase_table
    from normal_form import prepare
    from upstream import REV

    geom = geometry.replay(geometry.read_packet())
    if geom.get("parent_side_overlaps") != 32 or geom.get("cells_contained") != 16:
        raise ValueError(f"seed geometry check failed: {geom}")
    pinned = prepare(args.cwt.resolve())
    table = phase_table()
    hints = json.loads((HERE / "row-separators.json").read_bytes())
    if set(hints) != set(CELLS):
        raise ValueError("wrong row-separator cell set")
    selected = args.cell or CELLS
    if len(selected) != len(set(selected)):
        raise ValueError("duplicate cell")
    results = {}
    archive = (geometry.EVIDENCE / "leaves.tar").read_bytes()
    tree = (geometry.EVIDENCE / "tree.json").read_bytes()
    digest = hashlib.sha256(b"tree.json\0" + tree + b"leaves.tar\0" + archive).hexdigest()
    if digest != geometry.TREE_HASH:
        raise ValueError("unexpected archive for pattern replay")
    with tarfile.open(fileobj=BytesIO(archive)) as leaves, TemporaryDirectory() as tmp:
        path = Path(tmp) / "cell.json.gz"
        for cell in selected:
            with leaves.extractfile("leaves/1_" + "_".join(cell) + ".json.gz") as member:
                path.write_bytes(member.read())
            results[cell] = check_leaf(path, cell, hints[cell], pinned, table, args.controls)
            methods = Counter(row["method"] for row in results[cell])
            print(cell, dict(methods), flush=True)
    totals = Counter(row["method"] for rows in results.values() for row in rows)
    print("Patterns checked", sum(totals.values()), dict(totals))
    if args.output:
        hint_bytes = json.dumps(hints, sort_keys=True, separators=(",", ":")).encode()
        report = {
            "seed": 2312,
            "cwt_revision": REV,
            "certificate_sha256": digest,
            "separator_sha256": hashlib.sha256(hint_bytes).hexdigest(),
            "method_counts": dict(sorted(totals.items())),
            "cells": results,
        }
        args.output.write_bytes((json.dumps(report, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()
