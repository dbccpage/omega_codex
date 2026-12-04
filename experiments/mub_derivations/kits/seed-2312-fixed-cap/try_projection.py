"""Compare two candidate bases through a shared, narrow ray color on CWT seed 2312."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import sys
import tarfile
from tempfile import TemporaryDirectory

TREE_HASH = "51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc"
DEN, RES = 192, 96


def diameter_bound(bins):
    """Bound Re sum_i x_i conjugate(y_i) for dephased unit entries, before normalization."""
    if not bins or any(len(row) != 5 for row in bins):
        raise ValueError("missing five-dimensional bins")
    widths = []
    for axis in zip(*bins):
        if any(type(i) is not int or not (i % 2) for i in axis):
            raise ValueError("not a finest-grid midpoint")
        # Shortest circular arc containing all centers on this coordinate.
        xs = sorted({i % DEN for i in axis})
        gaps = [b - a for a, b in zip(xs, xs[1:] + [xs[0] + DEN])]
        widths.append(DEN - max(gaps))
    # Each phase is at most half a bin away from its center. The zeroth phase is fixed.
    bound = 6 - Q(2 * 22**2, 7**2) * sum((Q(w, DEN) + Q(1, RES)) ** 2 for w in widths)
    return bound, widths


def certificate(patterns, bins):
    if not patterns:
        return dict(patterns=0, empty_cover=True)
    common = set.intersection(*(set(c) for c in patterns))
    candidates = []
    for k in common:
        bound, widths = diameter_bound(bins[k])
        if bound > 0 and bound**2 > 6:
            candidates.append((bound, -k, widths))
    if not candidates:
        return None
    bound, neg_k, widths = max(candidates)
    selected = bins[-neg_k]
    support = [sorted({row[j] % DEN for row in selected}) for j in range(5)]
    return dict(
        patterns=len(patterns),
        pattern_colors=[list(map(int, p)) for p in patterns],
        selected_bins=len(selected),
        axis_support=support,
        bin_sha256=sha256(
            json.dumps(selected, separators=(",", ":")).encode()
        ).hexdigest(),
        common_colors=sorted(common),
        color=int(-neg_k),
        widths=widths,
        real_sum_lower=str(bound),
        squared_overlap_lower=str(bound**2 / 36),
    )


def check_cell(job):
    base, cell, payload = job
    os.environ["MUB_CERTIFIER_ROOT"] = str(base)
    for name in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
        "OMP_NUM_THREADS",
    ):
        os.environ[name] = "1"
    sys.path.insert(0, str(base / "TripleClassification/certifier"))
    from certifier import cells, overlap, pinned
    from flint import ctx

    RC = pinned.normal_form
    packet = json.loads(gzip.decompress(payload))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "cell.json.gz"
        path.write_bytes(payload)
        rec = cells.record(path, 2312, 1, cell)
    cells.contains(2312, rec, 1, cell)
    overlap.identify(2312, rec, 1, cell)
    pinned.stagec_guard.check(pinned.native, rec)
    ctx.prec = 160
    ball = RC.SC.Ball(rec)
    if not RC.SC.certify_c1(ball, max_boxes=4096)["ok"]:
        raise ValueError("C1 enclosure failed")
    model = RC.P.normal_form(ball, prec=160)
    # This is the only normal_form field read. Its entries are proposed color centers.
    roots = RC.W.unpack(packet["normal_form"]["setup_roots"])
    # The grid sizes are part of the pinned Stage C implementation.
    if RC.NC.stagec.DEN != DEN or RC.NC.stagec.bins.__defaults__[0][-1] != RES:
        raise ValueError("unexpected Stage C binning convention")
    cover = RC.NC.complete_cover(ball, model, roots)
    cliques = cover["cliques"]
    first = len(cliques)
    result = certificate(cliques, cover.get("bin_indices", []))
    stage = "initial_color_patterns"
    if result is None:
        _, _, cliques, _ = RC.NC.contract_patterns(model, roots, cover)
        result = certificate(cliques, cover["bin_indices"])
        stage = "contracted_color_patterns"
    return dict(
        cell="".join(map(str, cell)),
        initial_patterns=first,
        tested_at=stage,
        full_bins=cover["summary"]["bins"],
        result=result,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("oracle", type=Path)
    p.add_argument("evidence", type=Path)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--cell")
    args = p.parse_args()
    tree_digest = sha256()
    for name in ("tree.json", "leaves.tar"):
        tree_digest.update(name.encode() + b"\0" + (args.evidence / name).read_bytes())
    if tree_digest.hexdigest() != TREE_HASH:
        raise ValueError("tree digest mismatch")
    jobs = []
    with tarfile.open(args.evidence / "leaves.tar") as tar:
        for bits in product((0, 1), repeat=4):
            if args.cell and "".join(map(str, bits)) != args.cell:
                continue
            path = "leaves/1_" + "_".join(map(str, bits)) + ".json.gz"
            jobs.append((args.oracle.resolve(), bits, tar.extractfile(path).read()))
    if not jobs:
        raise ValueError("no such cell")
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for row in pool.map(check_cell, jobs):
            print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
