"""Fixed phase-cap test on CWT seed 2312. The reduced graph checks use integer bitsets."""

from fractions import Fraction as Q
import gzip
from hashlib import sha256
import math
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from try_projection import TREE_HASH

CENTER = (128, 14, 0, 126, 114)
HALF = (8, 8, 22, 6, 4)
DEN = 192
SOURCE_SEED = 2312
ATLAS_HASH = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"


def nearest_seeds(base):
    """Choose three candidates by labelled dephased center distance before testing any graph."""
    raw = (
        base / "proof/seed_atlas/results/seed_atlas_certificate.json.gz"
    ).read_bytes()
    if sha256(raw).hexdigest() != ATLAS_HASH:
        raise ValueError("wrong original atlas")
    seeds = json.loads(gzip.decompress(raw))["seeds"]
    origin = seeds[SOURCE_SEED]

    def center(record):
        phases = list(map(float.fromhex, record["P"]))
        return [
            phases[6 * i + j] - phases[6 * i] - phases[j] + phases[0]
            for i in range(1, 6)
            for j in range(1, 6)
        ]

    source = center(origin)
    ranked = []
    for index, record in enumerate(seeds):
        if index == SOURCE_SEED or (record["o"], record["gauge"]) != (
            origin["o"],
            origin["gauge"],
        ):
            continue
        square_distance = sum(
            math.remainder(a - b, math.tau) ** 2 for a, b in zip(source, center(record))
        )
        ranked.append((square_distance, index))
    return [index for _, index in sorted(ranked)[:3]]


def cap_floor(half):
    if len(half) != len(CENTER) or any(h < 0 for h in half):
        raise ValueError("the phase box needs five nonnegative half-widths")
    lower = 6 - 2 * Q(22, 7) ** 2 * sum(Q(2 * h, DEN) ** 2 for h in half)
    if lower <= 0 or lower**2 <= 6:
        raise ValueError("cap allows the unbiased threshold")
    return lower**2 / 36


def six_clique(adj):
    """Branch on increasing vertex id. The remaining bitset meets all previous neighbors."""
    visits = 0

    def find(pool, chosen, need):
        nonlocal visits
        visits += 1
        if not need:
            return chosen
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            j = bit.bit_length() - 1
            answer = find(pool & adj[j], chosen + [j], need - 1)
            if answer is not None:
                return answer
        return None

    return find((1 << len(adj)) - 1, [], 6), visits


def check_graph(orth):
    import numpy as np

    if not np.array_equal(orth, orth.T) or np.diag(orth).any():
        raise ValueError("wrong graph shape or loops")
    packed = np.packbits(orth, axis=1, bitorder="little")
    adj = [int.from_bytes(row.tobytes(), "little") for row in packed]
    witness, visits = six_clique(adj)
    return dict(
        nodes=len(adj),
        edges=int(orth.sum()) // 2,
        witness=witness,
        calls=visits,
        graph_sha256=sha256(packed.tobytes()).hexdigest(),
    ), adj


def check_cell(job, *, base_half=HALF):
    base, seed, cell, payload, graphs, compare, padding = job
    half = tuple(h + padding for h in base_half)
    floor = cap_floor(half)
    os.environ["MUB_CERTIFIER_ROOT"] = str(base)
    for key in (
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ):
        os.environ[key] = "1"
    sys.path.insert(0, str(base / "TripleClassification/certifier"))
    from certifier import cells, overlap, pinned
    from flint import ctx
    import numpy as np

    sc = pinned.native.NC.stagec
    # Deliberately remove the entire normal_form certificate, including proposed ray centers.
    if cell is None:
        if sha256(pinned.ATLAS.read_bytes()).hexdigest() != ATLAS_HASH:
            raise ValueError("wrong original atlas")
        rec = pinned.original(seed)
    else:
        packet = json.loads(gzip.decompress(payload))
        del packet["normal_form"]
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "cell.json.gz"
            path.write_bytes(gzip.compress(json.dumps(packet).encode()))
            rec = cells.record(path, seed, 1, cell)
        cells.contains(seed, rec, 1, cell)
        overlap.identify(seed, rec, 1, cell)
    pinned.stagec_guard.check(pinned.native, rec)
    ctx.prec = 160
    ball = pinned.seedcert.Ball(rec)
    if not pinned.seedcert.certify_c1(ball, max_boxes=4096)["ok"]:
        raise ValueError("C1 enclosure failed")
    model = pinned.patches.normal_form(ball, prec=160)
    args, _ = pinned.native.NC.model_stage_c_args(ball, model)
    U, m = sc.bins(
        args["P"], args["rcol"], rF=args["rF"], tang=(args["T"], args["rH"], args["nN"])
    )
    if U is None or (m, sc.DEN) != (96, DEN):
        raise ValueError("incomplete/wrong grid")
    ki = sc._toint(U)
    if np.any(ki % 2 != 1):
        raise ValueError("invalid bin midpoint")
    dist = np.abs((ki - np.array(CENTER) + DEN // 2) % DEN - DEN // 2)
    inside = np.all(dist + 1 <= np.array(half), axis=1)  # half a bin on each side
    clusters = sc.cluster(U[~inside], m, radius=0.02)
    if clusters is None:
        raise ValueError("unresolved clustering")
    centers, radii = clusters
    # Two rays of one label differ in centered phase by <= 4*pi*r.
    # Therefore Re(sum e^{i diff}) after alignment is >= 6-(4*pi*r)^2/2 > 0.
    if any(not 0 <= r < 0.125 for r in radii):
        raise ValueError("a label could contain orthogonal rays")
    orth, _ = sc.edges(centers, radii)
    direct, adj = check_graph(orth)
    name = "parent" if cell is None else "".join(map(str, cell))
    if seed != SOURCE_SEED:
        name = f"seed-{seed}"
        if padding:
            name += f"-pad-{padding}"
    if graphs:
        (graphs / (name + ".json.gz")).write_bytes(
            gzip.compress(json.dumps([format(a, "x") for a in adj]).encode(), mtime=0)
        )
    control = {}
    if compare or seed != SOURCE_SEED:
        # Repeat on the same whole-ball bins, preserving all vertices, and test the
        # published two-basis graph predicate on the same direct edge information.
        all_centers, all_radii = sc.cluster(U, m, radius=0.02)
        full_orth, full_unb = sc.edges(all_centers, all_radii)
        uncut, _ = check_graph(full_orth)
        control = dict(uncut_six_clique=uncut["witness"], uncut_labels=len(all_centers))
    if compare:
        try:
            full_pass, steps = sc.two_cliques(full_orth, full_unb)
        except RuntimeError as exc:
            if str(exc) != "cap":
                raise
            full_pass, steps = None, sc.two_cliques.__defaults__[0] + 1
        control.update(
            two_clique_exclusion=full_pass,
            two_clique_steps=steps,
        )
    return dict(
        cell=name,
        control=control,
        bins=len(U),
        cap_bins=int(inside.sum()),
        outside_bins=int((~inside).sum()),
        direct=direct,
        final=direct,
        overlap_floor=str(floor),
    )


def main():
    import argparse
    import tarfile
    from itertools import product
    from concurrent.futures import ProcessPoolExecutor

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("oracle", type=Path)
    p.add_argument(
        "evidence", type=Path, nargs="?", help="seed-tree directory for a child replay"
    )
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--graphs", type=Path)
    p.add_argument(
        "--padding",
        type=int,
        default=0,
        help="add this many grid units to every half-width in the neighbor test",
    )
    selection = p.add_mutually_exclusive_group()
    selection.add_argument(
        "--neighbors",
        action="store_true",
        help="test the unchanged cap on the three nearest parent centers",
    )
    selection.add_argument(
        "--parent",
        action="store_true",
        help="test the original seed without opening the tree",
    )
    p.add_argument(
        "--compare", action="store_true", help="also run controls on the full graph"
    )
    args = p.parse_args()
    if args.padding < 0 or (args.padding and not args.neighbors):
        p.error(
            "padding must be nonnegative and is available only for the neighbor test"
        )
    try:
        cap_floor(tuple(h + args.padding for h in HALF))
    except ValueError as e:
        p.error(str(e))
    if not __debug__:
        p.error("run with Python assertions enabled for the pinned predicates")
    if not (args.parent or args.neighbors) and args.evidence is None:
        p.error("the evidence directory is required for a child replay")
    if args.graphs:
        args.graphs.mkdir(exist_ok=True, parents=True)
    if args.parent or args.neighbors:
        seeds = nearest_seeds(args.oracle) if args.neighbors else [SOURCE_SEED]
        jobs = [
            (
                args.oracle.resolve(),
                seed,
                None,
                None,
                args.graphs,
                args.compare,
                args.padding,
            )
            for seed in seeds
        ]
    else:
        h = sha256()
        for n in ("tree.json", "leaves.tar"):
            h.update(n.encode() + b"\0" + (args.evidence / n).read_bytes())
        if h.hexdigest() != TREE_HASH:
            raise ValueError("wrong tree")
        with tarfile.open(args.evidence / "leaves.tar") as f:
            jobs = [
                (
                    args.oracle.resolve(),
                    SOURCE_SEED,
                    c,
                    f.extractfile(
                        "leaves/1_" + "_".join(map(str, c)) + ".json.gz"
                    ).read(),
                    args.graphs,
                    args.compare,
                    0,
                )
                for c in product((0, 1), repeat=4)
            ]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for row in pool.map(check_cell, jobs):
            print(json.dumps(row, sort_keys=True), flush=True)
            if not args.neighbors and row["direct"]["witness"] is not None:
                raise SystemExit(
                    "outside graph contains a candidate six-clique; cap hit inconclusive"
                )


if __name__ == "__main__":
    main()
