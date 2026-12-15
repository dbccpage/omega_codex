"""Rebuild both exterior graphs from the pinned whole-ball normal-form enclosures."""
import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import sys

from graphs import digest, find_six, validate
from upstream import check_sources
from verify import CENTER, DEN, HALF, HERE, require


def prepare(root):
    if not __debug__:
        raise RuntimeError("CWT uses Python assertions in its geometric certifier")
    for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        os.environ[k] = "1"
    check_sources(root)
    os.environ["MUB_CERTIFIER_ROOT"] = str(root)
    sys.path.insert(0, str(root/"TripleClassification/certifier"))
    from portable_binding import configure
    configure(root)
    from certifier import pinned
    return pinned


def surviving(pinned, seed):
    import numpy as np
    from flint import ctx
    ctx.prec = 160
    record = pinned.original(seed)
    pinned.stagec_guard.check(pinned.native, record)
    ball = pinned.seedcert.Ball(record)
    require(pinned.seedcert.certify_c1(ball, max_boxes=4096)["ok"], "whole-ball enclosure")
    model = pinned.patches.normal_form(ball, prec=160)
    a, _ = pinned.native.NC.model_stage_c_args(ball, model)
    sc = pinned.native.NC.stagec
    u, m = sc.bins(a["P"], a["rcol"], rF=a["rF"], tang=(a["T"],a["rH"],a["nN"]))
    require(u is not None and (m, sc.DEN) == (96, DEN), "incomplete grid")
    grid = sc._toint(u)
    require(grid.dtype == np.int64 and grid.shape[1:] == (5,) and np.all(grid % 2 == 1)
            and np.max(abs(grid)) <= 384, "invalid grid")
    return sc, u, grid


def center_ids(points):
    return [tuple(int(t) % DEN for t in row) for row in points]


def edge_difference(stage, integer, centers):
    pairs = []
    for i, (a,b) in enumerate(zip(stage, integer)):
        diff = (a ^ b) & ((1 << i)-1)
        while diff:
            bit = diff & -diff
            j = bit.bit_length()-1
            pairs.append(("stagec" if a & bit else "integer", j, i, *centers[j], *centers[i]))
            diff ^= bit
    return pairs


def rebuild(sc, u, grid, width):
    import numpy as np
    from integer_edges import make_clusters, possible_orthogonality, phase_table
    half = (HALF[0], width, *HALF[2:])
    contained = np.all(np.abs((grid-CENTER+96)%192-96)+1 <= half, axis=1)
    clusters = sc.cluster(u[~contained], 96, radius=0.02)
    require(clusters is not None, "unresolved Stage C cluster")
    cc, radii = clusters
    require(np.all((radii>=0) & (radii<1/8)), "uncertified self-pair")
    ortho, _ = sc.edges(cc, radii)
    stage = [int.from_bytes(row.tobytes(), "little") for row in
             np.packbits(ortho, axis=1, bitorder="little")]
    ci, r = make_clusters(grid[~contained])
    require(0 <= int(r.min()) and int(r.max()) <= 32000, "integer product range")
    rows = possible_orthogonality(ci, r, phase_table())
    centers, ic = center_ids(sc._toint(cc)), center_ids(ci)
    lookup = {c:i for i,c in enumerate(ic)}
    require(len(set(centers)) == len(centers) == len(lookup) == len(ic)
            and set(centers)==set(ic), "cluster center mismatch")
    if centers == ic:
        integer = rows
    else:
        ix = [lookup[c] for c in centers]
        integer = [sum(1<<j for j,v in enumerate(ix) if rows[i] >> v & 1) for i in ix]
    info = {"bins":len(grid), "inside":int(contained.sum()), "labels":len(centers),
            "grid_sha256":hashlib.sha256((grid%192).astype(np.uint8).tobytes()).hexdigest()}
    for kind,g in (("stagec",stage),("integer",integer)):
        validate(g)
        require(find_six(g) is None, f"{kind} retains a six-clique")
        info[kind] = {"edges":sum(v.bit_count() for v in g)//2, "sha256":digest(g)}
    return info, stage, integer, centers


def audit(root):
    pinned = prepare(root)
    expected = json.loads((HERE/"data"/"normal-form.json").read_text())
    source_differences = []
    for seed in (1912,1923,2206,2312,2343):
        sc,u,grid = surviving(pinned,seed)
        for width in ((15,16) if seed==1923 else (16,)):
            key = f"{seed}-w{width}"
            info, stage, integer, centers = rebuild(sc,u,grid,width)
            require(info == expected[key], f"regenerated partition or graph differs for {key}")
            if seed == 1923:
                source_differences.extend((width,*x) for x in edge_difference(stage,integer,centers))
            print(key, info["bins"], info["inside"], info["stagec"]["edges"],
                  info["integer"]["edges"], flush=True)
    with (HERE/"data"/"1923-edge-differences.tsv").open(newline="") as handle:
        records = csv.reader(handle,delimiter="\t")
        next(records)
        require([list(map(str,row)) for row in source_differences]==list(records),
                "seed 1923 edge differences changed")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cwt",type=Path)
    audit(parser.parse_args().cwt.resolve())
