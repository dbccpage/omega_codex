"""Row-orthogonality separators and six-colour searches on closed phase bins."""

from functools import cache
from itertools import combinations

import numpy as np


def row_intervals(bins, table):
    """Enclose the real and imaginary parts of all 15 unnormalized row products."""
    bins = np.asarray(bins)
    if bins.ndim != 2 or bins.shape[1] != 5 or bins.dtype.kind not in "iu":
        raise ValueError("expected five integer phase coordinates per bin")
    if np.any(bins % 2 == 0) or np.any(bins < -384) or np.any(bins > 384):
        raise ValueError("expected finest-grid midpoints")
    phases = np.column_stack((np.zeros(len(bins), dtype=np.int64), bins))
    rows, cols = np.array(list(combinations(range(6), 2))).T
    center = phases[:, rows] - phases[:, cols]
    # Each free phase can move one grid unit. The first phase is fixed.
    width = np.where(rows == 0, 1, 2)
    low = high = table[center % 192]
    for shift in (-2, -1, 1, 2):
        values = table[(center + np.clip(shift, -width, width)) % 192]
        low = np.minimum(low, values)
        high = np.maximum(high, values)
    # All interior sine and cosine extrema are themselves grid points.
    return (low - 1).reshape(-1, 30), (high + 1).reshape(-1, 30)


def row_margin(colors, intervals, weights):
    if (len(weights) != 30 or any(type(v) is not int or abs(v) > 100000 for v in weights)):
        raise ValueError("invalid integer row functional")
    positive = np.maximum(weights, 0)
    negative = np.minimum(weights, 0)
    total = 0
    for color in colors:
        lower, upper = intervals(color)
        total += int((lower @ positive + upper @ negative).min())
    return total


def pair_rows(state, rc):
    """Construct necessary edges from the two Stage C bounds, before any clique search."""
    cover = state["cover"]
    args, _ = rc.NC.model_stage_c_args(state["ball"], state["model"])
    sc = rc.NC.stagec
    from flint import arb
    radius = rc.NC.C.Z.upper(cover["bin_radius"] / (2 * arb.pi()))
    opnorm = sc.opnorm_bound(args["P"])
    exponentials = sc.cis_centre(args["P"])

    def pack(matrix):
        return [int.from_bytes(row.tobytes(), "little")
                for row in np.packbits(matrix, axis=1, bitorder="little")]

    @cache
    def build(a, b):
        left = cover["bin_indices"][a]
        right = cover["bin_indices"][b]
        n = len(left)
        if not n or not len(right):
            return [0] * n, [0] * len(right)
        centers = np.asarray(left + right, dtype=np.int64) / sc.DEN
        radii = np.full(len(centers), radius)
        orth, _ = sc.edges(centers, radii)
        i, j = np.nonzero(orth[:n, n:])
        possible = np.zeros((n, len(right)), dtype=bool)
        # Every candidate edge is evaluated. Batching limits temporary matrix sizes.
        for start in range(0, len(i), 12000):
            a_ids, b_ids = i[start:start + 12000], j[start:start + 12000] + n
            trial = np.zeros_like(orth)
            trial[a_ids, b_ids] = trial[b_ids, a_ids] = True
            accepted, _ = sc.joint_filter(
                centers, radii, trial, np.zeros_like(trial), args["P"], args["rcol"],
                opnorm, exponentials, args["rF"], args["T"], args["rH"], args["nN"],
            )
            possible[a_ids, b_ids - n] = accepted[a_ids, b_ids]
        return pack(possible), pack(possible.T)
    return build


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def supported_bins(colors, bins, pairs):
    """Return sound domains for localization, or None after proving no transversal."""
    if len(colors) != 6 or len(set(colors)) != 6:
        raise ValueError("a pattern needs six distinct colours")
    neighbors = {}
    for a, b in combinations(sorted(colors), 2):
        neighbors[a, b], neighbors[b, a] = pairs(a, b)
    masks = {a: (1 << len(bins[a])) - 1 for a in colors}
    while True:
        kept = {
            a: sum(1 << i for i in indices(masks[a])
                   if all(neighbors[a, b][i] & masks[b] for b in colors if a != b))
            for a in colors
        }
        if not all(kept.values()):
            return None
        if masks == kept:
            break
        masks = kept

    def has_transversal(domains):
        if len(domains) == 1:
            return bool(next(iter(domains.values())))
        a = min(domains, key=lambda c: domains[c].bit_count())
        for i in indices(domains[a]):
            narrowed = {b: m & neighbors[a, b][i] for b, m in domains.items() if b != a}
            if all(narrowed.values()) and has_transversal(narrowed):
                return True
        return False

    if not has_transversal(masks):
        return None
    # Keep all arc-consistent bins. The first transversal is only a search witness.
    return [[bins[a][i] for i in indices(masks[a])] for a in colors]
