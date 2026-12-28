"""Simultaneous confidence bounds from Pauli counts for the graph-state gap."""

import argparse
import json
import math
from pathlib import Path


def expectation(counts, bits, shots):
    if sum(counts.values()) != shots:
        raise ValueError("invalid count total")
    mask = sum(1 << bit for bit in bits)
    return sum(n * (-1)**((int(value, 2) & mask).bit_count() % 2)
               for value, n in counts.items()) / shots


def analyse(raw, alpha=.05):
    axes = "XYZ"
    shots = raw["shots_per_circuit"]
    # 9 pair, 6 one-site, 1 star, and 5 star-factor means per condition.
    means = 21 * len(raw["conditions"])
    radius = math.sqrt(2 * math.log(2*means/alpha) / shots)
    results = []
    for case in raw["conditions"]:
        counts = case["counts"]
        left = {a: expectation(counts[a+"X"], [0], shots) for a in axes}
        right = {b: expectation(counts["X"+b], [1], shots) for b in axes}
        covariance = {}
        covariance_bounds = []
        for a in axes:
            for b in axes:
                pair = a+b
                cov = expectation(counts[pair], [0, 1], shots)-left[a]*right[b]
                covariance[pair] = cov
                covariance_bounds.append(abs(cov)+radius*(1+abs(left[a])+abs(right[b]))+radius**2)
        edge_upper = min(2, math.sqrt(sum(v*v for v in covariance_bounds)))
        star_counts = counts["star"]
        star = expectation(star_counts, range(5), shots)
        star_lower = max(0, abs(star)-radius)
        factors = [expectation(star_counts, [i], shots) for i in range(5)]
        magnitude_upper = [min(1, abs(x)+radius) for x in factors]
        # For a site-product state, r is the largest error over the five one-site
        # observables and their product. Then |star| <= r+prod(r+|factors|).
        lo, hi = 0., 2.
        for _ in range(52):
            mid = (lo+hi)/2
            if mid+math.prod(mid+x for x in magnitude_upper) < star_lower:
                lo = mid
            else:
                hi = mid
        results.append({
            "noise": case["noise"], "offset": case["offset"], "star_estimate": star,
            "star_interval": [max(-1, star-radius), min(1, star+radius)],
            "edge_covariance_estimates": covariance,
            "edge_defect_upper": edge_upper, "product_error_lower": lo,
            "resolved_gap": edge_upper < lo,
            "strong_gap": edge_upper <= .10 and lo >= .65,
        })
    return {"confidence": 1-alpha, "bounded_means": means, "uniform_pauli_radius": radius,
            "conditions": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=Path)
    args = parser.parse_args()
    raw = json.loads(args.counts.read_text(encoding="utf-8"))
    print(json.dumps(analyse(raw), indent=2))


if __name__ == "__main__":
    main()
