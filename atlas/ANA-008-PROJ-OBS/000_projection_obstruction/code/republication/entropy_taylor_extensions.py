"""Exact checks for the cosine window and the cut-entropy moment expansion."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from critical_window import ROOT_LO, ROOT_HI, critical_coefficients


def require(condition, label):
    if not condition:
        raise ValueError(label)


def cancellation_certificate():
    order = 20
    require(ROOT_LO**2 < 2 < ROOT_HI**2, "sqrt(2) enclosure")
    coefficients = critical_coefficients(order)
    expected = {2: (Q(1, 8), Q(0)), 4: (Q(0), Q(0)), 6: (Q(7, 10), -Q(1, 2)),
                8: (-Q(911, 840), Q(23, 30))}
    require(all(coefficients[k] == value for k, value in expected.items()), "Cancellation coefficients")
    bounds = {k: sorted((a + b*ROOT_LO, a + b*ROOT_HI)) for k, (a, b) in coefficients.items()}
    # The sum of absolute cosine weights is at most 9/16, and every
    # frequency is at most 4 sqrt(3). Both remainders use the order-22 derivative.
    derivative_bound = Q(9, 16) * 48**((order+2)//2)
    horizon = Q(2659, 4096)
    monotonicity = 4*bounds[6][1] + sum((k-2)*max(Q(0), hi)*horizon**(k-6)
                                      for k, (_, hi) in bounds.items() if k >= 8)
    monotonicity += derivative_bound * horizon**(order-4) * (
        Q(1, factorial(order+1)) + Q(2, factorial(order+2)))
    require(monotonicity < -Q(265, 10000), "Normalized error decreases on the interval")

    endpoints = []
    for grid, outward in [(2658, (-Q("0.009995"), -Q("0.009990"))),
                          (2659, (-Q("0.010010"), -Q("0.010005")))]:
        t = Q(grid, 4096)
        tail = 8*derivative_bound*t**order / factorial(order+2)
        lo = 8*sum(lo*t**(k-2) for k, (lo, _) in bounds.items() if k > 2) - tail
        hi = 8*sum(hi*t**(k-2) for k, (_, hi) in bounds.items() if k > 2) + tail
        require(outward[0] <= lo <= hi <= outward[1], "Rounded endpoint relative error")
        require((-Q(1,100) < lo <= hi < 0) if grid == 2658 else hi < -Q(1,100),
                "1% threshold bracket")
        endpoints.append({"grid_index_over_4096": grid, "relative_error_interval": [str(lo), str(hi)]})
    return {
        "order": order,
        "sqrt2_interval": [str(ROOT_LO), str(ROOT_HI)],
        "coefficients_in_basis_1_sqrt2": {k: [str(a), str(b)] for k, (a, b) in coefficients.items()},
        "upper_bound_on_normalized_derivative_divided_by_tau_cubed": str(monotonicity),
        "monotonicity_horizon": str(horizon),
        "continuous_one_percent_horizon": str(Q(2658,4096)),
        "endpoints": endpoints,
    }


def graph_histogram(neighbors, size):
    # A spin difference is -2, 0, or 2. Their multiplicities among
    # the four ordered sign pairs are 1, 2, and 1.
    differences = ((-2, 1), (0, 2), (2, 1))
    left_neighbors = [tuple(a for a, right in enumerate(neighbors) if b in right) for b in range(size)]
    histogram = Counter()
    for left in product((-2, 0, 2), repeat=size):
        left_weight = prod(2 if value == 0 else 1 for value in left)
        row = Counter({0: 1})
        for connected in left_neighbors:
            coefficient = sum(left[a] for a in connected)
            next_row = Counter()
            for value, count in row.items():
                for difference, weight in differences:
                    next_row[value + coefficient*difference] += count*weight
            row = next_row
        for value, count in row.items():
            histogram[value] += count*left_weight
    require(sum(histogram.values()) == 4**(2*size), "Ordered sign-pair count")
    require(all(histogram[w] == histogram[-w] for w in histogram), "Symmetric phase differences")
    return histogram


def moment(histogram, degree):
    return Q(sum(count * value**degree for value, count in histogram.items()), sum(histogram.values()))


def coefficient(histogram, degree):
    return (-1)**(degree//2+1)*moment(histogram, degree)/factorial(degree)


def cut_certificate():
    rows = []
    histograms = []
    for offsets, expected_fourth, expected_sixth in [((0,1,2), -900, Q(93728,5)),
                                                    ((0,1,3), -852, Q(86368,5))]:
        size = 6
        neighbors = [{(a+offset)%size for offset in offsets} for a in range(size)]
        edges = sum(len(row) for row in neighbors)
        wedges = sum(comb(len(row), 2) for row in neighbors)
        wedges += sum(comb(sum(b in row for row in neighbors), 2) for b in range(size))
        cycles = sum(comb(len(a & b), 2) for a, b in combinations(neighbors, 2))
        histogram = graph_histogram(neighbors, size)
        coeffs = {degree: coefficient(histogram, degree) for degree in (2, 4, 6)}
        require(coeffs[2] == 2*edges == 36 and coeffs[4] == expected_fourth, "Cut coefficients")
        require(coeffs[4] == -(Q(8,3)*edges+4*comb(edges,2)+4*wedges+16*cycles), "Four-cycle term")
        require(coeffs[6] == expected_sixth, "Sixth-order coefficient")
        rows.append({"right_side_offsets": offsets, "edges": edges, "wedges": wedges, "four_cycles": cycles,
                     "coefficients": {k: str(v) for k, v in coeffs.items()},
                     "phase_difference_histogram": dict(sorted(histogram.items()))})
        histograms.append(histogram)

    first, second = histograms
    order = 20
    t = Q(1, 8)
    difference = {k: coefficient(second, k)-coefficient(first, k) for k in range(2, order+1, 2)}
    require(difference[2] == 0 and difference[4] == 48, "Matched cuts")
    tail_coeff = (moment(first, order+2)+moment(second, order+2))/factorial(order+2)
    lower = difference[4] + sum(min(Q(0), difference[k])*t**(k-4) for k in range(6, order+1, 2))
    lower -= tail_coeff * t**(order-2)
    require(lower >= 24, "Continuous separation of the cuts")
    midpoint = sum(v*t**k for k, v in difference.items())
    tail = tail_coeff * t**(order+2)
    require(Q("0.0072923") < midpoint-tail <= midpoint+tail < Q("0.0072936"),
            "Matched-cut separation at the endpoint")
    return {"cases": rows, "difference_order": order, "continuous_difference_horizon": str(t),
            "lower_bound_on_difference_divided_by_theta_fourth": str(lower),
            "difference_interval_at_horizon": [str(midpoint-tail), str(midpoint+tail)]}


if __name__ == "__main__":
    print(json.dumps({"status": "pass", "cancellation": cancellation_certificate(),
                      "cut_entropy": cut_certificate()}, indent=2))
