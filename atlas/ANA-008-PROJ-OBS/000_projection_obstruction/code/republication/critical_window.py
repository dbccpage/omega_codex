"""Exact rational entropy and trace-norm enclosures at quartic cancellation."""

import argparse
from fractions import Fraction as Q
import json
from math import factorial


MAX_ORDER = 16
GRID = 4096
ROOT_LO = Q(1414213562373095048801688724209698, 10**33)
ROOT_HI = ROOT_LO + Q(1, 10**33)


def critical_coefficients(order=MAX_ORDER):
    # The real part of the concurrence numerator has coefficients in Q(sqrt(2)).
    # Its imaginary part has rational coefficients. Store the two basis components.
    real_rational = [Q(0)] * (order + 1)
    real_root = [Q(0)] * (order + 1)
    imaginary = [Q(0)] * (order + 1)
    for j in range(order // 2 + 1):
        if j:
            weight = Q((-1)**(j+1)*2**(2*j), factorial(2*j))
            real_rational[2*j] = weight * Q(3, 4) * (1-3**(j-1))
            real_root[2*j] = -weight * 3**(j-1)
        if 2*j+1 <= order:
            weight = Q((-1)**j*2**(2*j+1), factorial(2*j+1))
            imaginary[2*j+1] = weight * (Q(3, 4)-Q(5, 4)*3**j)
    coefficients = {}
    for degree in range(2, order+1, 2):
        rational = sum(
            real_rational[k]*real_rational[degree-k]
            + 2*real_root[k]*real_root[degree-k]
            + imaginary[k]*imaginary[degree-k]
            for k in range(degree+1)
        ) / 8
        root = sum(real_rational[k]*real_root[degree-k] for k in range(degree+1)) / 4
        coefficients[degree] = rational, root
    return coefficients


def bound(index, order, coefficients):
    t = Q(index, GRID)
    higher_terms = sum(
        max(abs(a+b*ROOT_LO), abs(a+b*ROOT_HI)) * t**(degree-2)
        for degree, (a, b) in coefficients.items() if 4 <= degree <= order
    )
    # The even Taylor remainder uses (4 sqrt(3))^(order+2) t^(order+2)/(order+2)!.
    remainder = Q(48**((order+2)//2), factorial(order+2)) * t**order
    return 8*(higher_terms + remainder)


def trace_norm_window(coefficients):
    horizon = Q(1, 8)
    entropy_error_coefficient = Q(7112, 10**6)
    trace_error_coefficient = Q(1512, 10**5)
    if bound(GRID//8, MAX_ORDER, coefficients) > 8*entropy_error_coefficient*horizon**4:
        raise ValueError("Failed to enclose the sixth-order entropy correction")
    x = 8*entropy_error_coefficient*horizon**4
    if not 0 <= x < 1:
        raise ValueError("Square-root argument outside the certified interval")
    if 4*entropy_error_coefficient/(2-x) + entropy_error_coefficient*horizon >= trace_error_coefficient:
        raise ValueError("Failed to enclose the fifth-order trace-norm correction")
    return {
        "time": str(horizon),
        "entropy_sixth_order_error_coefficient": str(entropy_error_coefficient),
        "trace_norm_fifth_order_error_coefficient": str(trace_error_coefficient),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace-norm", action="store_true")
    args = parser.parse_args()
    if not ROOT_LO**2 < 2 < ROOT_HI**2:
        raise ValueError("sqrt(2) enclosure failed")
    coefficients = critical_coefficients()
    expected = {2:(Q(1,8), Q(0)), 4:(Q(0), Q(0)), 6:(Q(7,10), -Q(1,2))}
    if any(coefficients[degree] != value for degree, value in expected.items()):
        raise ValueError("Exact critical coefficient check failed")
    if args.trace_norm:
        print(json.dumps(trace_norm_window(coefficients), indent=2))
        return
    rows = []
    for order in range(2, MAX_ORDER+1, 2):
        lo, hi = 0, 2*GRID
        while hi-lo > 1:
            mid = (lo+hi)//2
            if bound(mid, order, coefficients) <= Q(1,100):
                lo = mid
            else:
                hi = mid
        certified, next_bound = bound(lo, order, coefficients), bound(hi, order, coefficients)
        if not certified <= Q(1,100) < next_bound:
            raise ValueError("Failed to bracket the sufficient-window threshold")
        rows.append({"order":order, "certified_grid_index":lo, "time":str(Q(lo,GRID)),
                     "relative_error_bound":float(certified)})
    print(json.dumps({"status":"pass", "basis":["1","sqrt(2)"], "grid_denominator":GRID,
                      "coefficients":{j:[str(a),str(b)] for j,(a,b) in coefficients.items()},
                      "windows":rows},indent=2))


if __name__ == "__main__":
    main()
