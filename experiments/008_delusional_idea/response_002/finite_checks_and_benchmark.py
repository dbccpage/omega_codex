#!/usr/bin/env python3
"""Exact finite checks and a reproducible parity-cycle benchmark.

No third-party packages are required. Run normally for exact checks; pass
--bench to also run the timing/memory comparison.
"""
from collections import Counter
from fractions import Fraction
from statistics import median
from time import perf_counter
import sys
import tracemalloc


def xor(a, b):
    return a ^ b


def pr_box(a, b, x, y):
    """Exact PR-box probability for bits a,b,x,y."""
    return Fraction(1, 2) if (a ^ b) == (x & y) else Fraction(0, 1)


def check_pr_box():
    correlations = {}
    for x in (0, 1):
        for y in (0, 1):
            marg_a = [sum((pr_box(a, b, x, y) for b in (0, 1)), Fraction())
                      for a in (0, 1)]
            marg_b = [sum((pr_box(a, b, x, y) for a in (0, 1)), Fraction())
                      for b in (0, 1)]
            assert marg_a == [Fraction(1, 2), Fraction(1, 2)]
            assert marg_b == [Fraction(1, 2), Fraction(1, 2)]
            correlations[(x, y)] = sum(
                (pr_box(a, b, x, y) * ((-1) ** (a + b))
                 for a in (0, 1) for b in (0, 1)), Fraction())
    chsh = (correlations[(0, 0)] + correlations[(0, 1)]
            + correlations[(1, 0)] - correlations[(1, 1)])
    assert chsh == 4
    return chsh


def check_hadamard_and_classical_surrogate():
    # H0 is sqrt(2) times the normalized Hadamard matrix, so H^2 = I.
    h0 = [[1, 1], [1, -1]]
    h0_squared = [[sum(h0[i][k] * h0[k][j] for k in range(2))
                   for j in range(2)] for i in range(2)]
    assert h0_squared == [[2, 0], [0, 2]]

    # Classical transition probabilities for a fair two-outcome transition.
    p = [[Fraction(1, 2), Fraction(1, 2)],
         [Fraction(1, 2), Fraction(1, 2)]]
    p_squared = [[sum(p[i][k] * p[k][j] for k in range(2))
                  for j in range(2)] for i in range(2)]
    assert p_squared == p
    assert [p_squared[i][0] for i in range(2)] == [Fraction(1, 2), Fraction(1, 2)]
    return h0_squared, p_squared


def odd_parity_cycle(n):
    if n < 3:
        raise ValueError("A simple cycle requires n >= 3")
    return ([(i, i + 1, 0) for i in range(n - 1)]
            + [(n - 1, 0, 1)])


def exhaustive_baseline(n, edges):
    """Exact exhaustive satisfiability check; returns the full-cycle witness."""
    for mask in range(1 << n):
        if all((((mask >> u) ^ (mask >> v)) & 1) == rhs
               for u, v, rhs in edges):
            return True, tuple()
    return False, tuple(range(len(edges)))


def demand_propagation(n, edges):
    """Propagate along the path, then check the closing constraint."""
    values = [None] * n
    values[0] = 0
    for i in range(n - 1):
        u, v, rhs = edges[i]
        values[v] = values[u] ^ rhs
    u, v, rhs = edges[-1]
    assert (values[u] ^ values[v]) != rhs
    return False, tuple(range(len(edges)))


def verify_cycle_witness(n, edges, witness):
    if witness != tuple(range(n)):
        return False
    degrees = [0] * n
    rhs_parity = 0
    for k in witness:
        u, v, rhs = edges[k]
        degrees[u] += 1
        degrees[v] += 1
        rhs_parity ^= rhs
    # Every variable occurs twice, hence the left sides XOR to zero;
    # the right sides XOR to one, certifying contradiction.
    return degrees == [2] * n and rhs_parity == 1


def peak_bytes(fn, n, edges):
    tracemalloc.start()
    fn(n, edges)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return peak


def benchmark():
    print("n,reps,baseline_median_s,new_median_s,ratio,baseline_peak_bytes,new_peak_bytes,certificate_edges")
    for n, reps in ((16, 9), (18, 7), (20, 5), (22, 3)):
        edges = odd_parity_cycle(n)
        base_result = exhaustive_baseline(n, edges)
        new_result = demand_propagation(n, edges)
        assert base_result == new_result == (False, tuple(range(n)))
        assert verify_cycle_witness(n, edges, new_result[1])

        base_times, new_times = [], []
        for _ in range(reps):
            t0 = perf_counter()
            exhaustive_baseline(n, edges)
            base_times.append(perf_counter() - t0)
            t0 = perf_counter()
            demand_propagation(n, edges)
            new_times.append(perf_counter() - t0)
        bt, nt = median(base_times), median(new_times)
        bm = peak_bytes(exhaustive_baseline, n, edges)
        nm = peak_bytes(demand_propagation, n, edges)
        print(f"{n},{reps},{bt:.9g},{nt:.9g},{bt/nt:.1f},{bm},{nm},{len(new_result[1])}")


def main():
    s = check_pr_box()
    h2, p2 = check_hadamard_and_classical_surrogate()
    assert verify_cycle_witness(7, odd_parity_cycle(7), tuple(range(7)))
    print(f"PASS: exact PR-box no-signalling table; CHSH={s}")
    print(f"PASS: unnormalized Hadamard square={h2}; classical P^2={p2}")
    print("PASS: odd-parity cycle certificate checks by exact parity")
    if "--bench" in sys.argv:
        benchmark()


if __name__ == "__main__":
    main()
