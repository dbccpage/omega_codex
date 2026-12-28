"""Compare Theorems 5.1 and 5.5 on transverse-field Ising paths and rings."""

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, factorial
import os
from pathlib import Path
import platform
import resource
import time

import numpy as np


def twice_hamiltonian(n, edges):
    """Return 2H for H = sum ZZ + (1/2) sum X, in the Z basis."""
    indices = np.arange(2**n, dtype=np.int64)
    bits = 1 << np.arange(n - 1, -1, -1)
    z = 1 - 2 * ((indices[:, None] & bits) != 0).astype(np.int64)
    h = np.diag(2 * sum(z[:, a] * z[:, b] for a, b in edges))
    for bit in bits:
        h[indices, indices ^ bit] = 1
    return h


def split(state, n, sites):
    axes = (*sites, *(i for i in range(n) if i not in sites))
    return state.reshape((2,) * n).transpose(axes).reshape(2**len(sites), -1)


def reduced_numerators(powers, n, sites):
    blocks = [split(state, n, sites) for state in powers]
    return [
        sum((-1)**k * comb(j, k) * (blocks[k] @ blocks[j-k].T) for k in range(j+1))
        for j in range(4)
    ]


def residual_coefficients(n, edge, powers, norm_sq):
    """Return integer numerators, positive denominators and the complex jet."""
    pair = reduced_numerators(powers, n, edge)
    left = reduced_numerators(powers, n, (edge[0],))
    right = reduced_numerators(powers, n, (edge[1],))
    nums, dens = [], []
    for j in range(1, 4):
        product = sum(comb(j, k) * np.kron(left[k], right[j-k]) for k in range(j+1))
        nums.append(norm_sq * pair[j] - product)
        dens.append(2**j * factorial(j) * norm_sq**2)
    coeffs = np.stack([1j**j * m / d for j, (m, d) in enumerate(zip(nums, dens), 1)])
    return nums, dens, coeffs


def witness_coefficients(nums, dens, plus):
    if plus:
        y_over_i = np.array([[0, -1], [1, 0]])
        z = np.diag([1, -1])
        twice_over_i = np.kron(y_over_i, z) + np.kron(z, y_over_i)
    else:
        # The sign witness for the |00><11| entry of the cubic jet.
        twice_over_i = np.zeros((4, 4), dtype=np.int64)
        twice_over_i[0, 3] = -2 * np.sign(nums[2][0, 3])
        twice_over_i[3, 0] = -twice_over_i[0, 3]
    contractions = [int(np.trace(twice_over_i @ m)) for m in nums]
    if contractions[1] or not np.array_equal(twice_over_i, -twice_over_i.T):
        raise ValueError("witness parity or Hermiticity check failed")
    return [Fraction(-contractions[0], 2 * dens[0]), Fraction(0),
            Fraction(contractions[2], 2 * dens[2])]


def guaranteed_horizon(witness, remainder, rate_fraction):
    """Exact continuous horizon from a monotone polynomial majorant."""
    a1, a2, a3 = witness
    if not a1:
        if a2 or a3 <= 0 or rate_fraction:
            raise ValueError("expected a positive cubic witness at zero rate")
        return a3 / remainder, None
    grid = 10**6
    lo, hi = 0, grid
    while hi - lo > 1:
        mid = (lo + hi) // 2
        t = Fraction(mid, grid)
        if a1 * (1-rate_fraction) - abs(a2)*t - abs(a3)*t*t - remainder*t**3 > 0:
            lo = mid
        else:
            hi = mid
    return Fraction(lo, grid), Fraction(hi, grid)


def trace_norm(matrix):
    return np.abs(np.linalg.eigvalsh(matrix)).sum(axis=-1)


def numerical_bracket(coeffs, remainder, target, scale_order, horizon):
    def positive(t):
        scaled = sum(m * t**(j-scale_order) for j, m in enumerate(coeffs, 1)
                     if np.any(m))
        return trace_norm(scaled) > remainder * t**(4-scale_order) + target

    lo, hi = float(horizon) * 0.99, float(horizon) * 1.1
    if not positive(lo) or positive(hi):
        raise ValueError("failed to bracket the numerical crossing")
    for _ in range(48):
        mid = (lo + hi) / 2
        if positive(mid):
            lo = mid
        else:
            hi = mid
    return [lo, hi]


def run_case(name, n, edges, selected, plus, writer):
    twice_h = twice_hamiltonian(n, edges)
    g = Fraction(1, 2) + max(sum(i in e for e in edges) for i in range(n))
    remainder = 160*g**4
    initial = np.ones(2**n, dtype=np.int64) if plus else np.eye(1, 2**n, dtype=np.int64)[0]
    norm_sq = int(initial @ initial)
    powers = [initial]
    for _ in range(3):
        powers.append(twice_h @ powers[-1])

    # Independent full evolution. One dense diagonalization serves all edges.
    eigenvalues, eigenvectors = np.linalg.eigh(twice_h / 2)
    times = np.arange(481) * (0.00025 if plus else 0.0000025)
    states = (np.exp(-1j * times[:, None] * eigenvalues)
              * (eigenvectors.T @ initial / np.sqrt(norm_sq))) @ eigenvectors.T
    cases = []
    max_violation = 0.0
    for edge in selected:
        nums, dens, coeffs = residual_coefficients(n, edge, powers, norm_sq)
        witness = witness_coefficients(nums, dens, plus)
        if witness[0] != (2 if plus else 0) or abs(trace_norm(coeffs[0]) - float(witness[0])) > 1e-12:
            raise ValueError("initial rate does not agree with the exact witness")
        q, _ = guaranteed_horizon(witness, remainder, Fraction(0))
        half, _ = guaranteed_horizon(witness, remainder, Fraction(1, 2)) if plus else (None, None)
        time_powers = times[:, None] ** np.arange(1, 4)
        cubic_matrix = trace_norm(np.einsum("tj,jab->tab", time_powers, coeffs))
        lower_3 = cubic_matrix - float(remainder) * times**4
        lower_1 = float(witness[0])*times - float(24*g*g)*times**2
        direct = []
        for state in states:
            a, b = (split(state, n, (i,)) for i in edge)
            pair = split(state, n, edge)
            direct.append(trace_norm(pair @ pair.conj().T - np.kron(a @ a.conj().T, b @ b.conj().T)))
        direct = np.array(direct)
        max_violation = max(max_violation, float(np.max(np.abs(direct-cubic_matrix) - float(remainder)*times**4)),
                            float(np.max(lower_1 - direct)))
        edge_label = f"{edge[0]}-{edge[1]}"
        writer.writerows((name, edge_label, *map(float, values))
                         for values in zip(times, lower_1, lower_3, direct, cubic_matrix))
        cases.append({
            "edge": edge_label,
            "witness_polynomial": [str(v) for v in witness],
            "initial_rate": str(witness[0]),
            "original_positive_horizon": str(witness[0]/(24*g*g)),
            "certified_positive_horizon": str(q),
            "positive_crossing_numerical_bracket": numerical_bracket(
                coeffs, float(remainder), 0, 1 if plus else 3, q),
            "original_half_rate_horizon": str(witness[0]/(48*g*g)),
            "certified_half_rate_horizon": str(half) if plus else None,
            "half_rate_crossing_numerical_bracket": numerical_bracket(
                coeffs, float(remainder), float(witness[0]/2), 1, half) if plus else None,
            "at_tau_0.05": [float(series[200]) for series in (lower_1, lower_3,direct)] if plus else None,
            "jet_integer_numerators": [m.tolist() for m in nums],
            "jet_denominators": dens,
        })
    if max_violation > 1e-12:
        raise ValueError(f"finite reference disagreement: {max_violation}")
    return {"model": name, "qubits": n, "initial": "plus" if plus else "zero",
            "interaction_edges": edges, "g": str(g), "max_grid_violation": max_violation, "edges": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    output.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    cpu_start = time.process_time()
    cases = []
    curve = output / "ising_cubic_grid.csv"
    with curve.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["model", "edge", "tau", "lower_original", "lower_cubic",
                         "reference_trace_norm", "cubic_jet_norm"])
        for n in (2, 4, 8):
            path = [(i, i+1) for i in range(n-1)]
            selected = [(0, 1)] if n == 2 else [(0, 1), (n//2-1, n//2)]
            cases.append(run_case(f"P{n}_plus", n, path, selected, True, writer))
            if n != 2:
                ring = [*path, (0, n-1)]
                cases.append(run_case(f"C{n}_plus", n, ring, [(0, 1)], True, writer))
                if n == 8:
                    cases.append(run_case("C8_zero", n, ring, [(0, 1)], False, writer))
    report = {
        "host": platform.node(),
        "system": platform.system(),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "logical_cpus_available": len(os.sched_getaffinity(0)),
        "process_cpu_seconds": time.process_time()-cpu_start,
        "calculation_wall_seconds": time.perf_counter()-start,
        "peak_process_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "grid_sha256": sha256(curve.read_bytes()).hexdigest(),
        "rows": sum(len(case["edges"]) for case in cases) * 481,
        "cases": cases,
    }
    filename = output / "ising_cubic_brev.json"
    filename.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for case in cases:
        for edge in case["edges"]:
            print(case["model"], edge["edge"], edge["witness_polynomial"],
                  edge["certified_positive_horizon"], edge["positive_crossing_numerical_bracket"],
                  edge["certified_half_rate_horizon"], edge["at_tau_0.05"])
    print(f'{report["rows"]} rows on {report["host"]} in {report["calculation_wall_seconds"]:.3f} s')


if __name__ == "__main__":
    main()
