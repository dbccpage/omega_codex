"""Exact small-graph checks for the signed cut-purity expansion in §6.6.1."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import json


def phase_histogram(spins, edges):
    """Count phase differences for integer cut weights using 1:2:1 multiplicities."""
    counts = Counter()
    for half_differences in product((-1, 0, 1), repeat=spins):
        phase = 4 * sum(w * half_differences[u] * half_differences[v] for u, v, w in edges)
        counts[phase] += 2 ** half_differences.count(0)
    return counts


def purity_coefficients(counts, through):
    """Return the even Taylor coefficients of purity from degree 0 through degree through."""
    denominator = sum(counts.values())
    return tuple(
        Fraction(
            (-1) ** (degree // 2) * sum(weight * phase**degree for phase, weight in counts.items()),
            denominator * factorial(degree),
        )
        for degree in range(0, through + 1, 2)
    )


def ring_edges(size, negative=()):
    """Return the signed edges of an even ring cut into alternating sites."""
    return tuple((u, (u + 1) % size, -1 if u in negative else 1) for u in range(size))


def ring_purity_at_pi_over_8(size, negative=()):
    """Contract the reduced density matrix of a signed even ring in Gaussian integers."""
    # For fixed signs, every basis energy is congruent modulo four. A
    # common phase cancels in each reduced matrix entry.
    strings = tuple(product((-1, 1), repeat=size // 2))
    edges = ring_edges(size, negative)
    energies = []
    for left in strings:
        row = []
        for right in strings:
            spin = tuple(value for pair in zip(left, right, strict=True) for value in pair)
            row.append(sum(w * spin[u] * spin[v] for u, v, w in edges))
        energies.append(row)
    # i**m; the conjugate convention (-i)**m gives the same squared modulus.
    quarter_turns = ((1, 0), (0, 1), (-1, 0), (0, -1))
    squared_sum = 0
    for row in energies:
        for other_row in energies:
            turns = [quarter_turns[((e - f) // 4) % 4] for e, f in zip(row, other_row, strict=True)]
            real = sum(turn[0] for turn in turns)
            imaginary = sum(turn[1] for turn in turns)
            squared_sum += real**2 + imaginary**2
    return Fraction(squared_sum, 2 ** (2 * size))


def ring_result(size):
    cases = {
        "positive": (),
        "one_negative": (0,),
        "vertex_switched": (0, size - 1),
    }
    results = {}
    for name, negative in cases.items():
        edges = ring_edges(size, negative)
        histogram = phase_histogram(size, edges)
        results[name] = {
            "signed_edges": edges,
            "phase_histogram": sorted(histogram.items()),
            "purity_coefficients_even_degrees": list(map(str, purity_coefficients(histogram, size))),
            "purity_at_pi_over_8": str(ring_purity_at_pi_over_8(size, negative)),
        }
    plus, minus = (Fraction(results[name]["purity_at_pi_over_8"]) for name in ("positive", "one_negative"))
    return {"spins": size, "cases": results, "signed_purity_gap_at_pi_over_8": str(plus - minus)}


def receipt():
    return {
        "schema": "po000.signed-cut-purity.v1",
        "scope": "Exact finite integer moments and independent exact reduced-density-matrix contractions",
        "program_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "cut": "Alternating vertices of each ring",
        "cycles": [ring_result(size) for size in (4, 6)],
    }


if __name__ == "__main__":
    import sys

    current = receipt()
    if "--check" in sys.argv[1:]:
        recorded_path = (
            Path(__file__).resolve().parents[1]
            / "docs"
            / "republication_evidence"
            / "signed_cut_receipt.json"
        )
        recorded = json.loads(recorded_path.read_text(encoding="utf-8"))
        if recorded != json.loads(json.dumps(current)):
            raise SystemExit("FAIL: signed-cut receipt differs from the program output")
        print("PASS: optimized Python reproduces the exact signed-cut receipt")
    else:
        print(json.dumps(current, indent=2))
