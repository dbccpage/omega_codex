"""Check custody and the exact witness certificates of the Brev Ising sweep."""

from collections import Counter
import csv
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isclose
from pathlib import Path

CODE_ROOT = Path(__file__).resolve().parent
EVIDENCE_ROOT = CODE_ROOT.parents[1] / "docs" / "republication_evidence"
PLUS_WITNESS_TWICE_OVER_I = (
    (0, -1, -1, 0), (1, 0, 0, 1), (1, 0, 0, 1), (0, -1, -1, 0),
)
CERTIFICATES = {
    ("P2_plus", "0-1"): (Q(-8, 3), "0.134071", "0.106190"),
    ("P4_plus", "0-1"): (Q(-14, 3), "0.068151", "0.054040"),
    ("P4_plus", "1-2"): (Q(-20, 3), "0.068045", "0.053935"),
    ("C4_plus", "0-1"): (Q(-20, 3), "0.068045", "0.053935"),
    ("P8_plus", "0-1"): (Q(-14, 3), "0.068151", "0.054040"),
    ("P8_plus", "3-4"): (Q(-20, 3), "0.068045", "0.053935"),
    ("C8_plus", "0-1"): (Q(-20, 3), "0.068045", "0.053935"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    receipt = json.loads((EVIDENCE_ROOT / "ising_cubic_brev.json").read_text(encoding="utf-8"))
    require(receipt["host"] == "brev-7mwgam9ne", "Brev host")
    grid = EVIDENCE_ROOT / "ising_cubic_grid.csv"
    for path, key in [(CODE_ROOT / "ising_cubic.py", "source_sha256"), (grid, "grid_sha256")]:
        require(sha256(path.read_bytes()).hexdigest() == receipt[key], f"Digest of {path.name}")

    expected = {}
    for model in receipt["cases"]:
        n = model["qubits"]
        interaction = model["interaction_edges"]
        g = Q(1, 2) + max(sum(i in edge for edge in interaction) for i in range(n))
        require(g == Q(model["g"]) == (Q(3, 2) if n == 2 else Q(5, 2)), "Full incident norm")
        for edge in model["edges"]:
            key = model["model"], edge["edge"]
            require(key not in expected, "Duplicate edge receipt")
            jet = [[[Q(entry, d) for entry in row] for row in matrix]
                   for matrix, d in zip(edge["jet_integer_numerators"], edge["jet_denominators"], strict=True)]
            a1, a2, a3 = map(Q, edge["witness_polynomial"])
            require(Q(edge["original_positive_horizon"]) == a1/(24*g*g), "Original positive horizon")
            if model["initial"] == "zero":
                require(key == ("C8_zero", "0-1") and not any(x for m in jet[:2] for row in m for x in row), "Zero-rate jet")
                require((a1, a2, a3) == (0, 0, Q(2, 3)) and 2*abs(jet[2][0][3]) == a3, "Zero-rate witness")
                require(Q(edge["certified_positive_horizon"]) == a3/(160*g**4) == Q(1, 9375), "Zero-rate open interval")
            else:
                b, horizon, half = CERTIFICATES[key]
                contractions = [sum(PLUS_WITNESS_TWICE_OVER_I[i][j] * m[j][i]
                                    for i in range(4) for j in range(4))/2 for m in jet]
                require((a1, a2, a3) == (-contractions[0], contractions[1], contractions[2]) == (2, 0, b),
                        "Exact witness contraction")
                tau, tau_half = Q(horizon), Q(half)
                require(Q(edge["certified_positive_horizon"]) == tau and Q(edge["certified_half_rate_horizon"]) == tau_half,
                        "Recorded certificate endpoints")
                require(2 + b*tau*tau - 160*g**4*tau**3 > 0, "Positive endpoint margin")
                require(1 + b*tau_half*tau_half - 160*g**4*tau_half**3 > 0, "Half-rate endpoint margin")
                if n > 2:
                    require(75*tau >= Q("5.10") and 150*tau_half >= Q("8.09"), "Certified improvement factors")
            expected[key] = float(g), float(a1), edge["at_tau_0.05"]

    require(set(expected) == set(CERTIFICATES) | {("C8_zero", "0-1")}, "Sweep scope")
    nrows = Counter()
    with grid.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            key = row["model"], row["edge"]
            g, rate, sample = expected[key]
            tau, l1, l3, defect, jet_norm = (float(row[name]) for name in
                ("tau", "lower_original", "lower_cubic", "reference_trace_norm", "cubic_jet_norm"))
            remainder = 160*g**4*tau**4
            require(isclose(l1, rate*tau-24*g*g*tau*tau, abs_tol=1e-13), "First-order grid bound")
            require(isclose(l3, jet_norm-remainder, abs_tol=1e-13), "Cubic grid bound")
            require(abs(defect-jet_norm) <= remainder + 1e-12 and defect + 1e-12 >= l1, "Reference grid comparison")
            if sample is not None and tau == .05:
                require([l1, l3, defect] == sample, "Recorded comparison at tau=0.05")
            nrows[key] += 1
    require(nrows == Counter({key: 481 for key in expected}) and sum(nrows.values()) == receipt["rows"] == 3848,
            "Reference grid coverage")
    t = Q(1, 20)
    require(2*t - Q(20, 3)*t**3 - 6250*t**4 > Q("0.0601"), "Eight-qubit ring witness at tau=0.05")
    print("PASS: Brev digests, exact witness contractions and interval margins, 3,848 grid comparisons")


if __name__ == "__main__":
    main()
