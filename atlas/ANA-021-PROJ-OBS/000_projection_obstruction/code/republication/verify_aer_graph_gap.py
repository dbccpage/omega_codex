"""Verify Aer receipt bindings, confidence calculations and size-uniform bounds."""

from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

CODE_ROOT = Path(__file__).resolve().parent
EVIDENCE_ROOT = CODE_ROOT.parents[1] / "docs" / "republication_evidence"
CONFIGS = [
    ([0, 0, 0], .06559, .73477), ([.001, .002, .005], .07127, .70257),
    ([.005, .01, .02], .06546, .58637), ([.015, .03, .05], .06655, .32440),
    ([.04, .08, .10], .06557, .06571), ([.10, .20, .15], .06708, 0),
]


def load(name):
    return json.loads((EVIDENCE_ROOT / name).read_text(encoding="utf-8"))


def require(condition, label):
    if not condition:
        raise ValueError(label)


def main():
    receipt = load("aer_graph_gap_brev.json")
    require(receipt["host"] == "brev-7mwgam9ne", "Brev run host")
    for key, name in (
        ("source_sha256", "aer_graph_gap.py"), ("statistics_sha256", "aer_gap_statistics.py"),
        ("counts_sha256", "aer_graph_gap_counts.json"), ("intervals_sha256", "aer_graph_gap_intervals.json"),
    ):
        target = CODE_ROOT / name if name.endswith(".py") else EVIDENCE_ROOT / name
        require(receipt[key] == sha256(target.read_bytes()).hexdigest(), f"Digest of {name}")

    raw = load("aer_graph_gap_counts.json")
    require(raw["qubits"] == 8 and raw["shots_per_circuit"] == 65536, "Finite-shot design")
    require(raw["pair_sites"] == [0,4] and raw["star_sites"] == [0,4,5,6,7], "Measured supports")
    require([case["seed"] for case in raw["conditions"]] == list(range(952783,952801)), "Seed schedule")
    axes = "XYZ"
    for case in raw["conditions"]:
        counts = case["counts"]
        require(set(counts) == {a+b for a in axes for b in axes} | {"star"}, "Pauli settings")
        for setting, outcomes in counts.items():
            width = 5 if setting == "star" else 2
            require(all(len(key) == width and set(key) <= {"0","1"} and type(n) is int and n > 0
                        for key, n in outcomes.items()), "Raw outcomes")
    require([c["offset"] for c in receipt["ideal"]] == [-.02, 0, .02], "Ideal controls")
    for case in receipt["ideal"]:
        require(abs(case["edge_defect"]-case["predicted_edge_defect"]) < 1e-12, "Ideal defect")
        require(abs(case["star"]-case["predicted_star"]) < 1e-12, "Ideal star")

    calculation = subprocess.check_output([sys.executable, "-I", "-B", str(CODE_ROOT / "aer_gap_statistics.py"),
                                           str(EVIDENCE_ROOT / "aer_graph_gap_counts.json")])
    intervals = load("aer_graph_gap_intervals.json")
    require(intervals == json.loads(calculation), "Confidence replay")
    require(intervals["confidence"] == .95 and intervals["bounded_means"] == 378, "Joint confidence")
    conditions = intervals["conditions"]
    require([(row["noise"], row["offset"]) for row in conditions] ==
            [(noise, offset) for noise, _, _ in CONFIGS for offset in (-.02, 0, .02)], "Condition coverage")
    for i, (_, edge_upper, product_lower) in enumerate(CONFIGS):
        rows = conditions[3*i:3*(i+1)]
        require(max(r["edge_defect_upper"] for r in rows) <= edge_upper, "Paper's rounded edge bound")
        require(min(r["product_error_lower"] for r in rows) >= product_lower, "Paper's rounded product bound")
        require(all(r["resolved_gap"] is (i < 5) for r in rows), "Gap resolution")

    sizes = receipt["clifford_controls"]
    require([c["qubits"] for c in sizes] == [8,128,1000,4096,10000], "Clifford size coverage")
    for case in sizes:
        obs = case["observables"]
        require(case["edges"] == 2*case["qubits"] and case["offset"] == 0, "Clifford graph")
        require(set(obs) == {a+b for a in "IXYZ" for b in "IXYZ" if a+b != "II"} | {"star"}, "Clifford observables")
        require(obs["star"] == 1 and all(v == 0 for k,v in obs.items() if k != "star"), "Clifford control")

    sine = Q(1,25)
    star = (1-sine**2/2)**4
    x = sine**3
    r = Q(3,4)
    require(x+x*x/2 < Q("0.00006401"), "Continuous edge bound on the family")
    require(star >= Q("0.9968") and r+(r+sine**4)*r**4 < star, "Continuous star and product bounds")
    print("PASS: 180 Aer count tables, 378 joint confidence intervals, 15 resolved gaps, 10,000-qubit control, size-uniform rational bounds")


if __name__ == "__main__":
    main()
