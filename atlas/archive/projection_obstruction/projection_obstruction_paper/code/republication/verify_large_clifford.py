"""Verify the Brev scale-up's counts, evidence bindings, and structural arithmetic."""

from hashlib import sha256
from itertools import combinations
import json
import math
from pathlib import Path
import sys

CODE_ROOT = Path(__file__).resolve().parent
EVIDENCE_ROOT = CODE_ROOT.parents[1] / "docs" / "republication_evidence"
sys.path.insert(0, str(CODE_ROOT))
from aer_gap_statistics import analyse
from clifford_graph_local import LABELS, NOISE, SIZES, cone, incident, outcome_distribution, product_minimax, star_signal


ROUNDED_PRIMARY = [(.06621,.73569),(.06162,.70328),(.06376,.59059),
                   (.06448,.32579),(.06576,.06757),(.06360,0.)]
ROUNDED_PRECISION = [(.002456,.003652),(.002293,.015700)]


def load(name):
    return json.loads((EVIDENCE_ROOT/name).read_text(encoding="utf-8"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_counts(prefix, shots, expected):
    raw = load(prefix+"_counts.json")
    report = load(prefix+"_intervals.json")
    actual = [(c["qubits"],tuple(c["noise"]),c["schedule"],c["offset"]) for c in raw["conditions"]]
    require(raw["shots_per_circuit"] == shots and actual == expected,"Count design")
    seeds = set()
    for case in raw["conditions"]:
        require(tuple(case["counts"]) == LABELS and tuple(case["seed_by_setting"]) == LABELS,"Measurement settings")
        seeds.update(case["seed_by_setting"].values())
        for label,counts in case["counts"].items():
            width = 5 if label == "star" else 2
            require(sum(counts.values()) == shots and all(
                len(key) == width and set(key) <= {"0","1"} and type(n) is int and n > 0
                for key,n in counts.items()),"Raw counts")
    require(len(seeds) == len(expected)*len(LABELS),"Distinct seeds")
    replay = analyse(raw)
    for row,case in zip(replay["conditions"],raw["conditions"],strict=True):
        row.update(qubits=case["qubits"],schedule=case["schedule"])
    require(report == replay,"Confidence replay")
    return report


def support(n, vertices):
    odd = set()
    for v in vertices:
        odd.symmetric_difference_update({b if a==v else a for a,b,_ in incident(n,v)})
    return set(vertices) | odd


def verify_geometry(receipt):
    for n, row in zip(SIZES,receipt["exposures"],strict=True):
        require(row["qubits"] == n and row["edges"] == 2*n,"Full graph sizes")
        expected = {str(k):n-6 if k==10 else 1 for k in (4,7,9,10,11,13,16)}
        require(row["row_exposure_histogram"] == expected,"Exact row exposure census")
        require(row["matching_exposure_histogram"] == {"10":n},"Matching exposure count")
        require(support(n,(0,1)) == {0,1,n//2,n//2+4},"Constructive weight-four witness")
    for n in (26,28,40):
        require(min(len(support(n,a)) for k in (1,2,3)
                    for a in combinations(range(n),k)) == 4,"Small graph support control")

    for n in SIZES:
        for noise in NOISE:
            for schedule,k in (("row",16),("matching",10)):
                s = star_signal(noise,k)
                for label in LABELS:
                    require(cone(n,label,schedule)[0] <= 8,"Local cone bound")
                    p = outcome_distribution(n,label,schedule,noise)
                    ideal = ([(1+s*(-1)**(i.bit_count()%2))/32 for i in range(32)]
                             if label == "star" else [.25]*4)
                    require(max(abs(x-y) for x,y in zip(p,ideal,strict=True)) < 1e-14,
                            "Exact local outcome formula")
    require(all(math.isclose(a,star_signal(NOISE[-1],k),abs_tol=1e-15)
                for a,k in zip(receipt["strongest_noise_star"],(16,10),strict=True)),"Star strengths")
    for noise,root in zip(NOISE,receipt["balanced_product_minimax"],strict=True):
        require(math.isclose(root,product_minimax(star_signal(noise,10)),abs_tol=1e-15),
                "Minimax replay")
        disk_max = root**5 if root <= 1/math.sqrt(2) else root**4*math.sqrt(1-root**2)
        require(abs(root+disk_max-star_signal(noise,10)) < 1e-14,"Minimax equation residual")


def main():
    receipt = load("large_clifford_brev.json")
    require(receipt["host"] == "brev-7mwgam9ne" and receipt["worker_processes"] == 32,"Brev runtime")
    names = {
        "aer_clifford_graph_sweep.py","clifford_graph_local.py","aer_gap_statistics.py",
        "large_clifford_counts.json","large_clifford_intervals.json","large_clifford_precision_counts.json",
        "large_clifford_precision_intervals.json","large_clifford_resolution.json",
    }
    require(set(receipt["sha256"]) == names,"Evidence index")
    for name,expected in receipt["sha256"].items():
        target = (CODE_ROOT/name) if name.endswith(".py") else (EVIDENCE_ROOT/name)
        require(sha256(target.read_bytes()).hexdigest() == expected,f"Digest of {name}")
    checks = receipt["checks"]
    require(checks["full_eight_qubit_original_rzz_probability_tables"] == 60 and checks["max_cone_qubits"] == 8,
            "Simulation controls")
    require(all(0 <= v < 1e-12 for k,v in checks.items() if k.endswith("_disagreement")),"Probability controls")

    primary = verify_counts("large_clifford",1<<16,[(n,p,"row",0) for n in SIZES for p in NOISE])
    require(primary["bounded_means"] == 378,"Joint confidence budget")
    for i,(noise,(edge,product)) in enumerate(zip(NOISE,ROUNDED_PRIMARY,strict=True)):
        rows = [c for c in primary["conditions"] if tuple(c["noise"]) == noise]
        require(len(rows) == 3 and all(c["resolved_gap"] is (i<5) for c in rows),"Gap resolution")
        require(max(c["edge_defect_upper"] for c in rows) <= edge and
                min(c["product_error_lower"] for c in rows) >= product,"Manuscript's primary bounds")
    precision = verify_counts("large_clifford_precision",1<<25,
                              [(SIZES[-1],NOISE[-1],s,0) for s in ("row","matching")])
    require(precision["bounded_means"] == 42,"Precision confidence budget")
    for c,(edge,product) in zip(precision["conditions"],ROUNDED_PRECISION,strict=True):
        require(c["resolved_gap"] and c["edge_defect_upper"] <= edge and c["product_error_lower"] >= product,
                "Manuscript's precision bounds")
    power = load("large_clifford_resolution.json")["budgets"]
    expected_shell = [(s,1<<k) for s in ("row","matching") for k in (16,18,20,22,24,25)]
    require([(r["schedule"],r["shots_per_circuit"]) for r in power] == expected_shell,"Resolution design")
    require(all(r["trials"] == 4096 and 0 <= r["resolved"] <= 4096 for r in power),"Resolution counts")
    require(power[3]["resolved"] == 0 and power[9]["resolved"] == 4096,"Reported schedule comparison")
    verify_geometry(receipt)
    print("PASS: 180 Aer and 20 precision count tables, confidence replay, million-site schedules, four-site witness")


if __name__ == "__main__":
    main()
