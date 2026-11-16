"""Check receipt custody, replay the rational window, and check reported scalars."""

import base64
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


CODE_ROOT = Path(__file__).resolve().parent
PACKAGE_ROOT = CODE_ROOT.parents[1]
EVIDENCE_ROOT = PACKAGE_ROOT / "docs" / "republication_evidence"
RUST_ROOT = PACKAGE_ROOT / "code" / "rust"


def digest(data):
    return sha256(data).hexdigest()


def load(name):
    return json.loads((EVIDENCE_ROOT / name).read_text(encoding="utf-8"))


def normalized(data):
    return data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def require(condition, label):
    if not condition:
        raise ValueError(label)


def main():
    original = {}
    for name, envelope in load("original_taylor_bytes.json").items():
        raw = base64.b64decode(envelope["original_bytes_base64"], validate=True)
        local = (EVIDENCE_ROOT / name).read_bytes()
        require(digest(raw) == envelope["original_sha256"], f"Raw Taylor bytes {name}")
        require(normalized(raw) == local and digest(local) == envelope["normalized_sha256"], f"Normalized Taylor copy {name}")
        original[name] = raw

    brev = load("brev_crossings.json")
    require(brev["status"] == "pass" and brev["host"] == "brev-7mwgam9ne" and brev["digits"] == 65, "Brev status")
    require(brev["source_sha256"] == digest((CODE_ROOT / "check_crossings.py").read_bytes()), "Brev source digest")
    require(brev["sweep_sha256"] == digest(original["entropy_sweep.csv"]), "Brev input digest")
    with (EVIDENCE_ROOT / "entropy_sweep.csv").open(newline="") as stream:
        sweep = list(csv.DictReader(stream))
    require(len(sweep) == len(brev["cases"]) == 24, "Taylor case count")
    for row, case in zip(sweep, brev["cases"]):
        require(float(case["delta"]) == float(row["relative_detuning"]), "Detuning identity")
        require(case["before_index"]+1 == case["after_index"] == int(row["first_grid_index_2"]), "Threshold bracket")
        lo, hi = map(Decimal, case["relative_errors"])
        require(lo <= Decimal(".01") < hi, "Threshold signs")

    replay = json.loads(subprocess.check_output([sys.executable,"-I",str(CODE_ROOT/"critical_window.py")]))
    require(replay == load("critical_window.json") and Q(replay["windows"][-1]["time"]) == Q(2559,4096), "Exact Taylor replay")
    trace_window = json.loads(subprocess.check_output([sys.executable, "-I", str(CODE_ROOT/"critical_window.py"), "--trace-norm"]))
    require(trace_window == load("trace_norm_window.json"), "Exact trace-norm replay")
    require(Q(trace_window["time"]) == Q(1, 8), "Trace-norm horizon")
    require(Q(trace_window["trace_norm_fifth_order_error_coefficient"]) == Q(1512, 10**5), "Trace-norm fifth-order bound")
    trace = load("trace_norm_terms.json")
    require(trace["source_sha256"] == digest((CODE_ROOT/"trace_norm_terms.py").read_bytes()), "Trace-norm source digest")
    require(trace["nodes"] == list(range(1, 10)), "Trace-norm interpolation nodes")
    require([Q(case["detuning"]) for case in trace["cases"]] == [Q(-1), Q(-1,16), Q(0), Q(1,16)], "Trace-norm cases")
    with localcontext() as context:
        context.prec = 48
        for case in trace["cases"]:
            delta = Q(case["detuning"])
            c3 = delta*(2+delta)/3
            trials = case["trials"]
            require([trial["step_power"] for trial in trials] == [8,12,16], "Trace-norm scale refinement")
            for trial in trials:
                require(len(trial["sample_trace_norms"]) == 9, "Trace-norm sample count")
            coefficients = list(map(Decimal, trials[-1]["coefficients_tau_1_to_5"]))
            expected = (Decimal(1)/2, Decimal(1)/8, Decimal(c3.numerator)/c3.denominator)
            require(len(coefficients) == 5, "Trace-norm coefficient count")
            require(all(abs(a-b) < Decimal("1e-20") for a,b in zip(coefficients,expected)), "Trace-norm leading coefficients")
            if delta == 0:
                require(abs(coefficients[3]) < Decimal("1e-20"), "Canceled quartic trace-norm term")
                require(abs(coefficients[4]-(Decimal(7)/5-Decimal(2).sqrt())) < Decimal("1e-19"), "Fifth-order trace-norm coefficient")

    graph = load("graph_state_timing_receipt.json")
    require(graph["status"] == "pass", "Graph program result")
    require(graph["source_sha256"] == digest((RUST_ROOT/"graph_state_timing.rs").read_bytes()), "Graph source digest")
    require(graph["csv_sha256"] == digest((EVIDENCE_ROOT/"graph_state_timing.csv").read_bytes()), "Graph CSV digest")
    with (EVIDENCE_ROOT/"graph_state_timing.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    direct = [r for r in rows if r["method"] == "direct" and r["graph"] != "triangle_control"]
    require(sum(int(r["edges"]) for r in direct) == graph["direct_edge_cases"] == 560, "Edge checks")
    require(sum(int(r["sites"]) for r in direct) == graph["direct_star_cases"] == 308, "Star checks")
    require(max(float(r["max_edge_disagreement"]) for r in direct) < 3.34e-16, "Edge differences")
    require(max(float(r["max_stabilizer_disagreement"]) for r in direct) < 5.57e-14, "Star differences")
    control = next(r for r in rows if r["graph"] == "triangle_control")
    require(abs(float(control["max_edge_defect"])-1) < 1e-12, "Triangle control")

    # Rational sufficient bounds from sin(x) <= x and cos(x) >= 1-x^2/2.
    sine = Q(1, 25)
    x = sine**7
    star = (1-sine**2/2)**8
    r = Q(4, 5)
    require(x+x*x/2 < Q(1639,10**13), "K8,8 edge bound")
    require(star >= Q(9936,10000), "K8,8 star bound")
    require(r+(r+sine**8)*r**8 < star, "K8,8 product-observer bound")
    subprocess.run([sys.executable, "-I", "-B", str(CODE_ROOT / "verify_ising_cubic.py")], check=True)
    subprocess.run([sys.executable, "-I", "-B", str(CODE_ROOT / "verify_aer_graph_gap.py")], check=True)
    subprocess.run([sys.executable, "-I", "-B", str(CODE_ROOT / "verify_large_clifford.py")], check=True)
    entropy = json.loads(subprocess.check_output(
        [sys.executable, "-I", "-B", str(CODE_ROOT / "entropy_taylor_extensions.py")]))
    require(entropy == load("entropy_taylor_extensions.json"), "Cosine and cut-entropy certificates")
    print("PASS: sharper 1% entropy window, four-cycle coefficients, and matched-cut separation")
    signed_cut = json.loads(subprocess.check_output(
        [sys.executable, "-I", "-B", str(PACKAGE_ROOT / "code/signed_cut_purity.py")]))
    require(signed_cut == load("signed_cut_receipt.json"), "Signed cut-purity certificate")
    print("PASS: exact square and hexagon coefficients, purities and gauge controls")
    print("PASS: Taylor custody, 24 Brev brackets, exact entropy and trace-norm windows, trace-norm coefficient checks, graph checks, K8,8 inequalities")


if __name__ == "__main__":
    main()
