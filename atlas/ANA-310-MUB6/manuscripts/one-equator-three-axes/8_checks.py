"""Review checks for One equator, three axes. Run with Python 3.11+, SymPy and SciPy."""
import argparse
import hashlib
import json
import math
import re
from fractions import Fraction
from pathlib import Path

from scipy.stats import binom
from sympy import Rational, simplify, sqrt

HERE = Path(__file__).resolve().parent
JOBS = "published boundary center minimum maximum isolated fixed-pair regular pairs circles".split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def compare_profile(a, b, c, floor):
    require(simplify(2 * (a + b + c) - 1) == 0, "Outcome probabilities must sum to one")
    require(simplify(2 * (a*a + b*b + c*c) - floor) == 0, "Incorrect collision probability")


def agreement():
    # From the printed probabilities in Appendix A, independently of the certificate code.
    a = (21 + sqrt(6) + 6*sqrt(2) - 3*sqrt(3)) / 120
    b = (21 + sqrt(6) - 6*sqrt(2) + 3*sqrt(3)) / 120
    c = (9 - sqrt(6)) / 60
    isolated = (24 - sqrt(6)) / 120
    compare_profile(a, b, c, isolated)
    center = (861 - 38*sqrt(3)) / 4554
    for score, floor in [((88 + 3*sqrt(6))/100, isolated), ((1163 + 38*sqrt(3))/1265, center)]:
        require(simplify((8 - 5*score)/18 - floor) == 0, "Incorrect wall-to-floor conversion")
    # A state which returns a definite outcome in one basis is flat in the other two.
    require((1 + 2*Rational(1,6))/3 == Rational(4,9), "Incorrect upper endpoint")
    return a, b, c, isolated


def partition(rows):
    require(rows["tested_unordered_pairs"] == math.comb(rows["boxes"], 2) == 73536,
            "Incomplete pair enumeration")
    require((rows["quadratic"], rows["physical_trace_cubed"]) == (624, 192)
            and rows["quadratic"] + rows["physical_trace_cubed"] == rows["candidate_edges"] == 816
            and rows["uncovered_candidate_edges"] == 0, "Incomplete case partition")


def cubic_bound(upper):
    require(0 <= Fraction(upper) < Fraction(1, 8), "Cubic bound must be strictly below 1/8")


def inspect_runs():
    log = (HERE / "evidence/full-replay.txt").read_text()
    outer = json.loads(log[log.rindex("\n{") + 1:])
    require(outer["status"] == "PASS" and outer["payload_files_verified"] == 28,
            "Incomplete full receipt")
    require(re.findall(r"^PASS ([-a-z]+)$", log, re.M) == JOBS, "Missing job exit")
    jobs = {r["job"]: r for r in outer["jobs"]}
    require(list(jobs) == JOBS, "Unexpected job list")
    old = jobs["center"]["proof"]
    new = json.loads((HERE / "evidence/center-integer.json").read_bytes())
    require(new["status"] == "PASS" and new["integer_only_conditioning"]
            and not old["integer_only_conditioning"], "Expected two distinct conditioning modes")
    require(new["manifest_sha256"] == old["manifest_sha256"] and new["verified_inputs"] == 18,
            "Different center inputs")
    require(new["attaining_projective_rays"] == old["attaining_projective_rays"] == 36,
            "Center equality count")
    require(new["checks"]["conditioning"]["product_mode"] == "int64", "Integer mode missing")
    require(new["checks"]["bridge"] == old["checks"]["bridge"], "Center correction differs")
    correction = Fraction(new["checks"]["bridge"]["reduced_gram_correction_upper"])
    require(correction < Fraction(282, 10**10) < Fraction(1, 512), "Positivity margin lost")
    partition(jobs["pairs"]["coverage"])
    require(Fraction(jobs["pairs"]["max_quadratic_residual"]) < 1, "Quadratic rank bound")
    cubic_bound(jobs["pairs"]["max_cubic_upper"])
    require(jobs["regular"]["distinct_ray_circles"] == 8, "Circle count")
    require("96 circle traces checked" in log, "Missing phase checks")
    return outer


def sampling(isolated):
    # Model: independent, identically prepared pairs; independent uniform setting per pair.
    n = 10000
    p0 = 1 / 6
    p1 = 0.17079113398914561
    cutoff = int(binom.isf(.05, n, p0)) + 1
    size = binom.sf(cutoff-1, n, p0)
    require(cutoff == 1729 and size <= .05 < binom.sf(cutoff-2, n, p0), "Test size/cutoff")
    power = binom.sf(cutoff-1, n, p1)
    isolated_power = binom.sf(cutoff-1, n, float(isolated))
    require(.2914 < power < .2915, "Power at the weakest floor")
    require(.9608 < isolated_power < .9610, "Power at the isolated floor")
    return (f"reject at {cutoff} matches, size {size:.6f}, "
            f"power {power:.6f} at the weakest floor and {isolated_power:.6f} at the isolated floor")


def check_graph(graph, root):
    visited = set()
    jobs = set(JOBS)
    # The case graph is stored in dependency order.
    for claim in graph["claims"]:
        require(claim["id"] not in visited and set(claim["depends_on"]) <= visited,
                f"Duplicate, forward or cyclic dependency at {claim['id']}")
        require(set(claim["jobs"]) <= jobs and claim["tag"] in {"witnessed","derived","supplied"},
                f"Invalid evidence at {claim['id']}")
        if root:
            tex = (root / "One_equator_three_axes_sources" / claim["source"]).read_text()
            require(claim["anchor"] in tex, f"Source anchor missing at {claim['id']}")
        visited.add(claim["id"])


def source_check(graph, root):
    for name, expected in graph["source"]["sha256"].items():
        require(digest(root / name) == expected, f"Source digest mismatch for {name}")
    sources = root / "One_equator_three_axes_sources"
    cited = set()
    printed_claims = set()
    for file in sources.glob("*.tex"):
        tex = file.read_text()
        for keys in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
            cited.update(keys.split(","))
        printed_claims.update(re.findall(
            r"\\begin\{(?:theorem|corollary|proposition|lemma)\}(?:\[[^\]]*\])?(\\label\{[^}]+\})", tex))
    numbered = [c["anchor"] for c in graph["claims"] if c["id"] != "CLASS"]
    require(len(numbered) == len(printed_claims) == 14 and set(numbered) == printed_claims,
            "Graph must cover each printed result once")
    items = re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", (sources / "manuscript.bbl").read_text())
    require(len(items) == len(set(items)) == 28 and set(items) == cited, "Bibliography mapping")


def controls(a, b, c, floor):
    def rejected(check, *args):
        try:
            check(*args)
        except ValueError:
            return
        raise AssertionError(f"Negative control accepted by {check.__name__}")

    # Preserve normalization while perturbing the claimed witness profile.
    rejected(compare_profile, a + Rational(1,120), b - Rational(1,120), c, floor)
    rejected(cubic_bound, Fraction(1,8))
    rejected(partition, dict(boxes=384, tested_unordered_pairs=73536, candidate_edges=816,
                             quadratic=624, physical_trace_cubed=191, uncovered_candidate_edges=1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, help="directory containing the December PDF and TeX sources")
    parser.add_argument("--selftest", action="store_true", help="also run three rejection controls")
    args = parser.parse_args()
    graph = json.loads((HERE / "2_dag.json").read_bytes())
    for path, expected in graph["receipts"].items():
        require(digest(HERE / path) == expected, f"Saved evidence changed: {path}")
    check_graph(graph, args.paper)
    if args.paper:
        source_check(graph, args.paper)
    inspect_runs()
    profile = agreement()
    print("Verified the claim graph, receipt arithmetic, probability profile and both wall conversions.")
    print("10,000-pair comparison:", sampling(profile[-1]))
    if args.selftest:
        controls(*profile)
        print("Rejected the altered profile, missing pair and non-strict cubic threshold.")


if __name__ == "__main__":
    main()
