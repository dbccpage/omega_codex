"""Replay reach and tableau examples against the inventoried Lean and pinned Rust sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_package import ROOT, lean, require

RECORD = "derivations/reach_witness_evidence.json"
NOTE = "derivations/reach_witnesses.md"
LEAN = "code/ReachWitness.lean"
RUST = "code/reach_witness.rs"
TESTS = ["shortening_witnesses_replay", "unary_index_minimum", "shared_branch_versus_independent_choices"]
# The final module supplies the comparison with deletion of zeroes.
MODULES = ["LocalTableau", "Rewriting", "ReachCertificate", "CheckSearchCost",
           "PolyTimeClasses", "CertificateVerifier", "ErasingReach"]
FILES = [LEAN, RUST, "code/check_reach_witnesses.py", "code/check_lean_package.py"]
PREFIX = "ComputationReview.ReachWitness."
NAMES = ["bounded_moves", "quadratic_certificate", "suffix_acceptance", "reach_iff_short_witness",
         "late_rule_shortens", "minimum_unary_witness", "late_instance_bits", "composition_token_boundary",
         "run_prefix", "tableau_iff_finite_word", "shared_choice_obstruction"]

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def reviewed_sources(rows):
    return {r["path"]: {"source_id": r["id"], "sha256": r["sha256"],
                         "spans": r["reach_witness_reading"]["spans"],
                         "scope": r["reach_witness_reading"]["scope"]}
            for r in rows if "reach_witness_reading" in r}

def lean_modules(rows):
    by_path = {r["path"]: r for r in rows}
    sources = {}
    prior = set()
    for name in MODULES:
        path = "lean4/Computation/" + name + ".lean"
        row = by_path[path]
        raw = Path(row["location"]).read_bytes()
        imports = re.findall(r"^import (\S+)", raw.decode("utf-8-sig"), re.M)
        require(digest(raw) == row["sha256"] and set(imports) <= prior, path)
        sources[name] = (raw, {"sha256": row["sha256"], "source_id": row["id"], "imports": imports})
        prior.add("Computation." + name)
    return sources

def theorem_reports(sources, version, host):
    # Reuse the exact pinned module set already checked in this worktree's investigation.
    key = digest((version + "\\n" + " ".join(binding["sha256"] for _, binding in sources.values())).encode())[:16]
    work = Path(tempfile.gettempdir()) / ("omega-reach-witness-" + key)
    src, lib = work / "src", work / "lib"
    for directory in (src, lib):
        (directory / "Computation").mkdir(parents=True, exist_ok=True)
    for name, (raw, _) in sources.items():
        path = src / "Computation" / (name + ".lean")
        obj = lib / "Computation" / (name + ".olean")
        stamp = obj.with_suffix(".sha256")
        if path.is_file() and path.read_bytes() == raw and obj.is_file() and stamp.is_file() and digest(obj.read_bytes()) == stamp.read_text():
            continue
        path.write_bytes(raw)
        subprocess.run(["lean", "-R", str(src), "-o", str(obj), str(path)], check=True,
                       cwd=host, env=dict(os.environ, LEAN_PATH=str(lib)))
        stamp.write_text(digest(obj.read_bytes()))
    code = (ROOT / LEAN).read_text(encoding="utf8")
    require(re.findall(r"^theorem (\w+)", code, re.M) == NAMES and re.findall(r"^import (\S+)", code, re.M) ==
            ["Computation.CertificateVerifier","Computation.LocalTableau"], LEAN)
    output = lean(code + "\n" + "\n".join("#print axioms " + PREFIX + n for n in NAMES), host, lib)
    reports = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        require(m is not None, line)
        reports[m[1]] = m[2].split(", ") if m[2] else []
    require(list(reports) == [PREFIX + n for n in NAMES] and all(set(a) <= {"propext","Quot.sound"}
            for a in reports.values()), "declaration or dependency mismatch")
    return reports

def rust_test(repo, revision, directory):
    modules = ("own_language", "check_search_cost", "certificate_verifier", "succession/local_tableau")
    sources = {}
    crate = []
    for module in modules:
        path = "code/rust/src/spine/" + module + ".rs"
        raw = subprocess.check_output(["git", "-C", str(repo), "show", revision + ":" + path])
        name = module.split("/")[-1]
        (directory / (name + ".rs")).write_bytes(raw)
        sources[path] = hashlib.sha256(raw).hexdigest()
        crate.append("pub mod " + name + ";")
    (directory / "lib.rs").write_text("\n".join(crate), encoding="utf8")
    lib = directory / "libomega_reach.rlib"
    binary = directory / ("checks.exe" if os.name == "nt" else "checks")
    subprocess.run(["rustc","--edition=2021","--crate-name","omega_reach","--crate-type","lib",
                    str(directory / "lib.rs"), "-o", str(lib)], check=True)
    subprocess.run(["rustc","--edition=2021","--test",str(ROOT / RUST),"--extern",
                    "omega_reach=" + str(lib), "-o", str(binary)], check=True)
    out = subprocess.check_output([str(binary),"--nocapture","--test-threads=1"], encoding="utf8")
    require("3 passed; 0 failed" in out and all(t in out for t in TESTS), out)
    n = re.search(r"reachable triples (\d+)",out)
    require(n is not None, out)
    return sources, int(n[1])

def replay(graph, rows):
    host = ROOT.parents[1]
    version = subprocess.check_output(["lean","--version"], cwd=host, encoding="utf8").strip()
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0"
            and "version 4.33.0" in version, version)
    sources = lean_modules(rows)
    reports = theorem_reports(sources, version, host)
    rev = graph["guide"]["repository_revision"]
    with tempfile.TemporaryDirectory() as temp:
        rust_sources, covered = rust_test(Path(graph["source_root"]), rev, Path(temp))
    require(covered == 17669, "reachable triple census")
    return {"authority_effect":"None", "guide_revision":rev, "review_note":NOTE, "lean_version":version,
            "rust_version":subprocess.check_output(["rustc","--version"],encoding="utf8").strip(),
            "lean_modules":{name: binding for name, (_,binding) in sources.items()},
            "direct_imports":["Computation.CertificateVerifier","Computation.LocalTableau"],
            "host":"Implicit Lean Init prelude. ErasingReach is a separately compiled comparison.",
            "axioms_by_declaration":reports, "rust_sources":rust_sources, "rust_tests":TESTS,
            "finite_inputs":{"shortening_systems":211,"starting_words":31,"reachable_triples":covered,
                             "unary_minimum_pairs":169,"tableau_assignments_per_variant":2048,
                             "shared_xor_models":0,"shared_xnor_models":4},
            "sources":reviewed_sources(rows), "local_sha256":{f:digest((ROOT/f).read_bytes()) for f in FILES}}

def validate(root, graph, rows):
    record = json.loads((root / graph["reach_witness_evidence"]).read_bytes())
    require(record["guide_revision"] == graph["guide"]["repository_revision"] and record["authority_effect"] == "None"
            and record["review_note"] == NOTE and record["sources"] == reviewed_sources(rows), "source bindings")
    for row in rows:
        if "reach_witness_reading" in row:
            for a,b in row["reach_witness_reading"]["spans"]:
                require(any(x <= a <= b <= y for x,y in row["reviewed_ranges"]), row["id"])
    require(record["local_sha256"] == {f:digest((root/f).read_bytes()) for f in FILES}, "replay source changed")
    require(record["lean_modules"] == {n:b for n,(_,b) in lean_modules(rows).items()}, "Lean dependency sources")
    require(set(record["rust_sources"]) == {"code/rust/src/spine/" + m + ".rs" for m in
            ("own_language", "check_search_cost", "certificate_verifier", "succession/local_tableau")}, "Rust inputs")
    linked = {n["id"]: n["supplemental_evidence"]["reach_witness"] for n in graph["nodes"]
              if "reach_witness" in n.get("supplemental_evidence", {})}
    require(set(linked) == {"CMP-007","CMP-008","CMP-013","CMP-014","CMP-015","CMP-016","CMP-022"} and
            all(e["receipt"] == RECORD and e["review_note"] == NOTE and e["authority_effect"] == "None"
                and e["scope"] for e in linked.values()), "node evidence")
    require(record["finite_inputs"] == {"shortening_systems":211, "starting_words":31,
            "reachable_triples":17669, "unary_minimum_pairs":169, "tableau_assignments_per_variant":2048,
            "shared_xor_models":0, "shared_xnor_models":4}, "finite controls")
    for path, value in record["rust_sources"].items():
        raw = subprocess.check_output(["git","-C",graph["source_root"],"show",record["guide_revision"]+":"+path])
        require(digest(raw) == value, path)
    reports = record["axioms_by_declaration"]
    require(set(reports) == {PREFIX+n for n in NAMES} and all(set(a) <= {"propext","Quot.sound"} for a in reports.values())
            and reports[PREFIX+"shared_choice_obstruction"] == [] and record["rust_tests"] == TESTS
            and record["finite_inputs"]["reachable_triples"] == 17669, "evidence coverage")
    return len(reports)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT/"computation_dag.json").read_bytes())
    rows = [json.loads(line) for line in (ROOT/"source_inventory.jsonl").read_bytes().splitlines()]
    actual = replay(graph, rows)
    if args.record:
        (ROOT/RECORD).write_bytes((json.dumps(actual, indent=2, ensure_ascii=False)+"\n").encode())
    else:
        require(actual == json.loads((ROOT/RECORD).read_bytes()), "replay differs from record")
    print("11 Lean declarations, 3 Rust tests, 17669 reachable triples, shared XOR 0 models and XNOR 4")
