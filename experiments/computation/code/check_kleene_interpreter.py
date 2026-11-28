"""Replay the computational interpretation against the pinned core sources and the Rust controls."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HOST = ROOT.parents[1]
LEAN = "code/KleeneInterpreter.lean"
RUST = "code/kleene_interpreter.rs"
MODULES = ["Computation.Rewriting", "WitnessedDifference.DiagonalFlip", "Computation.DiagonalHalting",
           "Computation.KleeneDeciders", "Computation.KleeneArithmetic"]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def core_cache(root=ROOT):
    host = root.parents[1]
    version = subprocess.check_output(["lean", "--version"], encoding="utf8", cwd=host).strip()
    graph = json.loads((root / "computation_dag.json").read_bytes())
    revision = graph["guide"]["repository_revision"]
    files = {}
    for name in MODULES:
        path = "lean4/" + name.replace(".", "/") + ".lean"
        raw = subprocess.check_output(["git", "show", revision + ":" + path], cwd=host)
        files[name] = raw
    key = digest(version.encode() + b"".join(digest(data).encode() for data in files.values()))
    cache = Path(tempfile.gettempdir()) / "omega-computation-core" / key
    cache.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(cache))
    for name, raw in files.items():
        prefix = cache.joinpath(*name.split("."))
        prefix.parent.mkdir(parents=True, exist_ok=True)
        source, obj = prefix.with_suffix(".lean"), prefix.with_suffix(".olean")
        seal = prefix.with_suffix(".sha256")
        if obj.exists() and source.is_file() and source.read_bytes() == raw and seal.is_file():
            if digest(obj.read_bytes()) == seal.read_text(encoding="ascii"):
                continue
        source.write_bytes(raw)
        with tempfile.TemporaryDirectory(dir=cache) as work:
            build = Path(work) / "module.olean"
            subprocess.run(["lean", "--root", str(cache), "-o", str(build), str(source)], cwd=host, env=env, check=True)
            build.replace(obj)
        seal.write_text(digest(obj.read_bytes()), encoding="ascii")
    return cache, version, {name: digest(raw) for name, raw in files.items()}


def check_lean(code):
    cache, _, _ = core_cache()
    result = subprocess.run(["lean", "--stdin"], cwd=HOST, env=dict(os.environ, LEAN_PATH=str(cache)),
                            input=code, encoding="utf8", capture_output=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    return result.stdout

NOTE = "derivations/kleene_interpreter.md"
RECORD = "derivations/kleene_interpreter_evidence.json"
TESTS = ["constructors_and_nonzero_search_start", "depth_and_total_calls_price_different_resources",
         "numerical_pairs_cover_square_boundaries"]
LEAN_GRID = """
open OmegaCodex.Computation.KleeneDeciders
open ComputationReview.KleeneInterpreter
#eval show IO Unit from do
  for p in [:96] do
    for x in [:9] do
      let input := pair p x
      for h in [:5] do
        let value := match interpret h input with
          | some v => toString v
          | none => "-"
        IO.println s!"{p},{x},{h},{value}"
"""
RUST_GRID = """
#[path = SOURCE]
mod machine;
fn main() {
    for p in 0..96 {
        for x in 0..9 {
            let input = machine::pair(p,x).unwrap();
            for h in 0..5 {
                match machine::interpret(input, h, 31) {
                    Ok(value) => println!("{p},{x},{h},{value}"),
                    Err(machine::Limit::Height) => println!("{p},{x},{h},-"),
                    limit => panic!("{limit:?}"),
                }
            }
        }
    }
}
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def replay():
    from check_stack_projection import rust_controls
    _, lean_version, modules = core_cache()
    local = (ROOT / LEAN).read_text(encoding="utf8")
    names = ["ComputationReview.KleeneInterpreter." + n for n in re.findall(r"^theorem (\w+)", local, re.M)]
    queries = "\n".join("#print axioms " + n for n in names)
    lines = check_lean(local + "\n" + queries + "\n" + LEAN_GRID).splitlines()
    axioms = {}
    for name in names:
        start = "'" + name + "' depends on axioms: ["
        reports = [l[len(start):-1].split(", ") for l in lines if l.startswith(start) and l.endswith("]")]
        require(len(reports) == 1, name)
        axioms[name] = reports[0]
    lean_rows = [l for l in lines if re.fullmatch(r"\d+,\d+,\d+,(?:\d+|-)", l)]
    rust_controls(RUST, TESTS)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "runner.rs"
        binary = Path(work) / ("runner.exe" if os.name == "nt" else "runner")
        path.write_text(RUST_GRID.replace("SOURCE", json.dumps((ROOT / RUST).as_posix(), ensure_ascii=False)), encoding="utf8")
        subprocess.run(["rustc", "--edition=2021", "--cap-lints", "allow", str(path), "-o", str(binary)], check=True)
        rust_rows = subprocess.check_output([str(binary)], encoding="utf8").splitlines()
    keys = [f"{p},{x},{h}" for p in range(96) for x in range(9) for h in range(5)]
    require([l.rsplit(",", 1)[0] for l in lean_rows] == keys, "Lean grid coverage")
    require(lean_rows == rust_rows, "Lean and Rust disagree on a paired input, height or value")
    cutoffs = sum(l.endswith(",-") for l in lean_rows)
    return {"lean_version": lean_version, "host_module_sha256": modules, "theorem_axioms": axioms,
            "rust_version": subprocess.check_output(["rustc", "--version"], encoding="utf8").strip(),
            "rust_tests": TESTS, "paired_input_grid": {"program_inclusive": [0, 95], "argument_inclusive": [0, 8],
            "height_inclusive": [0, 4], "rust_max_calls": 31, "observations": len(keys),
            "returned": len(keys)-cutoffs, "height_cutoffs": cutoffs,
            "sha256_csv_lf": digest(("\n".join(lean_rows)+"\n").encode("ascii"))}}


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(graph["kleene_interpreter_evidence"] == RECORD and record["authority_effect"] == "None", RECORD)
    by_id = {r["id"]: r for r in sources}
    modules = {r["source_id"]: r for l in (root / "derivations/external_package_imports.jsonl").read_bytes().splitlines()
               if (r := json.loads(l))}
    require(set(record["local_sha256"]) == {LEAN, RUST, "code/check_kleene_interpreter.py"}, "local file coverage")
    for path, expected in record["local_sha256"].items():
        require(digest((root / path).read_bytes()) == expected, path)
    seen = set()
    for item in record["readings"]:
        row = by_id[item["source_id"]]
        raw = Path(row["location"]).read_bytes()
        lines = raw.decode("utf-8-sig").splitlines()
        require(row["path"] == item["path"] and row["id"] not in seen and
                digest(raw) == row["sha256"] == item["sha256"], row["path"])
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == [[1, len(lines)]]
                and 1 <= item["line"] <= len(lines) and item["anchor"] in lines[item["line"]-1]
                and item["finding"] and item["credit"], row["id"])
        if row["id"] in modules:
            require(all(item[k] == modules[row["id"]][k] for k in ("module","imports","in_solution_closure")), row["id"])
        seen.add(row["id"])
    require(seen == {r["id"] for r in sources if NOTE in r["review_notes"]}, "review coverage")
    linked = {n["id"] for n in graph["nodes"] if "kleene_interpreter" in n.get("supplemental_evidence", {})}
    require(linked == set(record["node_refs"]), "node coverage")
    for node in graph["nodes"]:
        if node["id"] in linked:
            item = node["supplemental_evidence"]["kleene_interpreter"]
            require(item["review_note"] == NOTE and item["receipt"] == RECORD and item["authority_effect"] == "None"
                    and item["source_refs"] and set(item["source_refs"]).issubset(seen) and item["scope"], node["id"])
    native = record["native"]
    require(set(native["host_module_sha256"]) == set(MODULES) and record["host_revision"] == graph["guide"]["repository_revision"], "host")
    for name, expected in native["host_module_sha256"].items():
        path = "lean4/" + name.replace(".", "/") + ".lean"
        raw = subprocess.check_output(["git", "show", record["host_revision"] + ":" + path], cwd=root.parents[1])
        require(digest(raw) == expected, path)
    require(record["external_revision"] == json.loads((root / graph["external_complexity_evidence"]).read_bytes())["revision"], "external revision")
    local = (root / LEAN).read_text(encoding="utf8")
    require(re.findall(r"^import ([\w.]+)$", local, re.M) == [MODULES[-1]], "direct import")
    require(set(native["theorem_axioms"]) == {"ComputationReview.KleeneInterpreter." + n
            for n in re.findall(r"^theorem (\w+)", local, re.M)} and native["rust_tests"] == TESTS, "native coverage")
    check = native["paired_input_grid"]
    require(check["observations"] == 4320 == check["returned"] + check["height_cutoffs"], "grid dimensions")
    return record


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(l) for l in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    record = validate(ROOT, graph, sources)
    if args.replay:
        require(replay() == record["native"], "native replay differs from the receipt")
    print("Kleene interpreter evidence verified" + (" with Lean and Rust replay" if args.replay else ""))
