"""Replay the institutional transfer audit against a private build of its pinned source closure."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

FORMAL = Path(__file__).resolve().parents[1]
OUTPUT = FORMAL.parents[1]
ROOT = OUTPUT.parents[1]
SOURCE = OUTPUT / "lean4/PartialSender.lean"
DARK = Path("experiments/institutional_dark_age")
PROMOTION = Path("atlas/archive/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/receipts/promotion")
ARCHIVE = Path("atlas/archive/004_cognitive_warfare_and_limits_of_knowing")
INST = ARCHIVE / "030_institutions_that_can_know"
BELL = ARCHIVE / "040_bell_positive_extensions_and_projection_residuals"
DAG = Path("dag/derivations")
CW = DAG / "cw_migration"
CENSUS = {
    "PrimitiveDifference": DAG / "01_pregenesis/lean_receipts/primitive_difference_verification.json",
    "RetentionAndRefusal": DAG / "integration/evidence/lean_receipts/retention_and_refusal_verification.json",
    "Reasoning.ReportDescent": DAG / "12_reasoning/evidence/lean_receipts/reasoning_report_descent_verification.json",
    "Reasoning.ReportClosure": DAG / "12_reasoning/evidence/lean_receipts/reasoning_report_closure_verification.json",
    "SideRecordMinimum": DAG / "09_information/evidence/lean_receipts/side_record_minimum_verification.json",
    "WitnessedDifference.SequentialRetention": DAG / "09_information/evidence/lean_receipts/wdp_sequential_retention_verification.json",
    "CognitiveWarfare.ObserverCompletion": CW / "evidence/lean_receipts/observer_completion_verification.json",
    "CognitiveWarfare.BenchmarkWarrant": CW / "evidence/lean_receipts/benchmark_warrant_verification.json",
    "CognitiveWarfare.Source.InstitutionsCore": CW / "evidence/lean_receipts/institutions_core_verification.json",
    "CognitiveWarfare.Source.MinimumRSI": CW / "evidence/lean_receipts/minimum_rsi_verification.json",
    "CognitiveWarfare.Source.PairwiseGlobalObstruction": CW / "evidence/lean_receipts/pairwise_global_obstruction_verification.json",
    "CognitiveWarfare.Source.AdaptiveQueries": CW / "evidence/lean_receipts/adaptive_queries_verification.json",
    "CognitiveWarfare.Paper003Bell": CW / "evidence/paper003_bell_verification.json",
}
EXPECTED_PIN = "leanprover/lean4:v4.33.0"
EXPECTED_COMMIT = "d8b18978322de05a8f3dba51ef03cf5461676c17"


def demand(check, why):
    if not check:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def rel(path):
    return path.relative_to(ROOT).as_posix()


def checked_hash(path, expected):
    actual = file_hash(path)
    demand(actual == expected, f"{path}: expected {expected}, got {actual}")
    return actual


def lines(path):
    return path.read_text(encoding="utf-8-sig").splitlines()


def theorem_header(text_lines, short):
    pat = re.compile(r"^\s*(?:private\s+)?theorem\s+" + re.escape(short) + r"(?:\s|\(|:|$)")
    starts = [i for i, line in enumerate(text_lines) if pat.search(line)]
    demand(len(starts) == 1, f"{short}: expected a unique declaration, found {starts}")
    start = starts[0]
    chunks = []
    for line in text_lines[start:]:
        chunks.append(line.partition(":=")[0].rstrip())
        if ":=" in line:
            break
    return {"line": start + 1, "source_signature": "\n".join(chunks).strip()}


def parse_axioms(out):
    reports = {}
    for match in re.finditer(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out):
        reports[match[1]] = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
    return reports


def cmd(args, env=None, stdin=None, cwd=ROOT):
    proc = subprocess.run([str(a) for a in args], cwd=cwd, env=env, input=stdin,
                          encoding="utf-8", capture_output=True, timeout=180)
    if proc.returncode:
        raise RuntimeError(f"Command failed {args}\n{proc.stdout}\n{proc.stderr}")
    return (proc.stdout + proc.stderr).strip()


def run_record(args, env, stdin=None):
    out = cmd(args, env, stdin)
    return {"command": [str(a) for a in args], "exit_code": 0, "output": out,
            "input_sha256": digest(stdin.encode()) if stdin else None}


sys.path.insert(0, str(OUTPUT / "python"))
from editions import BASE, accepts, edition_path, failure_kind, git_file, resolve_at
from replay_receipts import execution_context, record_replay


def at_base(path, expected=None, role="file"):
    """Read historical bytes. Only an exact path or a same-digest relocation is usable."""
    found = resolve_at(BASE, path, expected)
    if not accepts(found):
        raise ValueError(f"{failure_kind(found, role)}: {path} at {BASE}")
    return found["data"]


def module_for(source):
    return ".".join(Path(source).relative_to("lean4").with_suffix("").parts)


def pinned_lean(executable):
    demand(executable, "Lean executable unavailable")
    demand(EXPECTED_PIN == (ROOT / "lean-toolchain").read_text().strip(), "Unexpected repository pin")
    # Resolve an elan proxy at the repository pin before changing the compiler's working directory.
    prefix = Path(cmd([executable, "--print-prefix"]))
    compiler = str(prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    version = cmd([compiler, "--version"])
    demand("version 4.33.0," in version and EXPECTED_COMMIT in version, version)
    return compiler, version


def project_imports(data, root):
    """These pinned modules have ordinary one-line imports. Lean resolves core imports itself."""
    result = []
    for line in data.decode("utf-8-sig").splitlines():
        match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+)", line)
        if match:
            for name in match[1].split("--")[0].split():
                path = "lean4/" + name.replace(".", "/") + ".lean"
                if (root / path).is_file():
                    result.append(path)
    return result


def build_library(lean, directory, roots, read_source, mirror=None, root=ROOT):
    """Elaborate the source closure in a new library with no external project objects on LEAN_PATH."""
    src, lib = directory / "src", directory / "lib"
    src.mkdir()
    lib.mkdir()
    env = {**os.environ, "LEAN_PATH": str(lib)}
    artifacts = {}

    def build(path):
        if path in artifacts:
            return
        data = read_source(path)
        source_hash = digest(data)
        if mirror is not None:
            checked_hash(mirror / path, source_hash)
        imports = project_imports(data, root)
        for dependency in imports:
            build(dependency)
        short = Path(path).relative_to("lean4")
        source = src / short
        target = (lib / short).with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        cmd([lean, "-R", ".", "-o", target, short.as_posix()], env, cwd=src)
        artifacts[path] = {"source_sha256": source_hash, "olean_sha256": file_hash(target),
                           "project_imports": imports}

    for path in roots:
        build(path)
    return env, artifacts


def preflight():
    if os.name == "nt":
        process_command = ["powershell.exe", "-NoProfile", "-Command",
                           "Get-Process -Name lake,lean,cargo,rustc,leanc -ErrorAction SilentlyContinue | "
                           "Select-Object ProcessName,Id | ConvertTo-Json -Compress; exit 0"]
        active = cmd(process_command)
    else:
        process_command = ["ps", "-A", "-o", "comm="]
        active = "\n".join(name for name in cmd(process_command).splitlines()
                            if Path(name.strip()).name in {"lake", "lean", "cargo", "rustc", "leanc"})
    demand(not active, "Another local compiler is active. Reuse its result or wait and replay later: " + active)
    return {"process_inventory_command": process_command, "active_compilers": [],
            "checked_existing_results": [
                "Registered source and import manifests listed in formal_canonical.json.",
                "Historical receipts bind the canonical sources. Only their scoped import closure is re-elaborated.",
                "The adapter and correction fixture are checked with those private imports."]}


def proof_info(module_names, decl_names):
    imports = ["import Lean"] + ["import " + mod for mod in sorted(module_names)]
    quoted = ", ".join("`" + n for n in sorted(decl_names))
    return "\n".join(imports) + """
open Lean Elab Command
run_cmd do
  let names : List Name := [""" + quoted + """]
  for name in names do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true) | throwError "missing proof body {name}"
    let body := value.getUsedConstants.map Name.toString
    let typ := info.type.getUsedConstants.map Name.toString
    let axioms := (← collectAxioms name).map Name.toString
    let signature ← liftTermElabM <| Meta.ppExpr info.type
    logInfo (toJson (name.toString, signature.pretty, body, typ, axioms)).compress
"""


def decode_info(out):
    rows = {}
    for ln in out.splitlines():
        if not ln.startswith('["'):
            continue
        n, (signature, (body, (typ, ax))) = json.loads(ln)
        rows[n] = {"kernel_type": signature, "axioms": sorted(ax), "direct_body_constants": sorted(body),
                   "direct_type_constants": sorted(typ)}
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache-repo", type=Path,
                        help="Optional checkout for comparing source bytes. Its compiled objects are never imported.")
    parser.add_argument("--lean", default=shutil.which("lean"), help="Pinned Lean executable or elan proxy.")
    parser.add_argument("--record", action="store_true", help="Record the three successful runs and refresh their validation.")
    parser.add_argument("--mode", choices=("published", "current"), default="published",
                        help="published reads 245a3c53 and 18104e53; current reports drift and writes nothing")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args = parser.parse_args()
    if args.mode == "current":
        if args.record:
            raise SystemExit("current mode does not write an edition report")
        from current_audit import current_report
        print(json.dumps(current_report(args.revision), indent=2))
        return
    with tempfile.TemporaryDirectory(prefix="institution-lean-") as directory:
        receipts = replay(args, Path(directory))
    if args.record:
        record_replay(receipts)


def replay(args, directory):
    claims = read(FORMAL / "claims.json")
    for claim in claims:
        loc = claim["source_locations"][0]
        actual_line = lines(ROOT / edition_path(loc["path"]))[loc["line"] - 1]
        demand(claim["source_statement"] in actual_line.strip(), f"Source excerpt drift in {claim['claim_id']}")
    decls = {d["name"]: d["path"] for c in claims if c["receipt_ids"] == ["IK-RCT-FORMAL-02"]
             for d in c["lean_declarations"]}
    all_claims = {c["claim_id"]: c for c in claims}
    process = preflight()
    lean, actual_version = pinned_lean(args.lean)
    base = {**execution_context([Path(__file__), SOURCE]), "toolchain": EXPECTED_PIN, "lean_version": actual_version}
    modules, coverage, expected = {}, {}, {}
    for mod, path in CENSUS.items():
        live = ROOT / path
        # The digest selects the historical blob. A later directory move with the same bytes resolves.
        raw_receipt = at_base(path.as_posix(), digest(live.read_bytes()) if live.is_file() else None)
        demand(live.is_file() and digest(live.read_bytes()) == digest(raw_receipt),
               f"{path.as_posix()}: working tree receipt is not the historical object")
        original = json.loads(raw_receipt)
        source = original["source"]
        demand(original["verified"] and original["toolchain"] == EXPECTED_PIN, str(path))
        demand(module_for(source) == mod, f"module/source mismatch in {path}")
        files = {source: original["source_sha256"], **original.get("direct_imports", {}), **original["import_closure"]}
        for f, h in files.items():
            demand(expected.setdefault(f, h) == h, "Conflicting registered source digests: " + f)
        modules[mod] = {"source": source, "source_sha256": original["source_sha256"],
                        "historical_receipt": path.as_posix(), "historical_receipt_sha256": file_hash(ROOT / path),
                        "historical_lean_version": original["lean_version"], "source_and_imports_checked": files,
                        "direct_imports": original.get("direct_imports", {}), "historical_theorems_in_module": original["theorems_checked"]}
        source_lines = lines(ROOT / source)
        for full, declared_path in decls.items():
            if declared_path != source:
                continue
            short = full.split(".")[-1]
            coverage[full] = {**theorem_header(source_lines, short), "module": mod,
                              "historical_axioms": sorted(original["dependencies"][short])}
    demand(set(coverage) == set(decls), "Unmapped canonical declarations")
    def pinned_source(path):
        registered = expected.get(path)
        raw = at_base(path, registered, role="import")
        demand(registered is None or digest(raw) == registered,
               "Registered digest differs from the source edition: " + path)
        return raw
    correction = (DARK / "lean4/InstitutionalCorrectionModel.lean").as_posix()
    fixture_imports = project_imports(pinned_source(correction), ROOT)
    env, artifacts = build_library(lean, directory, [*expected, *fixture_imports], pinned_source, args.cache_repo)
    inspect = proof_info(modules, decls)
    kernel = run_record([lean, "--stdin"], env, inspect)
    bodies = decode_info(kernel["output"])
    demand(set(bodies) == set(decls), "Incomplete compiled constant census")
    for name, data in bodies.items():
        demand(data["axioms"] == coverage[name]["historical_axioms"], "Axioms changed: " + name)
        demand(not any(x not in {"Quot.sound", "propext"} for x in data["axioms"]), "Unexpected axiom: " + name)
        coverage[name].update(data)
    receipt2 = {**base, "id": "IK-RCT-FORMAL-02", "state": "Fresh elaboration of the pinned project sources and inspection of their kernel declarations",
                "compiled_sources": artifacts, "modules": modules, "declarations": coverage,
                "proof_inspection": {"command": kernel["command"], "exit_code": 0, "input_sha256": kernel["input_sha256"],
                                     "method": "Lean Expr.getUsedConstants of value and type separately, and collectAxioms. Core constants and generated helpers are retained.",
                                     "proof_bodies_reelaborated": True},
                "scope": "Selected canonical declarations, their kernel types, proof dependencies and axioms on the audited source edition."}
    with tempfile.TemporaryDirectory() as temp:
        local_out = Path(temp) / "PartialSender.olean"
        target = run_record([lean, "-R", rel(SOURCE.parent), "-o", local_out, rel(SOURCE)], env)
        env_here = {**env, "LEAN_PATH": temp + os.pathsep + env["LEAN_PATH"]}
        names = {d["name"] for c in claims if c["receipt_ids"] == ["IK-RCT-FORMAL-01"] for d in c["lean_declarations"]}
        local_query = proof_info(["PartialSender"], names)
        info = decode_info(cmd([lean, "--stdin"], env_here, local_query))
        demand(set(info) == names == set(parse_axioms(target["output"])), "Local census incomplete")
        for name, dep in parse_axioms(target["output"]).items():
            demand(dep == info[name]["axioms"], "Locally elaborated and imported axiom sets disagree")
            allowed = ["propext"] if name.endswith(".two_unseen_cases") else []
            demand(allowed == dep, f"Local axiom bound changed: {name} {dep}")
        controls = """import PartialSender
open InstitutionalKnowledgeTransfer.PartialSender
example : Decodes [false,true] (fun x : Bool => (x, ())) id :=
  ⟨fun xs => some xs.1, fun _ _ => rfl⟩
example : Decodes [false,true] (fun x : Bool => ((), x)) id :=
  ⟨fun xs => some xs.2, fun _ _ => rfl⟩
example : Decodes ([] : List Empty) (fun _ => ()) (fun x => x) :=
  ⟨fun _ => none, fun _ h => nomatch h⟩
example : Decodes [true] (fun _ : Bool => ()) id := by
  refine ⟨fun _ => some true, ?_⟩
  intro x h
  cases h with
  | head => rfl
  | tail _ ht => cases ht
example : ¬ (∀ x : Bool, x = true) := fun h => Bool.noConfusion (h false)
example : ¬ Decodes [false,true] (fun _ : Bool => ((), ())) id :=
  two_unseen_cases (fun _ => ())
"""
        control_run = run_record([lean, "--stdin"], env_here, controls)
        receipt1 = {**base, "id": "IK-RCT-FORMAL-01", "state": "Fresh local elaboration and kernel checks",
                    "source": rel(SOURCE), "source_sha256": file_hash(SOURCE),
                    "preflight": process, "compiled_imports": {
                        f: artifacts[f] for f in sorted(set(modules["RetentionAndRefusal"]["source_and_imports_checked"]) |
                                                       set(modules["WitnessedDifference.SequentialRetention"]["source_and_imports_checked"]))},
                    "build": {**target, "command": [str(lean), "-R", rel(SOURCE.parent), "-o", "<temp>/PartialSender.olean", rel(SOURCE)]},
                    "fresh_declarations": {n: {**theorem_header(lines(SOURCE), n.split(".")[-1]), **data} for n,data in sorted(info.items())},
                    "boundary_control_run": {**control_run, "lean_stdin": controls, "terms": [
                        "Receiver prior alone resolves the two cases", "One sender bit resolves them",
                        "Empty case and answer types with None fallback", "One case permits a constant answer",
                        "Opposite Boolean targets are genuinely distinct", "Two constant observations produce an unsolvable loop"]},
                    "scope": "Fixed binary, deterministic, zero-error, paid word only. DER-11010 already supplies the graph, proper-coloring criterion and an optional lookup. This experiment composes DER-11 and DER-11010 in its one-message interface."}
    receipt3 = audit_editions(base, env, lean, artifacts, fixture_imports)
    print(f"{len(coverage)} existing declaration bodies; {len(info)} current declarations; "
          f"6 semantic controls; {len(all_claims)} source excerpts. All selected checks passed.")
    return {"formal_new.json": receipt1, "formal_canonical.json": receipt2, "formal_editions.json": receipt3}


def audit_editions(base, env, lean, artifacts, fixture_imports):
    inst_hashes = read(ROOT / INST / "lean4/source_hashes.json")
    for f, h in inst_hashes.items():
        checked_hash(ROOT / INST / f, h)
    archive_axioms = parse_axioms((ROOT / INST / "lean4/axiom_report.txt").read_text(encoding="utf-8-sig"))
    bell = read(ROOT / BELL / "axiom_census.json")
    b_source = "lean4/Bell/Extension.lean"
    checked_hash(ROOT / BELL / b_source, bell["sources"][b_source])
    missing_bell_sources = {}
    for f,h in bell["sources"].items():
        if not (ROOT / BELL / f).is_file():
            demand(f == "lean4/vendor/dependencies.tar.gz", "Unexpected missing Bell source " + f)
            missing_bell_sources[f] = h
            continue
        checked_hash(ROOT / BELL / f, h)
    history = read(ROOT / PROMOTION / "execution.json")
    submitted = read(ROOT / PROMOTION / "submitted_sources.json")
    checked_hash(ROOT / PROMOTION / "submitted_sources.zip", submitted["archive_sha256"])
    checked_hash(ROOT / PROMOTION / "native_stdout.zip", history["native_outputs"]["sha256"])
    queued = (DARK / "lean4/InstitutionalCorrectionModel.lean").as_posix()
    checks = {}
    with zipfile.ZipFile(ROOT / PROMOTION / "submitted_sources.zip") as z:
        for f,item in submitted["files"].items():
            demand(digest(z.read(f)) == item["sha256"], "Submitted source byte mismatch " + f)
        queued_bytes = z.read(queued)
    queued_lines = queued_bytes.decode("utf-8-sig").splitlines()
    with zipfile.ZipFile(ROOT / PROMOTION / "native_stdout.zip") as out:
        for name in ["institutional", "prexamples"]:
            entry = history["checks"][name]
            member = name + ".stdout"
            raw = out.read(member)
            demand(digest(raw) == history["native_outputs"]["files"][member] == entry["stdout_sha256"],
                   "Historical native stdout drift")
            demand(entry["exit_code"] == 0, name + " did not complete")
            checks[name] = dict(command=entry["command"], exit_code=0, stdout_sha256=digest(raw),
                                stdout_member=member, axioms=parse_axioms(raw.decode("utf-8-sig")))
    queued_names = ["blind_retry_operational_theorem", "blind_append_receipt_sound",
                    "longitudinal_auditor_transcript_indistinguishable"]
    queued_details = {}
    for n in queued_names:
        d = theorem_header(queued_lines, n)
        d["axioms"] = checks["institutional"]["axioms"]["Experiment.InstitutionalCorrectionModel." + n]
        queued_details[n] = d
    historical_active = at_base(queued).decode("utf-8-sig").splitlines()
    for n in queued_names:
        # The historical active file must not already be the submitted member. The working tree may be.
        demand(not any(line.startswith("theorem " + n) for line in historical_active),
               "Historical active source already contained " + n)
    checked_fix = ROOT / edition_path(queued)
    # The original institutional receipt does not bind the current source bytes. A fresh
    # small check of that single file supplies current evidence for IDA-C03.
    import_scope = {}
    pending = list(fixture_imports)
    while pending:
        path = pending.pop()
        if path not in import_scope:
            import_scope[path] = artifacts[path]
            pending.extend(artifacts[path]["project_imports"])
    local = run_record([lean, rel(checked_fix)], env)
    current_axioms = parse_axioms(local["output"])
    decl = "Experiment.InstitutionalCorrectionModel.stale_keep_refutes_schema_diagnosis"
    # The older file prints only some of its declarations. Request this exact statement when needed.
    if decl not in current_axioms:
        text = checked_fix.read_text(encoding="utf-8-sig") + "\n#print axioms " + decl + "\n"
        local = run_record([lean, "--stdin"], env, text)
        current_axioms = parse_axioms(local["output"])
    demand(decl in current_axioms and all(x in {"propext", "Quot.sound"} for x in current_axioms[decl]), decl)
    example_source = (DARK / "lean4/ObserverCompletionModel.lean").as_posix()
    checked_hash(ROOT / edition_path(example_source), history["sources_sha256"][example_source])
    for mod in ["fm/lean/Math/CognitiveWarfare/ObserverCompletion.lean","fm/lean/Math/CognitiveWarfare/BenchmarkWarrant.lean",
                "fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean"]:
        checked_hash(ROOT / mod, history["sources_sha256"][mod])
    scoring = {}
    for short in ["rsi_unanchored_self_score_improves_while_adequacy_degrades", "rsi_self_trace_indistinguishable_from_adequate_update"]:
        full = "Experiment.ObserverCompletionModel." + short
        scoring[full] = {**theorem_header(lines(ROOT / edition_path(example_source)), short),
                         "axioms": checks["prexamples"]["axioms"][full]}
    return {**base, "id":"IK-RCT-FORMAL-03", "state":"Edition-specific source checks, with one current-source kernel run",
            "archived_institutions":{"receipt": (INST/"lean4/axiom_report.txt").as_posix(),
                "receipt_sha256": file_hash(ROOT/INST/"lean4/axiom_report.txt"), "toolchain": (ROOT/INST/"lean4/lean-toolchain").read_text().strip(),
                "source_inventory":inst_hashes, "source":(INST/"lean4/Core.lean").as_posix(),"historical_axioms":archive_axioms,
                "current_kernel_run":False,"construction":"Subtype of attained values, with Classical.choose selecting a preimage."},
            "archived_bell":{"receipt":(BELL/"axiom_census.json").as_posix(),"receipt_sha256":file_hash(ROOT/BELL/"axiom_census.json"),
                "toolchain":bell["toolchain"],"source":(BELL/b_source).as_posix(),"sha256":bell["sources"][b_source],
                "source_hashes_compared":len(bell["sources"]) - len(missing_bell_sources),
                "unavailable_manifest_inputs":missing_bell_sources,"scope_of_theorem_inspection":"One BELL-01 finite stochastic equivalence, relying on the historic build for imported mathematics",
                "declaration":"Bell.positive_extension_iff_local","historical_axioms":bell["declarations"]["Bell.positive_extension_iff_local"],
                "direct_source_body":["Bell.positive_extension_local","Bell.local_positive_extension"],"current_kernel_run":False},
            "historical_scoring":{"source":example_source,"source_sha256":history["sources_sha256"][example_source],"native_record":checks["prexamples"],
                                  "historical_declarations":scoring,"current_kernel_run":False},
            "active_correction":{"source":queued,"source_sha256":file_hash(checked_fix),"imports_checked":import_scope,
                                 "fresh_run":local,"checked_declaration":decl,"axioms":current_axioms[decl],
                                 "signature":theorem_header(lines(checked_fix),decl.split(".")[-1])},
            "queued_correction":{"source_archive":(PROMOTION/"submitted_sources.zip").as_posix(),"archive_sha256":submitted["archive_sha256"],
                "member":queued,"source_sha256":digest(queued_bytes),"historical_execution":(PROMOTION/"execution.json").as_posix(),
                "historical_execution_sha256":file_hash(ROOT/PROMOTION/"execution.json"),"native_record":checks["institutional"],
                "declarations":queued_details,
                "active_source_differs": file_hash(checked_fix) != digest(queued_bytes),
                "current_kernel_run":False}}


if __name__ == "__main__":
    main()
