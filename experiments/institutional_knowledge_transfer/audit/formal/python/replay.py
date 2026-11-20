"""Replay only the institutional transfer audit. Run with --help for cache options."""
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
RECEIPTS = OUTPUT / "receipts"
SOURCE = OUTPUT / "lean4/PartialSender.lean"
DARK = Path("experiments/institutional_dark_age")
PROMOTION = DARK / "receipts/promotion"
ARCHIVE = Path("atlas/archive/100_cognitive_warfare")
INST = ARCHIVE / "030_institutions_that_can_know"
BELL = ARCHIVE / "040_bell_positive_extensions_and_projection_residuals"
DAG = Path("dag/derivations")
CW = DAG / "cw_migration"
CENSUS = {
    "PrimitiveDifference": DAG / "01_pregenesis/lean_receipts/primitive_difference_verification.json",
    "RetentionAndRefusal": DAG / "integration/lean_receipts/retention_and_refusal_verification.json",
    "Reasoning.ReportDescent": DAG / "12_reasoning/lean_receipts/reasoning_report_descent_verification.json",
    "Reasoning.ReportClosure": DAG / "12_reasoning/lean_receipts/reasoning_report_closure_verification.json",
    "SideRecordMinimum": DAG / "09_information/lean_receipts/side_record_minimum_verification.json",
    "WitnessedDifference.SequentialRetention": DAG / "09_information/lean_receipts/wdp_sequential_retention_verification.json",
    "CognitiveWarfare.ObserverCompletion": CW / "lean_receipts/observer_completion_verification.json",
    "CognitiveWarfare.BenchmarkWarrant": CW / "lean_receipts/benchmark_warrant_verification.json",
    "CognitiveWarfare.Source.InstitutionsCore": CW / "lean_receipts/institutions_core_verification.json",
    "CognitiveWarfare.Source.MinimumRSI": CW / "lean_receipts/minimum_rsi_verification.json",
    "CognitiveWarfare.Source.PairwiseGlobalObstruction": CW / "lean_receipts/pairwise_global_obstruction_verification.json",
    "CognitiveWarfare.Source.AdaptiveQueries": CW / "lean_receipts/adaptive_queries_verification.json",
    "CognitiveWarfare.Paper003Bell": CW / "paper003_bell_verification.json",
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


def cmd(args, env=None, stdin=None):
    proc = subprocess.run([str(a) for a in args], cwd=ROOT, env=env, input=stdin,
                          encoding="utf-8", capture_output=True, timeout=180)
    if proc.returncode:
        raise RuntimeError(f"Command failed {args}\n{proc.stdout}\n{proc.stderr}")
    return (proc.stdout + proc.stderr).strip()


def run_record(args, env, stdin=None):
    out = cmd(args, env, stdin)
    return {"command": [str(a) for a in args], "exit_code": 0, "output": out,
            "input_sha256": digest(stdin.encode()) if stdin else None}


def git_head(path):
    return cmd(["git", "-C", path, "rev-parse", "HEAD"])


def module_for(source):
    return ".".join(Path(source).relative_to("lean4").with_suffix("").parts)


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
                "Shared .lake build traces and dependency sources validated before kernel inspection.",
                "The untracked PartialSender.lean has no registered historical receipt. No Cargo or Lake build is run."]}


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
    logInfo (toJson (name.toString, body, typ, axioms)).compress
"""


def decode_info(out):
    rows = {}
    for ln in out.splitlines():
        if not ln.startswith('["'):
            continue
        n, (body, (typ, ax)) = json.loads(ln)
        rows[n] = {"axioms": sorted(ax), "direct_body_constants": sorted(body),
                   "direct_type_constants": sorted(typ)}
    return rows


def write_receipt(filename, data):
    path = RECEIPTS / filename
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"{filename}: {data['id']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache-repo", type=Path, default=ROOT,
                        help="Repo with compiled matching lean4 modules in .lake/build/lib/lean (read only).")
    parser.add_argument("--lean", default=shutil.which("lean"), help="Pinned Lean executable or elan proxy.")
    parser.add_argument("--record", action="store_true", help="Write/update the three experiment receipts.")
    args = parser.parse_args()
    cache = args.cache_repo.resolve()
    lean = args.lean
    demand(lean, "Lean executable unavailable")
    claims = read(FORMAL / "claims.json")
    for claim in claims:
        loc = claim["source_locations"][0]
        actual_line = lines(ROOT / loc["path"])[loc["line"] - 1]
        demand(claim["source_statement"] in actual_line.strip(), f"Source excerpt drift in {claim['claim_id']}")
    decls = {d["name"]: d["path"] for c in claims if c["receipt_ids"] == ["IK-RCT-FORMAL-02"]
             for d in c["lean_declarations"]}
    all_claims = {c["claim_id"]: c for c in claims}
    process = preflight()
    actual_version = cmd([lean, "--version"])
    demand(EXPECTED_PIN == (ROOT / "lean-toolchain").read_text().strip(), "Unexpected repository pin")
    demand("version 4.33.0," in actual_version and EXPECTED_COMMIT in actual_version, actual_version)
    base = {"revision": git_head(ROOT), "toolchain": EXPECTED_PIN, "lean_version": actual_version}
    env = {**os.environ, "LEAN_PATH": str(cache / ".lake/build/lib/lean")}
    modules, coverage, artifacts = {}, {}, {}
    for mod, path in CENSUS.items():
        original = read(ROOT / path)
        source = original["source"]
        demand(original["verified"] and original["toolchain"] == EXPECTED_PIN, str(path))
        demand(module_for(source) == mod, f"module/source mismatch in {path}")
        files = {source: original["source_sha256"], **original.get("direct_imports", {}), **original["import_closure"]}
        for f, h in files.items():
            checked_hash(ROOT / f, h)
            checked_hash(cache / f, h)
            art = cache / ".lake/build/lib/lean" / Path(f).relative_to("lean4").with_suffix(".olean")
            trace = art.with_suffix(".trace")
            demand(art.is_file() and trace.is_file(), f"Missing cached artifact/trace for {f}")
            # Compare Lake's saved hash key with the trace. SHA-256 below separately
            # identifies the artifact inspected in this run.
            t = read(trace)
            demand(any(isinstance(k, list) and EXPECTED_COMMIT in str(k[0]) for k in t.get("inputs", [])),
                   f"Wrong toolchain in build trace {trace}")
            stored_hash_file = Path(str(art) + ".hash")
            t_hash = t["outputs"]["o"][0].split(".")[0]
            if stored_hash_file.is_file():
                demand(stored_hash_file.read_text().strip().lower() == t_hash.lower(), f"Lake hash mismatch {art}")
            if f not in artifacts:
                artifacts[f] = {"source_sha256": h, "olean_sha256": file_hash(art), "lake_trace_sha256": file_hash(trace),
                                "lake_output_key": t_hash}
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
    inspect = proof_info(modules, decls)
    kernel = run_record([lean, "--stdin"], env, inspect)
    bodies = decode_info(kernel["output"])
    demand(set(bodies) == set(decls), "Incomplete compiled constant census")
    for name, data in bodies.items():
        demand(data["axioms"] == coverage[name]["historical_axioms"], "Axioms changed: " + name)
        demand(not any(x not in {"Quot.sound", "propext"} for x in data["axioms"]), "Unexpected axiom: " + name)
        coverage[name].update(data)
    receipt2 = {**base, "id": "IK-RCT-FORMAL-02", "state": "Fresh inspection of cached proofs plus historical source-bound kernel receipts",
                "cache_revision": git_head(cache), "cache_artifacts": artifacts, "modules": modules, "declarations": coverage,
                "proof_inspection": {"command": kernel["command"], "exit_code": 0, "input_sha256": kernel["input_sha256"],
                                     "method": "Lean Expr.getUsedConstants of value and type separately, and collectAxioms. Core constants and generated helpers are retained.",
                                     "proof_bodies_reelaborated": False},
                "scope": "Only the declarations listed were queried. Exact current and cache-source SHA-256, each historical import closure, toolchain, artifact and trace are identified."}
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
                    "preflight": process, "cache_revision": git_head(cache), "cache_sources_and_binaries": {
                        f: artifacts[f] for f in sorted(set(modules["RetentionAndRefusal"]["source_and_imports_checked"]) |
                                                       set(modules["WitnessedDifference.SequentialRetention"]["source_and_imports_checked"]))},
                    "build": {**target, "command": [str(lean), "-R", rel(SOURCE.parent), "-o", "<temp>/PartialSender.olean", rel(SOURCE)]},
                    "fresh_declarations": {n: {**theorem_header(lines(SOURCE), n.split(".")[-1]), **data} for n,data in sorted(info.items())},
                    "boundary_control_run": {**control_run, "lean_stdin": controls, "terms": [
                        "Receiver prior alone resolves the two cases", "One sender bit resolves them",
                        "Empty case and answer types with None fallback", "One case permits a constant answer",
                        "Opposite Boolean targets are genuinely distinct", "Two constant observations produce an unsolvable loop"]},
                    "scope": "Fixed binary, deterministic, zero-error, paid word only. DER-11010 already supplies the graph, proper-coloring criterion and an optional lookup. This experiment composes DER-11 and DER-11010 in its one-message interface."}
    receipt3 = audit_editions(base, env, lean, claims)
    if args.record:
        for filename, obj in [("formal_new.json", receipt1), ("formal_canonical.json", receipt2), ("formal_editions.json", receipt3)]:
            write_receipt(filename, obj)
    print(f"{len(coverage)} existing declaration bodies; {len(info)} current declarations; "
          f"6 semantic controls; {len(all_claims)} source excerpts. All selected checks passed.")


def audit_editions(base, env, lean, claims):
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
        demand(not any(l.startswith("theorem " + n) for l in lines(ROOT / queued)), "Queued source is now at active path")
        queued_details[n] = d
    checked_fix = ROOT / queued
    # The original institutional receipt does not bind the current source bytes. A fresh
    # small check of that single file supplies current evidence for IDA-C03.
    imports = [ln.split()[1] for ln in lines(checked_fix) if ln.startswith("import ")]
    cache_raw = Path(env["LEAN_PATH"])
    cache_root = cache_raw.parents[3]
    def check_import_tree(mod, found):
        if mod in found: return
        local = Path("lean4") / (mod.replace(".", "/") + ".lean")
        if not (ROOT / local).is_file(): return
        h = file_hash(ROOT / local)
        checked_hash(cache_root / local, h)
        binary = (cache_raw / mod.replace(".", "/")).with_suffix(".olean")
        found[mod] = {"path": local.as_posix(), "sha256": h, "cached_olean_sha256": file_hash(binary)}
        for imp in (ln.split()[1] for ln in lines(ROOT / local) if ln.startswith("import ")):
            check_import_tree(imp, found)
    import_scope = {}
    for mod in imports: check_import_tree(mod, import_scope)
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
    checked_hash(ROOT / example_source, history["sources_sha256"][example_source])
    for mod in ["lean4/CognitiveWarfare/ObserverCompletion.lean","lean4/CognitiveWarfare/BenchmarkWarrant.lean",
                "lean4/CognitiveWarfare/Source/AdaptiveQueries.lean"]:
        checked_hash(ROOT / mod, history["sources_sha256"][mod])
    scoring = {}
    for short in ["rsi_unanchored_self_score_improves_while_adequacy_degrades", "rsi_self_trace_indistinguishable_from_adequate_update"]:
        full = "Experiment.ObserverCompletionModel." + short
        scoring[full] = {**theorem_header(lines(ROOT / example_source), short),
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
                "declarations":queued_details,"active_source_differs":True,"current_kernel_run":False}}


if __name__ == "__main__":
    main()
