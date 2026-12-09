"""Observe externally applied native mutations; never edits source."""
import argparse, hashlib, json, os, platform, re, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result
SOURCE = "2d0aa3f2ea47ef82149fb0c8efc30c29142676fb"
CASES = json.loads(r'''{"empty":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if residual.is_empty() {","applied":"if false { // isolated empty refusal bypass","test":"dual_verification::tests::empty_mismatched_and_ragged_inputs_have_named_refusals"},"dimension":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if dual.len() != residual.len() {","applied":"if false { // isolated dimension refusal bypass","test":"dual_verification::tests::empty_mismatched_and_ragged_inputs_have_named_refusals"},"boundary-rows":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if boundary.len() != residual.len() {","applied":"if false { // isolated boundary-rows refusal bypass","test":"dual_verification::tests::empty_mismatched_and_ragged_inputs_have_named_refusals"},"ragged":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if coefficients.len() != columns {","applied":"if false { // isolated ragged refusal bypass","test":"dual_verification::tests::empty_mismatched_and_ragged_inputs_have_named_refusals"},"denominator":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if value.denom().is_zero() {","applied":"if false { // isolated denominator refusal bypass","test":"dual_verification::tests::zero_denominators_are_refused_in_every_input_family"},"negative-value":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if value.is_negative() {","applied":"if false { // isolated negative-value refusal bypass","test":"dual_verification::tests::negative_claims_and_incorrect_pairings_are_distinct_refusals"},"annihilator":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if !annihilator.is_zero() {","applied":"if false { // isolated annihilator refusal bypass","test":"dual_verification::tests::a_dual_that_does_not_annihilate_the_boundary_is_refused"},"unit-bound":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if coefficient.abs() > BigRational::one() {","applied":"if false { // isolated unit-bound refusal bypass","test":"dual_verification::tests::a_dual_outside_the_unit_bound_is_refused"},"pairing":{"path":"omega_engine/crates_rs/omega_functional/src/dual_verification.rs","anchor":"if pairing != value {","applied":"if false { // isolated pairing refusal bypass","test":"dual_verification::tests::negative_claims_and_incorrect_pairings_are_distinct_refusals"}}''')
def sha(raw): return hashlib.sha256(raw).hexdigest()
p = argparse.ArgumentParser()
p.add_argument("--case", choices=[*CASES, "restored"], required=True)
p.add_argument("--output", type=Path, required=True)
p.add_argument("--target", type=Path, required=True)
a = p.parse_args()
root, output = Path.cwd().resolve(), a.output.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file() or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_OWNED_WINDOWS_WORKTREE_REQUIRED")
if output.exists() or output.is_relative_to(root) or a.target.resolve().is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
original = {v["path"]: git(root, "cat-file", "blob", SOURCE + ":" + v["path"]) for v in CASES.values()}
before = {path: (root / path).read_bytes() for path in original}
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
mutation = None
if a.case == "restored":
    if status or before != original:
        raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
else:
    case = CASES[a.case]
    path, anchor, applied = case["path"], case["anchor"].encode(), case["applied"].encode()
    if original[path].count(anchor) != 1:
        raise PreflightError("UNIQUE_PRODUCTION_ANCHOR_REQUIRED")
    altered = dict(original)
    altered[path] = altered[path].replace(anchor, applied)
    if before != altered or altered == original or status != b" M " + path.encode() + b"\0":
        raise PreflightError("ONLY_EXACT_DECLARED_MUTATION_MAY_BE_DIRTY")
    mutation = {**case, "original_sha256": sha(original[path]), "applied_sha256": sha(altered[path])}
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc", CARGO_PROFILE_DEV_DEBUG="0",
                   CARGO_PROFILE_TEST_DEBUG="0", CARGO_TARGET_DIR=str(a.target.resolve()), CARGO_TERM_COLOR="never")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {"schema_version": "omega.exact-dual-verification.mutation.v1", "authority_effect": "None",
           "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
           "name": a.case, "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
           "tracked_dirty": mutation is not None, "untracked_paths": [], "mutation": mutation,
           "runner_sha256": sha(Path(__file__).read_bytes()), "commands": recorder.records,
           "started_utc": utc_now(), "status": "FAILED", "populations": [],
           "restoration_sha256": {path: sha(raw) for path, raw in original.items()} if mutation is None else None,
           "lockfiles": {"omega_engine/crates_rs/Cargo.lock": sha((workspace / "Cargo.lock").read_bytes())},
           "build_environment": {key: environment[key] for key in ("RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
           "nonclaims": ["operational contract completeness", "M1-M5 completion", "native workloads", "Linux", "live providers"]}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    selected = [mutation["test"], "--", "--exact"] if mutation else []
    try:
        recorder.run("native-witness", ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", "omega_functional", "--lib", *selected], workspace)
    except PreflightError:
        if mutation is None: raise
    command = recorder.records[-1]
    stdout, stderr = ((output / ("native-witness." + stream + ".log")).read_bytes() for stream in ("stdout", "stderr"))
    population = test_result(stdout, stderr, command["exit_code"], mutation["test"] if mutation else None)
    if population["executed"] != (1 if mutation else 194):
        raise PreflightError("UNEXPECTED_WITNESS_POPULATION")
    binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
    if len(binaries) != 1: raise PreflightError("SINGLE_BINARY_REQUIRED")
    binary = Path(binaries[0].decode())
    if not binary.is_absolute(): binary = workspace / binary
    population["binary"] = {"path": str(binary), "sha256": sha(binary.read_bytes())}
    receipt["populations"].append(population)
    if any((root / path).read_bytes() != raw for path, raw in before.items()):
        raise PreflightError("SOURCE_CHANGED_DURING_WITNESS")
    receipt["status"] = "EXPECTED_BYPASS_REJECTED" if mutation else "BYTE_IDENTICAL_RESTORATION_PASSED"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({key: receipt.get(key) for key in ("status", "populations", "error")}))
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
