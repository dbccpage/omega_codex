"""Observe externally applied native mutations; never edits source."""
import argparse, hashlib, json, os, platform, re, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result
SOURCE = "5dacbb3a20dd21fe6a18e6f2cf70c5e4167cbabf"
CASES = json.loads(r'''{"unknown-name":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"if !matches!(name, \"phi1\" | \"gamma2\") {","applied":"if false { // isolated unknown-name bypass","test":"factory::tests::names_configuration_and_input_kinds_have_distinct_refusals"},"config-selection":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"if name != kernel.functional_id() {","applied":"if false { // isolated config selection bypass","test":"factory::tests::names_configuration_and_input_kinds_have_distinct_refusals"},"phi1-binding":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"FunctionalEvidence::Phi1(space.evaluate(certificate.clone())?)","applied":"FunctionalEvidence::Phi1(crate::phi1::Phi1Functional::verify_exact_certificate(certificate.clone()).map_err(L1SeminormError::from)?)","test":"factory::tests::phi1_presentation_and_admission_failures_are_not_erased_by_dispatch"},"full-config":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"hash_typed(\"gamma2-config\", &(FUNCTIONAL_VERSION, complex))","applied":"hash_typed(\"gamma2-config\", &(FUNCTIONAL_VERSION, complex.d0()))","test":"factory::tests::full_configuration_binds_even_when_distinct_maps_have_the_same_zero_value"},"input-domain":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"input_hash: hash_typed(\"input\", state)?,","applied":"input_hash: hash_typed(\"output\", state)?,","test":"factory::tests::independent_python_vectors_bind_every_serialized_record_field"},"replay-bypass":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"if encode(&checked.record)? != encode(claim)? {","applied":"if false { // isolated complete replay bypass","test":"factory::tests::every_record_field_is_checked_on_replay_even_with_a_rehashed_claim"},"attacker-rehash":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"if encode(&checked.record)? != encode(claim)? {","applied":"if output_commitment(claim)? != claim.output_hash {","test":"factory::tests::every_record_field_is_checked_on_replay_even_with_a_rehashed_claim"},"record-fields":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"#[serde(deny_unknown_fields)]\npub struct UntrustedFunctionalRecord","applied":"// isolated unknown-field bypass\npub struct UntrustedFunctionalRecord","test":"factory::tests::wire_shape_rejects_unknown_duplicate_and_forged_authority_fields"},"input-fields":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"rename_all = \"snake_case\",\n    deny_unknown_fields","applied":"rename_all = \"snake_case\"","test":"factory::tests::wire_shape_rejects_unknown_duplicate_and_forged_authority_fields"},"domain-framing":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"hash.update((domain.len() as u64).to_le_bytes());","applied":"// isolated domain length framing omission","test":"factory::tests::independent_python_vectors_bind_every_serialized_record_field"},"payload-framing":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"hash.update((bytes.len() as u64).to_le_bytes());","applied":"// isolated payload length framing omission","test":"factory::tests::independent_python_vectors_bind_every_serialized_record_field"},"witness-output-binding":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"fields.remove(\"output_hash\");","applied":"fields.remove(\"output_hash\");\n    fields.remove(\"witness_refs\");","test":"factory::tests::every_record_field_is_checked_on_replay_even_with_a_rehashed_claim"},"version-output-binding":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"fields.remove(\"output_hash\");","applied":"fields.remove(\"output_hash\");\n    fields.remove(\"functional_version\");","test":"factory::tests::every_record_field_is_checked_on_replay_even_with_a_rehashed_claim"},"certificate-reference":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":".push(hash_typed(\"phi1-certificate\", checked.certificate())?);","applied":".push([0; 32]); // isolated certificate-reference substitution","test":"factory::tests::emitted_references_are_actual_evidence_not_fabricated_solver_or_authority"},"primal-reference":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"&(checked.alpha(), checked.primal_residual()),","applied":"&(checked.alpha(), checked.alpha()),","test":"factory::tests::emitted_references_are_actual_evidence_not_fabricated_solver_or_authority"},"solver-fabrication":{"path":"omega_engine/crates_rs/omega_functional/src/factory.rs","anchor":"solver_refs: vec![],","applied":"solver_refs: vec![[1; 32]],","test":"factory::tests::emitted_references_are_actual_evidence_not_fabricated_solver_or_authority"}}''')
def sha(raw): return hashlib.sha256(raw).hexdigest()
p = argparse.ArgumentParser()
p.add_argument("--case", choices=[*CASES, "baseline", "restored"], required=True)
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
if a.case in {"baseline", "restored"}:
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
receipt = {"schema_version": "omega.functional-factory-native.mutation.v1", "authority_effect": "None",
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
    if population["executed"] != (1 if mutation else 235):
        raise PreflightError("UNEXPECTED_WITNESS_POPULATION")
    binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
    if len(binaries) != 1: raise PreflightError("SINGLE_BINARY_REQUIRED")
    binary = Path(binaries[0].decode())
    if not binary.is_absolute(): binary = workspace / binary
    population["binary"] = {"path": str(binary), "sha256": sha(binary.read_bytes())}
    receipt["populations"].append(population)
    if any((root / path).read_bytes() != raw for path, raw in before.items()):
        raise PreflightError("SOURCE_CHANGED_DURING_WITNESS")
    receipt["status"] = "EXPECTED_BYPASS_REJECTED" if mutation else ("UNMODIFIED_BASELINE_PASSED" if a.case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({key: receipt.get(key) for key in ("status", "populations", "error")}))
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
