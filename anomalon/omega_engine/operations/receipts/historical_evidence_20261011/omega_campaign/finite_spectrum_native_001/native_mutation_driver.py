"""Observe externally applied native mutations; never edits source."""
import argparse, hashlib, json, os, platform, re, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result
SOURCE = "bcc9fcc58ded1b48c2d320236e7c20e50537b4d8"
CASES = json.loads(r'''{"policy-dimension":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !(1..=MAX_SPECTRUM_DIMENSION).contains(&max_dimension) {","applied":"if false { // isolated policy dimension bypass","test":"quantum_gaps::tests::invalid_policy_cannot_request_unbounded_work_or_vacuous_tolerances"},"policy-iterations":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !(1..=MAX_SPECTRUM_ITERATIONS).contains(&max_iterations) {","applied":"if false { // isolated finite iteration policy bypass","test":"quantum_gaps::tests::invalid_policy_cannot_request_unbounded_work_or_vacuous_tolerances"},"policy-tolerance":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !value.is_finite() || !(f64::EPSILON..=1e-6).contains(&value) {","applied":"if false { // isolated numerical policy bypass","test":"quantum_gaps::tests::invalid_policy_cannot_request_unbounded_work_or_vacuous_tolerances"},"matrix-square":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if rows != columns {","applied":"if false { // isolated square admission bypass","test":"quantum_gaps::tests::shape_empty_and_dimension_refusals_precede_decomposition"},"matrix-empty":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if rows == 0 {","applied":"if false { // isolated empty admission bypass","test":"quantum_gaps::tests::shape_empty_and_dimension_refusals_precede_decomposition"},"matrix-dimension":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if rows > policy.max_dimension {","applied":"if false { // isolated dense dimension bypass","test":"quantum_gaps::tests::shape_empty_and_dimension_refusals_precede_decomposition"},"matrix-finite":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !finite(value) {","applied":"if false { // isolated matrix finite bypass","test":"quantum_gaps::tests::every_triangle_and_imaginary_diagonal_is_checked_without_projection"},"matrix-hermitian":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if matrix[(row, column)] != matrix[(column, row)].conj() {","applied":"if false { // isolated full matrix Hermitian bypass","test":"quantum_gaps::tests::every_triangle_and_imaginary_diagonal_is_checked_without_projection"},"scaling-underflow":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if (original.re != 0.0 && scaled.re == 0.0) || (original.im != 0.0 && scaled.im == 0.0)","applied":"if false // isolated nonzero scaling loss bypass","test":"quantum_gaps::tests::scaling_must_not_erase_a_nonzero_input_or_unrepresentable_level"},"iteration-use":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"policy.convergence_tolerance,\n        policy.max_iterations,","applied":"policy.convergence_tolerance,\n        MAX_SPECTRUM_ITERATIONS,","test":"quantum_gaps::tests::exhausted_solver_budget_is_a_typed_refusal_not_partial_success"},"eigenvalue-order":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"order.sort_by(|a, b| decomposition.eigenvalues[*a].total_cmp(&decomposition.eigenvalues[*b]));","applied":"order.sort_by(|a, b| decomposition.eigenvalues[*b].total_cmp(&decomposition.eigenvalues[*a]));","test":"quantum_gaps::tests::diagonal_levels_are_sorted_without_dropping_degeneracy"},"complex-input":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"let normalized = matrix.map(|z| Complex64::new(z.re / scale, z.im / scale));","applied":"let normalized = matrix.map(|z| Complex64::new(z.re / scale, 0.0));","test":"quantum_gaps::tests::genuinely_complex_off_diagonals_determine_the_spectrum"},"eigenvalue-rescaling":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"let value = decomposition.eigenvalues[original] * scale;","applied":"let value = decomposition.eigenvalues[original];","test":"quantum_gaps::tests::genuinely_complex_off_diagonals_determine_the_spectrum"},"eigenvalue-overflow":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !value.is_finite() || (decomposition.eigenvalues[original] != 0.0 && value == 0.0) {","applied":"if decomposition.eigenvalues[original] != 0.0 && value == 0.0 {","test":"quantum_gaps::tests::finite_input_does_not_authorize_overflowed_levels_or_spacings"},"eigenvalue-underflow":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !value.is_finite() || (decomposition.eigenvalues[original] != 0.0 && value == 0.0) {","applied":"if !value.is_finite() {","test":"quantum_gaps::tests::scaling_must_not_erase_a_nonzero_input_or_unrepresentable_level"},"eigenvector-order":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"eigenvectors.push(decomposition.eigenvectors.column(original).into_owned());","applied":"eigenvectors.push(decomposition.eigenvectors.column((original + 1) % rows).into_owned());","test":"quantum_gaps::tests::sorted_eigenvectors_remain_bound_to_their_original_matrix"},"matrix-evidence":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"matrix: matrix.clone(),","applied":"matrix: DMatrix::identity(rows, columns),","test":"quantum_gaps::tests::sorted_eigenvectors_remain_bound_to_their_original_matrix"},"eigenpair-shape":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if matrix.ncols() != dimension\n        || values.len() != dimension\n        || vectors.shape() != (dimension, dimension)","applied":"if false // isolated eigenpair shape bypass","test":"quantum_gaps::tests::malformed_and_nonfinite_decompositions_cannot_become_checked_evidence"},"eigenpair-finite":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if values.iter().any(|v| !v.is_finite()) || vectors.iter().any(|v| !finite(*v)) {","applied":"if false { // isolated supplied eigenpair admission bypass","test":"quantum_gaps::tests::malformed_and_nonfinite_decompositions_cannot_become_checked_evidence"},"residual-arithmetic":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !defect.is_finite() {\n                return Err(SpectrumError::ValidationArithmetic { phase: \"residual\" });","applied":"if false { // isolated residual arithmetic bypass\n                return Err(SpectrumError::ValidationArithmetic { phase: \"residual\" });","test":"quantum_gaps::tests::validation_arithmetic_refusals_are_distinct_from_nonfinite_solver_inputs"},"orthonormality-arithmetic":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !defect.is_finite() {\n                return Err(SpectrumError::ValidationArithmetic {\n                    phase: \"orthonormality\",\n                });","applied":"if false { // isolated orthonormality arithmetic bypass\n                return Err(SpectrumError::ValidationArithmetic {\n                    phase: \"orthonormality\",\n                });","test":"quantum_gaps::tests::validation_arithmetic_refusals_are_distinct_from_nonfinite_solver_inputs"},"residual":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if residual > limit {","applied":"if false { // isolated residual acceptance bypass","test":"quantum_gaps::tests::wrong_eigenvalues_fail_independent_residual_validation"},"orthonormality":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if orthonormality > policy.validation_tolerance {","applied":"if false { // isolated orthonormality acceptance bypass","test":"quantum_gaps::tests::zero_or_repeated_eigenvectors_fail_even_when_the_residual_is_zero"},"spacing-overflow":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"if !spacing.is_finite() {","applied":"if false { // isolated spacing representability bypass","test":"quantum_gaps::tests::finite_input_does_not_authorize_overflowed_levels_or_spacings"},"degeneracy":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"adjacent_spacings.push(spacing);","applied":"if spacing != 0.0 { adjacent_spacings.push(spacing); }","test":"quantum_gaps::tests::diagonal_levels_are_sorted_without_dropping_degeneracy"},"singleton":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"self.adjacent_spacings.first().copied()","applied":"self.adjacent_spacings.first().copied().or(Some(0.0))","test":"quantum_gaps::tests::singleton_zero_and_subnormal_spectra_do_not_invent_missing_spacings"},"policy-evidence":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"Ok(HermitianSpectrum {\n        policy,\n        matrix: matrix.clone(),","applied":"Ok(HermitianSpectrum {\n        policy: SpectrumPolicy { max_iterations: 1, ..policy },\n        matrix: matrix.clone(),","test":"quantum_gaps::tests::sorted_eigenvectors_remain_bound_to_their_original_matrix"},"scale-evidence":{"path":"omega_engine/crates_rs/omega_functional/src/quantum_gaps.rs","anchor":"normalization_scale: scale,","applied":"normalization_scale: 1.0,","test":"quantum_gaps::tests::sorted_eigenvectors_remain_bound_to_their_original_matrix"}}''')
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
original = {path: git(root, "cat-file", "blob", SOURCE + ":" + path) for path in sorted({v["path"] for v in CASES.values()})}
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
receipt = {"schema_version": "omega.finite-spectrum-native.mutation.v1", "authority_effect": "None",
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
    if population["executed"] != (1 if mutation else 262):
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
