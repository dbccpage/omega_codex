"""Observe externally applied native mutations; never edits source."""
import argparse, hashlib, json, os, platform, re, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result
SOURCE = "48211c66f0006f268adada079db0af7133b7b89e"
CASES = json.loads(r'''{"block-label":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if label >= vertices {","applied":"if false { // isolated partition label bypass","test":"aggregation::tests::invalid_labels_and_edge_endpoints_are_typed_refusals_before_indexing"},"missing-block":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if size == 0 {","applied":"if false { // isolated onto partition bypass","test":"aggregation::tests::invalid_labels_and_edge_endpoints_are_typed_refusals_before_indexing"},"edge-endpoint":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if endpoint >= vertices {","applied":"if false { // isolated endpoint bypass","test":"aggregation::tests::invalid_labels_and_edge_endpoints_are_typed_refusals_before_indexing"},"value-count":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if values.len() != self.partition.len() {","applied":"if false { // isolated value count bypass","test":"aggregation::tests::missing_extra_and_invalid_rational_values_cannot_enter_even_edgeless_results"},"denominator":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if value.denom().is_zero() {","applied":"if false { // isolated rational admission bypass","test":"aggregation::tests::missing_extra_and_invalid_rational_values_cannot_enter_even_edgeless_results"},"average":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"*value /= BigRational::from_integer(size.into());","applied":"let _ = size; // isolated averaging bypass","test":"aggregation::tests::noncontiguous_unequal_blocks_use_the_declared_partition_and_exact_averages"},"fine-absolute":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":".map(|[a, b]| (&fine_values[*b] - &fine_values[*a]).abs())","applied":".map(|[a, b]| &fine_values[*b] - &fine_values[*a])","test":"aggregation::tests::parallel_reversed_and_self_loop_edges_retain_their_actual_multiplicity"},"collapsed-edges":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if endpoints[0] == endpoints[1] {","applied":"if false { // isolated collapsed edge bypass","test":"aggregation::tests::collapsed_edges_preserve_fine_evidence_and_do_not_invent_a_chain"},"counterexample":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"std::cmp::Ordering::Greater => DefectComparison::Increased,","applied":"std::cmp::Ordering::Greater => DefectComparison::Unchanged,","test":"aggregation::tests::arbitrary_averaging_has_a_decisive_monotonicity_counterexample"},"source-edge-reference":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"coarse_edges.push(CoarseEdge {\n                    fine_edge_index,\n                    endpoints,\n                });","applied":"coarse_edges.push(CoarseEdge {\n                    fine_edge_index: 0,\n                    endpoints,\n                });","test":"aggregation::tests::parallel_reversed_and_self_loop_edges_retain_their_actual_multiplicity"},"block-zero-1d":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"pub fn blocks_1d(\n        values: &[BigRational],\n        edges: &[[usize; 2]],\n        block_size: usize,\n    ) -> Result<AggregationEvidence, AggregationError> {\n        if block_size == 0 {","applied":"pub fn blocks_1d(\n        values: &[BigRational],\n        edges: &[[usize; 2]],\n        block_size: usize,\n    ) -> Result<AggregationEvidence, AggregationError> {\n        if false { // isolated zero block bypass","test":"aggregation::tests::block_sizes_leftovers_grid_shapes_and_overflow_are_distinct_refusals"},"block-zero-2d":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"pub fn grid_2d(\n        values: &[BigRational],\n        rows: usize,\n        columns: usize,\n        block_size: usize,\n        boundary: GridBoundary,\n    ) -> Result<AggregationEvidence, AggregationError> {\n        if block_size == 0 {","applied":"pub fn grid_2d(\n        values: &[BigRational],\n        rows: usize,\n        columns: usize,\n        block_size: usize,\n        boundary: GridBoundary,\n    ) -> Result<AggregationEvidence, AggregationError> {\n        if false { // isolated zero block bypass","test":"aggregation::tests::block_sizes_leftovers_grid_shapes_and_overflow_are_distinct_refusals"},"leftover-1d":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if !values.len().is_multiple_of(block_size) {","applied":"if false { // isolated leftover bypass","test":"aggregation::tests::block_sizes_leftovers_grid_shapes_and_overflow_are_distinct_refusals"},"empty-axis":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"if (rows == 0) != (columns == 0) {","applied":"if false { // bounded empty-axis bypass","test":"aggregation::tests::empty_axis_refusal_and_grid_origin_do_not_disappear_in_zero_evidence"},"grid-overflow":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":".checked_mul(columns)\n            .ok_or(AggregationError::GridShapeOverflow)?;","applied":".saturating_mul(columns);","test":"aggregation::tests::block_sizes_leftovers_grid_shapes_and_overflow_are_distinct_refusals"},"grid-origin":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"presentation.origin = AggregationOrigin::Grid {\n            rows,\n            columns,\n            block_size,\n            boundary,\n        };","applied":"presentation.origin = AggregationOrigin::PartitionedGraph;","test":"aggregation::tests::empty_axis_refusal_and_grid_origin_do_not_disappear_in_zero_evidence"},"periodic-horizontal":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":"} else if boundary == GridBoundary::Periodic {\n                    edges.push([here, row * columns]);","applied":"} else if false { // isolated periodic horizontal omission\n                    edges.push([here, row * columns]);","test":"aggregation::tests::grid_open_and_periodic_boundaries_are_explicit_not_inferred"},"canonical-values":{"path":"omega_engine/crates_rs/omega_functional/src/aggregation.rs","anchor":".map(|v| BigRational::new(v.numer().clone(), v.denom().clone()))","applied":".cloned() // isolated canonical rational encoding bypass","test":"aggregation::tests::signed_unreduced_input_is_canonical_immutable_and_has_no_terminal_claim"}}''')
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
receipt = {"schema_version": "omega.graph-aggregation-native.mutation.v1", "authority_effect": "None",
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
    if population["executed"] != (1 if mutation else 247):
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
