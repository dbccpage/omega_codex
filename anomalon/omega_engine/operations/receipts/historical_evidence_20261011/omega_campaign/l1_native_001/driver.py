"""Exact Windows owning-package acceptance. AuthorityEffect: None."""
import argparse, json, os, platform, re, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, digest, git, utc_now
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import RESULT
SOURCE = "59be9dc9d2ff0fe6227b07a81f3d6d717e9a5f4d"
parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--target", type=Path, required=True)
args = parser.parse_args()
root, output, target = Path.cwd().resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != SOURCE or git(root, "status", "--porcelain=v1", "--untracked-files=all"):
    raise PreflightError("EXACT_CLEAN_SOURCE_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
                   CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0", CARGO_TERM_COLOR="never",
                   CARGO_TARGET_DIR=str(target), PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.native-functional.checkpoint.v1", "authority_effect": "None",
    "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "tracked_dirty": False, "untracked_paths": [], "host": platform.platform(),
    "python": sys.version, "python_executable": sys.executable, "runner_sha256": digest(Path(__file__).read_bytes()),
    "started_utc": utc_now(), "status": "FAILED", "commands": recorder.records, "populations": [],
    "findings": [], "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "build_environment": {key: environment[key] for key in ("RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
    "nonclaims": ["M1-M5 completion", "whole-workspace acceptance", "carrier identity authentication",
                  "actor licensing", "native workload completion", "Linux", "live providers"],
}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    metadata = json.loads(recorder.run("cargo-metadata", ["cargo", "metadata", "--offline", "--locked", "--no-deps", "--format-version", "1"], workspace))
    package = next(p for p in metadata["packages"] if p["name"] == "omega_functional")
    targets = [(t["name"], t["kind"]) for t in package["targets"]]
    receipt["declared_targets"] = targets
    selections = [("library", "omega_functional", ["--lib"])] + [(name, "omega_functional", ["--test", name]) for name, kind in targets if kind == ["test"]] + [("documentation", "omega_functional", ["--doc"]), ("core-projection", "omega_contract_core", ["--test", "contract_projections"])]
    for name, package_name, selection in selections:
        try:
            recorder.run(name, ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", package_name, *selection], workspace)
        except PreflightError:
            pass
        command = recorder.records[-1]
        stdout = (output / (name + ".stdout.log")).read_bytes()
        stderr = (output / (name + ".stderr.log")).read_bytes()
        summaries = RESULT.findall(stdout.decode("utf-8", errors="replace"))
        if len(summaries) != 1 or b"could not compile" in stderr or command["failure"] is not None:
            receipt["findings"].append({"name": name, "kind": "TEST_SETUP_FAILURE"})
            continue
        state, passed, failed, ignored, measured, filtered = summaries[0]
        passed, failed, ignored, measured, filtered = map(int, (passed, failed, ignored, measured, filtered))
        population = {"name": name, "package": package_name, "selection": selection, "collected": passed + failed + ignored + measured,
                      "executed": passed + failed, "passed": passed, "failed": failed, "ignored": ignored,
                      "measured": measured, "filtered_out": filtered,
                      "failing_tests": re.findall(r"^test (.+?) \.\.\. FAILED$", stdout.decode("utf-8"), re.MULTILINE),
                      "kind": "compile-time documentation witness" if name == "documentation" else "native executable tests"}
        if not passed + failed or ignored or measured or filtered or failed or command["exit_code"] != 0:
            receipt["findings"].append({"name": name, "kind": "TEST_POPULATION_FAILED", "details": population})
        binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
        if name != "documentation":
            if len(binaries) != 1:
                raise PreflightError("SINGLE_TEST_BINARY_REQUIRED")
            binary = Path(binaries[0].decode())
            if not binary.is_absolute(): binary = workspace / binary
            population["binary"] = {"path": str(binary), "sha256": digest(binary.read_bytes())}
        receipt["populations"].append(population)
    try:
        recorder.run("all-target-clippy", ["cargo", "clippy", "--offline", "--locked", "-j", "1", "-p", "omega_functional", "--all-targets", "--", "-D", "warnings"], workspace)
    except PreflightError:
        receipt["findings"].append({"name": "all-target-clippy", "kind": "LINT_FAILED"})
    try:
        recorder.run("core-all-target-clippy", ["cargo", "clippy", "--offline", "--locked", "-j", "1", "-p", "omega_contract_core", "--all-targets", "--", "-D", "warnings"], workspace)
    except PreflightError:
        receipt["findings"].append({"name": "core-all-target-clippy", "kind": "LINT_FAILED"})
    if git(root, "status", "--porcelain=v1", "--untracked-files=all") or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
        raise PreflightError("SOURCE_CHANGED_DURING_CHECKPOINT")
    receipt["source_unchanged_after"] = True
    receipt["status"] = "PASS" if not receipt["findings"] else "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({key: receipt.get(key) for key in ("status", "populations", "findings", "error")}), flush=True)
raise SystemExit(0 if receipt["status"] == "PASS" else 1)
