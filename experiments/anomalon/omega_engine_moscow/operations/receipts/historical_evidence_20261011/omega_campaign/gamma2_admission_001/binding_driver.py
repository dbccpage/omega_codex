"""Exact-source full-input audit. AuthorityEffect: None; incomplete is not pass."""
import json, os, platform, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, digest, git, utc_now
SOURCE = "15ee5bb3c6ca5c251c9a6cad08725dd9c9a665c0"
root, output, target = Path.cwd().resolve(), Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
if platform.system() != "Windows" or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE or git(root, "status", "--porcelain=v1", "--untracked-files=all"):
    raise PreflightError("CLEAN_EXACT_WINDOWS_SOURCE_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root): raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
output.mkdir(parents=True)
env = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc", CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
           CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never", PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
recorder = Recorder(output, env)
workspace = root / "omega_engine/crates_rs"
r = {"schema": "omega.binding-checkpoint.v1", "authority_effect": "None", "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
     "tracked_dirty": False, "untracked_paths": [], "started_utc": utc_now(), "status": "FAILED", "commands": recorder.records,
     "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
     "runner_sha256": digest(Path(__file__).read_bytes()), "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
     "build_environment": {k:env[k] for k in ("RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")}}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    recorder.run("build-auditor", ["cargo", "build", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--bin", "omega_contract_binding_audit"], workspace)
    binary = target / "debug/omega_contract_binding_audit.exe"
    r["binary"] = {"path": str(binary), "sha256": digest(binary.read_bytes())}
    try:
        recorder.run("complete-input-audit", [sys.executable, "-B", "-m", "omega_engine_operations.use_cases.verification.omega_rust_binding_audit",
                     "--root", str(root), "--commit", SOURCE, "--native", str(binary), "--native-sha256", r["binary"]["sha256"], "--output", str(output / "audit")], root)
    except PreflightError:
        pass
    audit = json.loads((output / "audit/receipt.json").read_bytes())
    if recorder.records[-1]["exit_code"] != 1 or audit["status"] != "STATIC_INCOMPLETE": raise PreflightError("UNEXPECTED_AUDIT_STATE")
    r["audit"] = {"status": audit["status"], "finding_counts": audit["finding_counts"], "receipt_sha256": digest((output / "audit/receipt.json").read_bytes())}
    if git(root, "status", "--porcelain=v1", "--untracked-files=all") or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE: raise PreflightError("SOURCE_CHANGED")
    r["source_unchanged_after"] = True
    r["status"] = "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
except (PreflightError, OSError, ValueError) as error:
    r["error"] = str(error)
finally:
    r["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(r, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({k:r.get(k) for k in ("status", "audit", "error")}))
raise SystemExit(0 if r["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" else 1)
