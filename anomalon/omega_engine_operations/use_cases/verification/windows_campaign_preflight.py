"""Build and exercise the real Windows native host; emit bounded-scope evidence.

No provider calls, installation, global Rust configuration, or release authority.
Run from a clean checkout for commit-bound evidence. AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Sequence


class PreflightError(RuntimeError):
    """A precondition, producer, or native semantic check failed."""


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def git(root: Path, *args: str) -> bytes:
    completed = subprocess.run(
        ["git", *args], cwd=root, capture_output=True, check=False
    )
    if completed.returncode:
        raise PreflightError(completed.stderr.decode("utf-8", errors="replace"))
    return completed.stdout


def select_toolchain(installed: str, active: str) -> str:
    """Use the active installed MSVC toolchain, otherwise the installed stable one."""
    available = [line.split()[0] for line in installed.splitlines() if line.strip()]
    preferred = active.split()[0] if active.strip() else ""
    if preferred in available and preferred.endswith("pc-windows-msvc"):
        return preferred
    candidates = [name for name in available if name.endswith("pc-windows-msvc")]
    stable = "stable-x86_64-pc-windows-msvc"
    if stable in candidates:
        return stable
    if len(candidates) == 1:
        return candidates[0]
    raise PreflightError("NO_UNAMBIGUOUS_INSTALLED_WINDOWS_TOOLCHAIN: configure explicitly")


def validate_smoke(description: Any, positive: Any, negative: Any) -> None:
    """Independent expected facts, not the host's own success flag alone."""
    if not isinstance(description, dict) or description.get("authority_effect") != "None":
        raise PreflightError("HOST_DESCRIPTION_AUTHORITY")
    if not isinstance(positive, dict) or not isinstance(negative, dict):
        raise PreflightError("HOST_OUTCOME_NOT_OBJECT")
    for outcome, action in ((positive, "parse_unified_diff"), (negative, "campaign_unknown_action")):
        if (
            outcome.get("schema_version") != "omega.symbol-game.runtime-outcome.v1"
            or outcome.get("authority_effect") != "None"
            or outcome.get("action") != action
        ):
            raise PreflightError("HOST_OUTCOME_BINDING")
    parsed = positive.get("result")
    if (
        not positive.get("success")
        or positive.get("error") is not None
        or not isinstance(parsed, dict)
        or not parsed.get("is_valid")
        or parsed.get("touched_paths") != ["src/lib.rs"]
    ):
        raise PreflightError("POSITIVE_NATIVE_PARSER_WITNESS")
    if (
        bool(negative.get("success"))
        or negative.get("result") is not None
        or not isinstance(negative.get("error"), str)
        or "unsupported runtime action" not in negative["error"]
    ):
        raise PreflightError("NEGATIVE_NATIVE_DISPATCH_WITNESS")


class Recorder:
    """Capture the producer's exit status and durable raw output, including failures."""

    def __init__(self, directory: Path, environment: dict[str, str]) -> None:
        self.directory = directory
        self.environment = environment
        self.records: list[dict[str, Any]] = []

    def run(self, name: str, argv: Sequence[str], cwd: Path, *, stdin: bytes | None = None,
            timeout: int = 1800) -> bytes:
        started = utc_now()
        print(f"RUN {name}: {' '.join(argv)}", flush=True)
        try:
            result = subprocess.run(
                list(argv), cwd=cwd, env=self.environment, input=stdin,
                capture_output=True, check=False, timeout=timeout,
            )
            code, stdout, stderr = result.returncode, result.stdout, result.stderr
            failure = None
        except subprocess.TimeoutExpired as error:
            code, stdout, stderr = None, error.stdout or b"", error.stderr or b""
            failure = "TIMEOUT"
        except OSError as error:
            code, stdout, stderr = None, b"", str(error).encode("utf-8")
            failure = "PRODUCER_UNAVAILABLE"
        for suffix, data in (("stdout", stdout), ("stderr", stderr)):
            (self.directory / f"{name}.{suffix}.log").write_bytes(data)
        if stdin is not None:
            (self.directory / f"{name}.stdin.json").write_bytes(stdin)
        self.records.append({
            "name": name, "argv": list(argv), "cwd": str(cwd),
            "started_utc": started, "finished_utc": utc_now(), "exit_code": code,
            "failure": failure,
            "stdin_sha256": digest(stdin) if stdin is not None else None,
            "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr),
        })
        print(f"EXIT {name}: {code if failure is None else failure}", flush=True)
        if code != 0:
            raise PreflightError(f"{name}: {failure or code}; see captured producer output")
        return stdout


def run_preflight(root: Path, report_dir: Path, *, target_dir: Path | None = None) -> int:
    if platform.system() != "Windows":
        raise PreflightError("WINDOWS_ONLY_CAMPAIGN")
    if report_dir.exists():
        raise PreflightError("REPORT_DIRECTORY_EXISTS: preserve previous evidence; choose a new directory")
    # No tracked modifications can be described as a clean commit-bound build.
    dirty = git(root, "status", "--porcelain=v1", "--untracked-files=no")
    if dirty:
        raise PreflightError("DIRTY_TRACKED_INPUTS: commit the exact payload before preflight")
    report_dir.mkdir(parents=True)
    environment = dict(os.environ)
    environment.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0")
    recorder = Recorder(report_dir, environment)
    head = git(root, "rev-parse", "HEAD").decode().strip()
    receipt: dict[str, Any] = {
        "schema": "omega.windows-campaign.preflight.v1", "authority_effect": "None",
        "source_commit": head,
        "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "host": platform.platform(), "python": sys.version,
        "python_executable": sys.executable, "started_utc": utc_now(),
        "tracked_dirty": False, "status": "FAILED", "commands": recorder.records,
        "untracked_paths": git(root, "ls-files", "--others", "--exclude-standard", "-z").decode("utf-8").split("\0")[:-1],
        "nonclaims": ["Linux portability", "live providers", "campaign completion", "full test coverage"],
        "lockfiles": {},
        "runner_sha256": digest(Path(__file__).read_bytes()),
    }
    workspace = root / "omega_engine/crates_rs"
    lockfile = workspace / "Cargo.lock"
    if lockfile.is_file():
        receipt["lockfiles"]["omega_engine/crates_rs/Cargo.lock"] = digest(lockfile.read_bytes())
    try:
        installed = recorder.run("installed-toolchains", ["rustup", "toolchain", "list"], root).decode()
        active = environment.get("RUSTUP_TOOLCHAIN", "")
        if not active:
            probe = subprocess.run(["rustup", "show", "active-toolchain"], cwd=root, capture_output=True, check=False)
            active = probe.stdout.decode() if probe.returncode == 0 else ""
        environment["RUSTUP_TOOLCHAIN"] = select_toolchain(installed, active)
        receipt["toolchain"] = environment["RUSTUP_TOOLCHAIN"]
        receipt["rustc"] = recorder.run("rustc-version", ["rustc", "-vV"], workspace).decode()
        receipt["cargo"] = recorder.run("cargo-version", ["cargo", "--version"], workspace).decode()
        resolved_target = target_dir or (workspace / "target")
        environment["CARGO_TARGET_DIR"] = str(resolved_target.resolve())
        receipt["build_environment"] = {key: environment[key] for key in (
            "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG"
        )}
        recorder.run("native-build", ["cargo", "build", "--offline", "--locked", "-j", "1", "-p", "omega_symbol_game", "--bin", "omega_symbol_game"], workspace)
        binary = resolved_target / "debug/omega_symbol_game.exe"
        receipt["native_binary"] = {"path": str(binary), "sha256": digest(binary.read_bytes())}
        description = json.loads(recorder.run("host-description", [str(binary), "--describe"], workspace, timeout=30))
        def invoke(name: str, action: str, payload: Any) -> Any:
            request = json.dumps({"schema_version": "omega.symbol-game.runtime-request.v1", "action": action, "payload": payload}).encode()
            return json.loads(recorder.run(name, [str(binary), "invoke"], workspace, stdin=request, timeout=30))
        positive = invoke("positive-parser", "parse_unified_diff", "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1,1 +1,1 @@\n-old\n+new\n")
        negative = invoke("negative-dispatch", "campaign_unknown_action", {})
        validate_smoke(description, positive, negative)
        if git(root, "status", "--porcelain=v1", "--untracked-files=no") or git(root, "rev-parse", "HEAD").decode().strip() != head:
            raise PreflightError("SOURCE_CHANGED_DURING_VERIFICATION")
        receipt["status"] = "PASS"
        receipt["checks"] = {"collected": 3, "executed": 3, "passed": 3}
    except (PreflightError, ValueError, OSError) as error:
        receipt["error"] = str(error)
    finally:
        receipt["finished_utc"] = utc_now()
        (report_dir / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"status": receipt["status"], "receipt": str(report_dir / "receipt.json"), "error": receipt.get("error")}), flush=True)
    return 0 if receipt["status"] == "PASS" else 1


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--report-dir", type=Path, required=True)
    parser.add_argument("--target-dir", type=Path)
    args = parser.parse_args(argv)
    try:
        return run_preflight(args.repository.resolve(), args.report_dir.resolve(), target_dir=args.target_dir.resolve() if args.target_dir else None)
    except PreflightError as error:
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
