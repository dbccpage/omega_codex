"""Sequential clean-source baseline runner; failures remain explicit evidence.

Run this file directly so its stdlib-only coordinator can audit a different
clean checkout without importing production modules from the harness checkout.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

import tomllib


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def now():
    return datetime.now(timezone.utc).isoformat()


def safe_environment():
    environment = dict(os.environ)
    removed = []
    for name in tuple(environment):
        if re.search(r"API.?KEY|TOKEN|SECRET|PASSWORD|CREDENTIAL", name, re.I):
            removed.append(name)
            del environment[name]
    environment.update(
        PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", PYTHONIOENCODING="utf-8",
        OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
        CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
        RUST_TEST_THREADS="1", RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
    )
    return environment, sorted(removed)


def execute_bounded(argv, cwd, environment, timeout=1800):
    """Timeout cleanup is limited to the process tree launched by this call."""
    process = subprocess.Popen(argv, cwd=cwd, env=environment,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        out, err = process.communicate(timeout=timeout)
        return process.returncode, out, err, "EXITED"
    except subprocess.TimeoutExpired:
        cleanup_out = b""
        cleanup_err = b""
        state = "TIMEOUT"
        if os.name == "nt":
            cleanup = subprocess.run(
                ["taskkill.exe", "/PID", str(process.pid), "/T", "/F"],
                capture_output=True, timeout=30, check=False,
            )
            cleanup_out = cleanup.stdout or b""
            cleanup_err = cleanup.stderr or b""
            if cleanup.returncode and process.poll() is None:
                state = "TIMEOUT_CLEANUP_FAILED"
        else:
            process.kill()
        try:
            out, err = process.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            out = b""
            err = b"OWNED_PROCESS_STILL_RUNNING_AFTER_TIMEOUT\n"
            state = "TIMEOUT_CLEANUP_FAILED"
        timeout_note = f"\nAUDIT_TIMEOUT_SECONDS:{timeout}\n".encode()
        if cleanup_out:
            out += b"\nAUDIT_CLEANUP_STDOUT:\n" + cleanup_out
        if cleanup_err:
            err += b"\nAUDIT_CLEANUP_STDERR:\n" + cleanup_err
        return 124, out + timeout_note, err, state


def cargo_job_argv(cargo: Path, package: str, test_filter: str | None = None) -> list[str]:
    argv = [
        str(cargo),
        "test",
        "--offline",
        "--locked",
        "--no-fail-fast",
        "-j",
        "1",
        "-p",
        package,
    ]
    if test_filter:
        argv.append(test_filter)
    return argv


def _require_cargo_selection(root, source, selections, cargo, target) -> None:
    if cargo is None or not cargo.is_file() or target is None:
        raise ValueError("CONFIGURED_CARGO_AND_EXTERNAL_TARGET_REQUIRED")
    if target.resolve().is_relative_to(root):
        raise ValueError("CARGO_TARGET_MUST_BE_EXTERNAL")
    workspace = tomllib.loads(git(root, "show", f"{source}:omega_engine/crates_rs/Cargo.toml").decode())
    packages = {
        tomllib.loads(git(root, "show", f"{source}:omega_engine/crates_rs/{member}/Cargo.toml").decode())["package"]["name"]
        for member in workspace["workspace"]["members"]
    }
    if not set(selections) <= packages:
        raise ValueError("UNKNOWN_WORKSPACE_PACKAGE")


def _require_baseline_preflight(root, output, kind, selections, cargo, target, timeout_seconds):
    root, output = root.resolve(), output.resolve()
    if output.exists() or output.is_relative_to(root):
        raise ValueError("NEW_EXTERNAL_OUTPUT_REQUIRED")
    initial = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    if initial:
        raise ValueError("CLEAN_SUBJECT_REQUIRED")
    source = git(root, "rev-parse", "HEAD").decode().strip()
    paths = {p.decode() for p in git(root, "ls-tree", "-r", "--name-only", "-z", source).split(b"\0") if p}
    if not selections or len(selections) != len(set(selections)):
        raise ValueError("EXPLICIT_NONEMPTY_UNIQUE_SELECTION_REQUIRED")
    if type(timeout_seconds) is not int or not 1 <= timeout_seconds <= 1800:
        raise ValueError("TIMEOUT_SECONDS_MUST_BE_1_TO_1800")
    if kind == "python" and any(p not in paths or not p.endswith(".py") for p in selections):
        raise ValueError("EXPLICIT_TRACKED_PYTHON_FILES_REQUIRED")
    if kind == "cargo":
        _require_cargo_selection(root, source, selections, cargo, target)
    return root, output, source, paths


def _baseline_environment(kind, target):
    environment, removed = safe_environment()
    environment["PATH"] = str(Path(sys.executable).parent) + os.pathsep + environment.get("PATH", "")
    if target:
        environment["CARGO_TARGET_DIR"] = str(target.resolve())
    # Only this standalone audit-module directory is added; subject imports
    # still resolve to the clean baseline, not to the harness checkout.
    if kind == "python":
        environment["PYTHONPATH"] = str(Path(__file__).resolve().parent)
        environment["PYTEST_ADDOPTS"] = "-p red_team_socket_guard"
    return environment, removed


def _record_tool_versions(report, cargo, environment) -> None:
    report["tool_versions"] = {}
    for label, executable, arguments in (
        ("cargo", cargo, ["--version"]),
        ("rustc", cargo.with_name("rustc.exe"), ["-vV"]),
    ):
        tool = subprocess.run([str(executable), *arguments], env=environment,
                              capture_output=True, timeout=30, check=False)
        report["tool_versions"][label] = {
            "exit_code": tool.returncode, "stdout": tool.stdout.decode(errors="replace"),
            "stderr": tool.stderr.decode(errors="replace"),
        }


def _baseline_report(
    root, source, paths, kind, selections, timeout_seconds, removed, environment,
    cargo_test_filter, cargo,
):
    report = {
        "schema": "omega.system-red-team.baseline.v1", "authority_effect": "None",
        "source_commit": source, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
        "source_clean_before": True, "coordinator_sha256": digest(Path(__file__).read_bytes()),
        "kind": kind, "selection": selections, "commands": [], "started_utc": now(),
        "command_timeout_seconds": timeout_seconds,
        "removed_secret_environment_names": removed,
        "environment_controls": {k: environment[k] for k in (
            "PYTHONDONTWRITEBYTECODE", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
            "MKL_NUM_THREADS", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG",
            "RUST_TEST_THREADS", "RUSTUP_TOOLCHAIN"
        )},
        "lockfiles": {p: digest(git(root, "show", f"{source}:{p}")) for p in sorted(paths)
                      if Path(p).name in {"Cargo.lock", "package-lock.json", "bun.lock"}},
        "status": "IN_PROGRESS",
    }
    if kind == "cargo" and cargo_test_filter:
        report["cargo_test_filter"] = cargo_test_filter
    if kind == "cargo":
        _record_tool_versions(report, cargo, environment)
    else:
        report["socket_guard_sha256"] = digest(Path(__file__).with_name("red_team_socket_guard.py").read_bytes())
        report["network_nonclaim"] = "Reviewed Python fixtures only; no arbitrary-code or child-process sandbox claim."
    return report


def _save_baseline(output, report) -> None:
    (output / "baseline.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def _python_baseline_jobs(root, output, selections):
    jobs = []
    for i in range(0, len(selections), 3):
        batch = selections[i:i + 3]
        name = f"python-{i // 3:04}"
        jobs.append((name, [
            sys.executable, "-B", "-m",
            "anomalon.omega_engine.operations.use_cases.verification.windows_python_campaign_batch",
            "--root", str(root), "--report-dir", str(output / (name + "-receipt")),
            "--basetemp", str(output / (name + "-temp")), *batch,
        ], root))
    return jobs


def _cargo_baseline_jobs(root, selections, cargo, target, cargo_test_filter):
    if cargo is None or not cargo.is_file() or target is None:
        raise ValueError("CONFIGURED_CARGO_AND_EXTERNAL_TARGET_REQUIRED")
    return [(name, cargo_job_argv(cargo, name, cargo_test_filter),
             root / "omega_engine/crates_rs")
            for name in selections]


def _attach_cargo_test_record(record, out, err) -> None:
    text = out.decode("utf-8", errors="replace")
    record["test_results"] = [
        {"name": m.group(1), "status": m.group(2)}
        for m in re.finditer(r"(?m)^test (.+?) \.\.\. (ok|FAILED|ignored)$", text)
    ]
    record["suite_summaries"] = re.findall(r"(?m)^test result:.*$", text)
    record["compile_failure"] = "could not compile" in err.decode("utf-8", errors="replace")


def _attach_python_receipt(output, name, record) -> None:
    receipt = output / (name + "-receipt") / "receipt.json"
    if receipt.is_file():
        payload = json.loads(receipt.read_bytes())
        record["receipt_sha256"] = digest(receipt.read_bytes())
        record["counts"] = payload.get("pytest", {}).get("counts")
        record["failure_reasons"] = payload.get("failure_reasons")


def _store_command_logs(output, name, record, out, err) -> None:
    for suffix, raw in (("stdout", out), ("stderr", err)):
        (output / f"{name}.{suffix}.log").write_bytes(raw)
        record[suffix + "_sha256"] = digest(raw)


def _execute_one_baseline_job(
    root, output, kind, environment, timeout_seconds, report, jobs, number, name, argv, cwd,
) -> None:
    if git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all"):
        report["status"] = "SOURCE_CHANGED"
        _save_baseline(output, report)
        raise ValueError("SUBJECT_CHANGED")
    record = {"name": name, "argv": argv, "cwd": str(cwd), "started_utc": now(),
              "state": "RUNNING"}
    report["commands"].append(record)
    _save_baseline(output, report)
    print(f"RUN {kind} {number + 1}/{len(jobs)} {name}", flush=True)
    try:
        code, out, err, record["state"] = execute_bounded(
            argv, cwd, environment, timeout=timeout_seconds
        )
    except OSError as error:
        code, out, err = None, b"", str(error).encode()
        record["state"] = "PRODUCER_UNAVAILABLE"
    _store_command_logs(output, name, record, out, err)
    record.update(exit_code=code, finished_utc=now())
    if kind == "cargo":
        _attach_cargo_test_record(record, out, err)
    else:
        _attach_python_receipt(output, name, record)
    _save_baseline(output, report)
    print(f"EXIT {name}: {code} ({record['state']})", flush=True)


def _execute_baseline_jobs(root, output, kind, environment, timeout_seconds, jobs, report) -> None:
    for number, (name, argv, cwd) in enumerate(jobs):
        _execute_one_baseline_job(
            root, output, kind, environment, timeout_seconds, report, jobs,
            number, name, argv, cwd,
        )


def run(
    root,
    output,
    kind,
    selections,
    *,
    cargo=None,
    target=None,
    timeout_seconds=1800,
    cargo_test_filter=None,
):
    root, output, source, paths = _require_baseline_preflight(
        root, output, kind, selections, cargo, target, timeout_seconds
    )
    output.mkdir(parents=True)
    environment, removed = _baseline_environment(kind, target)
    report = _baseline_report(
        root, source, paths, kind, selections, timeout_seconds, removed, environment,
        cargo_test_filter, cargo,
    )
    _save_baseline(output, report)
    if kind == "cargo":
        jobs = _cargo_baseline_jobs(root, selections, cargo, target, cargo_test_filter)
    else:
        jobs = _python_baseline_jobs(root, output, selections)
    _execute_baseline_jobs(root, output, kind, environment, timeout_seconds, jobs, report)
    report["source_clean_after"] = not git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    report["source_unchanged"] = source == git(root, "rev-parse", "HEAD").decode().strip()
    report["status"] = "EXECUTED_WITH_FINDINGS" if any(
        r["exit_code"] != 0 for r in report["commands"]
    ) else "EXECUTED"
    if not report["source_clean_after"] or not report["source_unchanged"]:
        report["status"] = "SOURCE_CHANGED"
    report["finished_utc"] = now()
    _save_baseline(output, report)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--kind", choices=("python", "cargo"), required=True)
    parser.add_argument("--select", action="append", default=[])
    parser.add_argument("--selection-file", type=Path,
                        help="JSON array of explicit tracked test paths or package names")
    parser.add_argument("--cargo", type=Path)
    parser.add_argument("--target", type=Path)
    parser.add_argument("--timeout-seconds", type=int, default=1800)
    parser.add_argument("--cargo-test-filter")
    args = parser.parse_args(argv)
    selection = args.select + (json.loads(args.selection_file.read_bytes()) if args.selection_file else [])
    result = run(
        args.root,
        args.output,
        args.kind,
        selection,
        cargo=args.cargo,
        target=args.target,
        timeout_seconds=args.timeout_seconds,
        cargo_test_filter=args.cargo_test_filter,
    )
    return 0 if result["status"] == "EXECUTED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
