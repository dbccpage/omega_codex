"""Bounded catalog process execution adapter for local CI."""

from __future__ import annotations

import ctypes
import os
import signal
import subprocess
import sys
import time
from pathlib import Path, PurePosixPath
from typing import Final

from anomalon.omega_engine.operations.domain.cicd import (
    CanonicalCandidateManifestV1,
    GateResult,
    GateSpec,
    GateStatus,
    LocalCiReceiptErrorCode,
    PythonGateRouteV1,
    QuarantinedGateRouteV1,
    ResolvedGateInvocationV1,
    ToolGateRouteV1,
    active_gate_specs,
)
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_repository import (
    _GitRepository,
    _worktree_path,
)
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_runtime import (
    _base_process_environment,
    _refuse,
    _resolve_trusted_host_executable,
    _same_path,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    build_gate_result,
    resolve_gate_invocation,
)

_AGGREGATE_TIMEOUT_SECONDS: Final = 3600

# The wrapper cannot dispatch the gate until the parent assigns its job.
_WINDOWS_GATE_WRAPPER: Final = (
    "import sys\n"
    "if sys.stdin.buffer.read(1) != b'1': raise SystemExit(125)\n"
    "import subprocess, ctypes\n"
    "code=subprocess.run(sys.argv[1:], stdin=subprocess.DEVNULL, check=False).returncode\n"
    "ctypes.windll.kernel32.ExitProcess(ctypes.c_uint32(code))\n"
)


class _WindowsGateJob:
    """Own every descendant, including children whose immediate parent exits."""

    def __init__(self) -> None:
        from ctypes import wintypes

        class BasicLimits(ctypes.Structure):
            _fields_ = [
                ("process_time", ctypes.c_int64),
                ("job_time", ctypes.c_int64),
                ("flags", wintypes.DWORD),
                ("min_working_set", ctypes.c_size_t),
                ("max_working_set", ctypes.c_size_t),
                ("active_processes", wintypes.DWORD),
                ("affinity", ctypes.c_size_t),
                ("priority", wintypes.DWORD),
                ("scheduling", wintypes.DWORD),
            ]

        class ExtendedLimits(ctypes.Structure):
            _fields_ = [
                ("basic", BasicLimits),
                ("io_counters", ctypes.c_uint64 * 6),
                ("process_memory", ctypes.c_size_t),
                ("job_memory", ctypes.c_size_t),
                ("peak_process_memory", ctypes.c_size_t),
                ("peak_job_memory", ctypes.c_size_t),
            ]

        self.api = ctypes.WinDLL("kernel32", use_last_error=True)
        signatures = (
            ("CreateJobObjectW", [ctypes.c_void_p, wintypes.LPCWSTR], wintypes.HANDLE),
            (
                "SetInformationJobObject",
                [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD],
                wintypes.BOOL,
            ),
            ("AssignProcessToJobObject", [wintypes.HANDLE, wintypes.HANDLE], wintypes.BOOL),
            ("CloseHandle", [wintypes.HANDLE], wintypes.BOOL),
        )
        for name, arguments, result in signatures:
            function = getattr(self.api, name)
            function.argtypes = arguments
            function.restype = result
        self.handle = self.api.CreateJobObjectW(None, None)
        if not self.handle:
            raise ctypes.WinError(ctypes.get_last_error())
        limits = ExtendedLimits()
        limits.basic.flags = 0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        if not self.api.SetInformationJobObject(
            self.handle, 9, ctypes.byref(limits), ctypes.sizeof(limits)
        ):
            error = ctypes.WinError(ctypes.get_last_error())
            self.close()
            raise error

    def assign(self, process: subprocess.Popen[bytes]) -> None:
        if not self.api.AssignProcessToJobObject(self.handle, int(process._handle)):
            raise ctypes.WinError(ctypes.get_last_error())

    def close(self) -> None:
        if self.handle:
            handle, self.handle = self.handle, None
            if not self.api.CloseHandle(handle):
                raise ctypes.WinError(ctypes.get_last_error())


def _terminate_owned_tree(job: _WindowsGateJob | None, process: subprocess.Popen[bytes]) -> None:
    if job is not None:
        job.close()
    else:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass


def _run_bounded_process(
    batch: list[str], *, cwd: Path, timeout: float
) -> subprocess.CompletedProcess[bytes]:
    """Reap the owned tree on timeout, failure, success or parent interruption."""

    deadline = time.monotonic() + timeout
    job = _WindowsGateJob() if os.name == "nt" else None
    process = None
    try:
        command = (
            [sys.executable, "-I", "-S", "-B", "-c", _WINDOWS_GATE_WRAPPER, *batch]
            if job is not None
            else batch
        )
        process = subprocess.Popen(
            command,
            stdin=subprocess.PIPE if job is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=cwd,
            env=_execution_environment(),
            start_new_session=job is None,
        )
        if job is not None:
            job.assign(process)
        handshake = b"1" if job is not None else None
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise subprocess.TimeoutExpired(batch, timeout)
            try:
                stdout, stderr = process.communicate(input=handshake, timeout=min(remaining, 0.1))
                break
            except subprocess.TimeoutExpired:
                handshake = None
                if time.monotonic() >= deadline:
                    raise
                if process.poll() is not None:
                    # Pipe EOF can be held by an orphan after its leader exits.
                    # Observe the exit within the original deadline, stop that
                    # owned tree promptly, then drain without extending it.
                    _terminate_owned_tree(job, process)
        return subprocess.CompletedProcess(batch, process.returncode, stdout, stderr)
    finally:
        try:
            if process is not None:
                _terminate_owned_tree(job, process)
            elif job is not None:
                job.close()
        finally:
            if process is not None:
                if process.poll() is None:
                    process.kill()
                # Join pipe readers as well as the leader after tree teardown.
                process.communicate(timeout=10)


def _execution_environment() -> dict[str, str]:
    """Build a credential-free, bypass-free environment for catalog gates."""

    return _base_process_environment()


def _trusted_evaluator_root() -> Path:
    """Checkout that supplied this running evaluator, not the candidate cwd."""

    return Path(__file__).resolve().parents[3]


# -I keeps the candidate cwd and script directory off sys.path, so a root
# sitecustomize.py cannot run during startup. -S is omitted: catalog gates
# import interpreter site-packages, and -I already disables the user site.
_ISOLATED_PYTHON_LAUNCHER: Final = (
    "import importlib.util, os, sys\n"
    "from pathlib import Path\n"
    "trusted = Path(sys.argv[1]).resolve()\n"
    "mode, target, payload = sys.argv[2], sys.argv[3], sys.argv[4:]\n"
    "candidate = Path.cwd().resolve()\n"
    "os.environ['OMEGA_TRUSTED_EVALUATOR_ROOT'] = str(trusted)\n"
    "def drop(entry):\n"
    "    if entry in ('', '.'):\n"
    "        return True\n"
    "    try:\n"
    "        resolved = Path(entry).resolve()\n"
    "    except OSError:\n"
    "        return False\n"
    "    return trusted != candidate and resolved == candidate\n"
    "sys.path[:] = [entry for entry in sys.path if not drop(entry)]\n"
    "if str(trusted) not in sys.path:\n"
    "    sys.path.insert(0, str(trusted))\n"
    "import site\n"
    "site_paths = [site.getusersitepackages()]\n"
    "site_paths.extend(getattr(site, 'getsitepackages', lambda: [])())\n"
    "for entry in site_paths:\n"
    "    if not entry or entry in sys.path or not Path(entry).is_dir():\n"
    "        continue\n"
    "    if trusted != candidate and Path(entry).resolve() == candidate:\n"
    "        continue\n"
    "    sys.path.append(entry)\n"
    "host_tools = trusted / 'anomalon/omega_engine/operations/use_cases/cicd/host_tools.py'\n"
    "if not host_tools.is_file():\n"
    "    raise SystemExit(127)\n"
    "spec = importlib.util.spec_from_file_location(\n"
    "    'anomalon.omega_engine.operations.use_cases.cicd.host_tools', host_tools)\n"
    "if spec is None or spec.loader is None:\n"
    "    raise SystemExit(127)\n"
    "module = importlib.util.module_from_spec(spec)\n"
    "sys.modules['anomalon.omega_engine.operations.use_cases.cicd.host_tools'] = module\n"
    "sys.modules['omega_engine_operations.use_cases.cicd.host_tools'] = module\n"
    "sys.modules['host_tools'] = module\n"
    "spec.loader.exec_module(module)\n"
    "if mode == 'module':\n"
    "    import runpy\n"
    "    sys.argv = [target, *payload]\n"
    "    runpy.run_module(target, run_name='__main__', alter_sys=True)\n"
    "elif mode == 'script':\n"
    "    relative = Path(target)\n"
    "    if relative.is_absolute() or '..' in relative.parts:\n"
    "        raise SystemExit(127)\n"
    "    script = (candidate / relative).resolve()\n"
    "    try:\n"
    "        script.relative_to(candidate)\n"
    "    except ValueError:\n"
    "        raise SystemExit(127)\n"
    "    if script.is_symlink() or not script.is_file():\n"
    "        raise SystemExit(127)\n"
    "    trusted_dir = str(trusted.joinpath(*relative.parts).resolve().parent)\n"
    "    script_dir = str(script.parent)\n"
    "    if trusted != candidate:\n"
    "        sys.path[:] = [entry for entry in sys.path if entry != script_dir\n"
    "            and Path(entry).resolve() != script.parent]\n"
    "    if trusted_dir not in sys.path:\n"
    "        sys.path.insert(0, trusted_dir)\n"
    "    import runpy\n"
    "    sys.argv = [str(script), *payload]\n"
    "    runpy.run_path(str(script), run_name='__main__')\n"
    "else:\n"
    "    raise SystemExit(127)\n"
)


def _isolate_python_batch(batch: list[str]) -> list[str]:
    """Bind one Python gate to isolated startup and the trusted evaluator tree."""

    if len(batch) < 3 or batch[1] != "-B":
        raise _refuse("Python gate batch is not bound to sys.executable -B")
    payload = batch[2:]
    if not payload:
        raise _refuse("Python gate batch is missing its route arguments")
    if payload[0] == "-m":
        if len(payload) < 2 or not payload[1] or payload[1].startswith("."):
            raise _refuse("Python module gate is missing a module name")
        if "/" in payload[1] or "\\" in payload[1]:
            raise _refuse("Python module gate name is not a module")
        mode = "module"
        target = payload[1]
        rest = payload[2:]
    else:
        relative = PurePosixPath(payload[0])
        if (
            relative.is_absolute()
            or not relative.parts
            or ".." in relative.parts
            or "\\" in payload[0]
        ):
            raise _refuse("Python script gate path is not a repository-relative file")
        mode = "script"
        target = payload[0]
        rest = payload[1:]
    return [
        batch[0],
        "-I",
        "-X",
        "utf8",
        "-B",
        "-c",
        _ISOLATED_PYTHON_LAUNCHER,
        str(_trusted_evaluator_root()),
        mode,
        target,
        *rest,
    ]


def _duration_ms(start_ns: int) -> int:
    elapsed = time.monotonic_ns() - start_ns
    return max(0, elapsed // 1_000_000)


def _rustfmt_batches(argv: list[str], input_count: int) -> list[list[str]]:
    """Preserve every bound input while staying below Windows' argv limit."""
    prefix = argv[:-input_count]
    batches: list[list[str]] = []
    batch = list(prefix)
    for path in argv[-input_count:]:
        candidate = [*batch, path]
        if len(subprocess.list2cmdline(candidate).encode("utf-16-le")) // 2 > 24000:
            if batch == prefix:
                raise _refuse("single Rust input exceeds the dispatch command bound")
            batches.append(batch)
            batch = [*prefix, path]
            if len(subprocess.list2cmdline(batch).encode("utf-16-le")) // 2 > 24000:
                raise _refuse("single Rust input exceeds the dispatch command bound")
        else:
            batch = candidate
    if batch != prefix:
        batches.append(batch)
    return batches


def _tool_gate_batches(
    repository: _GitRepository,
    *,
    gate: GateSpec,
    manifest: CanonicalCandidateManifestV1,
    resolved: ResolvedGateInvocationV1,
    rustfmt_executable: str | None,
    start_ns: int,
) -> list[list[str]] | GateResult:
    """Resolve the supported tool route or return its zero-input result."""

    route = gate.route
    assert isinstance(route, ToolGateRouteV1)
    if route.tool_id != "rustfmt":
        raise _refuse(f"unsupported catalog tool: {route.tool_id}")
    resolved_inputs = resolved.resolved_inputs
    if not resolved_inputs:
        return build_gate_result(
            gate,
            manifest,
            status=GateStatus.PASS,
            exit_code=0,
            duration_ms=_duration_ms(start_ns),
            detail="measured zero candidate Rust inputs; no process dispatched",
        )
    executable = rustfmt_executable or _resolve_trusted_host_executable(
        "rustfmt",
        repository_root=repository.root,
        search_path=True,
        tool_id="rustfmt",
    )
    argv = [executable, *resolved.resolved_argv[1:]]
    return _rustfmt_batches(argv, len(resolved_inputs))


def _python_gate_batches(
    repository: _GitRepository,
    *,
    resolved: ResolvedGateInvocationV1,
    python_executable: str | None,
) -> list[list[str]]:
    """Bind a Python route to the already-running canonical interpreter."""

    resolved_argv = resolved.resolved_argv
    if resolved_argv[:2] != (sys.executable, "-B"):
        raise _refuse("Python gate resolution is not bound to sys.executable -B")
    executable = python_executable or _resolve_trusted_host_executable(
        sys.executable,
        repository_root=repository.root,
        search_path=False,
        tool_id="python",
    )
    if not _same_path(Path(executable), Path(sys.executable)):
        raise _refuse("trusted Python executable differs from sys.executable")
    return [[executable, *resolved_argv[1:]]]


def _resolve_gate_batches(
    repository: _GitRepository,
    *,
    gate: GateSpec,
    manifest: CanonicalCandidateManifestV1,
    resolved: ResolvedGateInvocationV1,
    python_executable: str | None,
    rustfmt_executable: str | None,
    start_ns: int,
) -> list[list[str]] | GateResult:
    """Resolve one discriminated gate route into exact process batches."""

    route = gate.route
    if isinstance(route, QuarantinedGateRouteV1):
        raise _refuse(
            f"quarantined gate cannot be dispatched: {gate.gate_id}",
            code=LocalCiReceiptErrorCode.QUARANTINED_ROUTE,
        )
    if isinstance(route, ToolGateRouteV1):
        return _tool_gate_batches(
            repository,
            gate=gate,
            manifest=manifest,
            resolved=resolved,
            rustfmt_executable=rustfmt_executable,
            start_ns=start_ns,
        )
    if isinstance(route, PythonGateRouteV1):
        return _python_gate_batches(
            repository,
            resolved=resolved,
            python_executable=python_executable,
        )
    raise _refuse("unsupported active gate route")


def _run_gate_batches(
    batches: list[list[str]], *, cwd: Path, deadline: float, timeout: float
) -> subprocess.CompletedProcess[bytes]:
    """Run bounded batches and return the first nonzero or final result."""

    completed: subprocess.CompletedProcess[bytes] | None = None
    for batch in batches:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise subprocess.TimeoutExpired(batch, timeout)
        completed = _run_bounded_process(batch, cwd=cwd, timeout=remaining)
        if completed.returncode != 0:
            return completed
    assert completed is not None
    return completed


def _process_detail(completed: subprocess.CompletedProcess[bytes]) -> str:
    prefix = f"catalog process exited with code {completed.returncode}"
    if completed.returncode == 0:
        return prefix
    # Escape controls/non-ASCII before truncation to preserve Detail's existing
    # canonical-text and 4096-character limits, even for hostile child output.
    stderr = ascii(completed.stderr.decode("utf-8", errors="replace"))[:1800].rstrip()
    stdout = ascii(completed.stdout.decode("utf-8", errors="replace"))[:1800].rstrip()
    return f"{prefix}; stderr={stderr}; stdout={stdout}"


def _run_active_gate(
    repository: _GitRepository,
    *,
    gate: GateSpec,
    manifest: CanonicalCandidateManifestV1,
    aggregate_deadline: float,
    python_executable: str | None = None,
    rustfmt_executable: str | None = None,
) -> GateResult:
    resolved = resolve_gate_invocation(gate, manifest)
    start_ns = time.monotonic_ns()
    remaining = aggregate_deadline - time.monotonic()
    if remaining <= 0:
        return build_gate_result(
            gate,
            manifest,
            status=GateStatus.TIMEOUT,
            exit_code=None,
            duration_ms=_duration_ms(start_ns),
            detail="aggregate deadline expired before dispatch",
        )
    timeout = min(float(gate.timeout_seconds), remaining)
    batches = _resolve_gate_batches(
        repository,
        gate=gate,
        manifest=manifest,
        resolved=resolved,
        python_executable=python_executable,
        rustfmt_executable=rustfmt_executable,
        start_ns=start_ns,
    )
    if isinstance(batches, GateResult):
        return batches
    cwd = repository.root if gate.cwd == "." else _worktree_path(repository.root, gate.cwd)
    if isinstance(gate.route, PythonGateRouteV1):
        batches = [_isolate_python_batch(batch) for batch in batches]
    deadline = min(aggregate_deadline, start_ns / 1_000_000_000 + timeout)
    try:
        completed = _run_gate_batches(
            batches,
            cwd=cwd,
            deadline=deadline,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return build_gate_result(
            gate,
            manifest,
            status=GateStatus.TIMEOUT,
            exit_code=None,
            duration_ms=_duration_ms(start_ns),
            detail="monotonic gate deadline expired; owned process tree terminated",
        )
    except OSError:
        return build_gate_result(
            gate,
            manifest,
            status=GateStatus.UNAVAILABLE,
            exit_code=None,
            duration_ms=_duration_ms(start_ns),
            detail="catalog process unavailable at dispatch",
        )
    status = GateStatus.PASS if completed.returncode == 0 else GateStatus.FAIL
    return build_gate_result(
        gate,
        manifest,
        status=status,
        exit_code=completed.returncode,
        duration_ms=_duration_ms(start_ns),
        detail=_process_detail(completed),
    )


def _execute_gate_catalog(
    repository: _GitRepository,
    *,
    manifest: CanonicalCandidateManifestV1,
) -> tuple[GateResult, ...]:
    from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )

    ensure_gate_catalog()
    active = active_gate_specs()
    timeout_sum = sum(gate.timeout_seconds for gate in active)
    if timeout_sum != 3570 or timeout_sum >= _AGGREGATE_TIMEOUT_SECONDS:
        raise _refuse("catalog timeout nesting no longer equals 3570 < 3600")
    python_executable = _resolve_trusted_host_executable(
        sys.executable,
        repository_root=repository.root,
        search_path=False,
        tool_id="python",
    )
    rustfmt_executable = None
    if any(entry.blob_oid is not None and entry.path.endswith(".rs") for entry in manifest.entries):
        rustfmt_executable = _resolve_trusted_host_executable(
            "rustfmt",
            repository_root=repository.root,
            search_path=True,
            tool_id="rustfmt",
        )
    deadline = time.monotonic() + _AGGREGATE_TIMEOUT_SECONDS
    results = tuple(
        _run_active_gate(
            repository,
            gate=gate,
            manifest=manifest,
            aggregate_deadline=deadline,
            python_executable=python_executable,
            rustfmt_executable=rustfmt_executable,
        )
        for gate in active
    )
    for result in results:
        if result.status is not GateStatus.PASS:
            # A refused receipt is not serialized. Retain the measured failure
            # before the strict receipt builder refuses; this is not acceptance.
            print(
                f"local_ci gate {result.gate_id}: {result.status.value}: {result.detail}",
                file=sys.stderr,
            )
    return results
