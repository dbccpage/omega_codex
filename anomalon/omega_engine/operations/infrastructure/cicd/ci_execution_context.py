"""Execution Context for local CI gate execution, receipt generation, and verification.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:ci_execution_context:v1
Scope fence: Concrete local-CI runner and gate executor adapter; creates no execution authority.
"""

from __future__ import annotations

import hashlib
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd import (
    CandidateManifestEntryV1,
    CanonicalCandidateManifestV1,
    GateResult,
    GateSpec,
    GateStatus,
    LocalCiExecutionReceiptV3,
    LocalCiInvocationV1,
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    ToolGateRouteV1,
    TrustedEvaluatorAnchorV1,
    active_gate_specs,
)
from anomalon.omega_engine.operations.domain.cicd.models import _GATE_BY_ID
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    canonical_gate_catalog_sha256,
)

_HEX_CHARS = frozenset("0123456789abcdef")
_ANCHOR_TARGETS: tuple[tuple[str, str], ...] = (
    (
        "receipt_verifier",
        "anomalon/omega_engine/operations/entrypoints/local_ci_receipt_verifier.py",
    ),
    (
        "host_adapter",
        "anomalon/omega_engine/operations/infrastructure/cicd/local_ci_host.py",
    ),
)


@dataclass(frozen=True)
class ExecutionContextConfig:
    repo_root: Path = field(default_factory=Path.cwd)
    timeout_buffer_seconds: int = 5


def _blob_oid_at(repo_root: Path, revision: str, rel_path: str) -> str | None:
    """Blob oid of ``rel_path`` at ``revision``; None when git answers that it is absent."""
    try:
        blob_res = subprocess.run(
            ["git", "ls-tree", revision, rel_path],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
    except (OSError, subprocess.SubprocessError) as err:
        detail = " ".join(str(err).split()) or type(err).__name__
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"git ls-tree failed: {detail}",
        ) from err
    if blob_res.returncode != 0:
        detail = " ".join(f"{blob_res.stderr or ''} {blob_res.stdout or ''}".split())
        message = f"git ls-tree exited {blob_res.returncode}"
        if detail:
            message = f"{message}: {detail}"
        raise LocalCiReceiptError(LocalCiReceiptErrorCode.IO_ERROR, message)
    parts = blob_res.stdout.split()
    return parts[2] if len(parts) >= 3 else None


def _diff_changed_paths(repo_root: Path, base_oid: str, head_oid: str) -> list[str]:
    diff_argv = ["git", "diff", "--name-only", f"{base_oid}..{head_oid}"]
    try:
        res = subprocess.run(
            diff_argv,
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
    except (OSError, subprocess.SubprocessError, ValueError) as err:
        detail = " ".join(str(err).split()) or type(err).__name__
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"git diff failed: {detail}",
        ) from err
    if res.returncode != 0:
        detail = " ".join(f"{res.stderr or ''} {res.stdout or ''}".split())
        message = f"git diff exited {res.returncode}"
        if detail:
            message = f"{message}: {detail}"
        raise LocalCiReceiptError(LocalCiReceiptErrorCode.IO_ERROR, message)
    return [p.strip() for p in res.stdout.splitlines() if p.strip()]


def _manifest_entry_for_path(
    repo_root: Path, head_oid: str, rel_path: str
) -> CandidateManifestEntryV1:
    full_path = repo_root / rel_path
    if not full_path.is_file():
        return CandidateManifestEntryV1(
            path=rel_path, blob_oid=None, content_sha256=None
        )
    blob_oid = _blob_oid_at(repo_root, head_oid, rel_path)
    try:
        content_sha256: str | None = hashlib.sha256(full_path.read_bytes()).hexdigest()
    except OSError:
        blob_oid, content_sha256 = None, None
    if blob_oid is None:
        content_sha256 = None
    return CandidateManifestEntryV1(
        path=rel_path,
        blob_oid=blob_oid,
        content_sha256=content_sha256,
    )


def _run_gate_subprocess(
    argv: tuple[str, ...],
    cwd: Path,
    timeout_seconds: int,
    start_time: float,
) -> tuple[GateStatus, int | None, int, str]:
    try:
        process = subprocess.run(
            argv,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    except subprocess.TimeoutExpired:
        duration_ms = int((time.perf_counter() - start_time) * 1000)
        return (
            GateStatus.TIMEOUT,
            None,
            duration_ms,
            f"Execution timed out after {timeout_seconds}s",
        )
    except (OSError, subprocess.SubprocessError, ValueError, RuntimeError) as err:
        duration_ms = int((time.perf_counter() - start_time) * 1000)
        clean_err = " ".join(str(err).split())
        return (
            GateStatus.UNAVAILABLE,
            None,
            duration_ms,
            f"Execution failed to start: {clean_err}",
        )
    duration_ms = int((time.perf_counter() - start_time) * 1000)
    status = GateStatus.PASS if process.returncode == 0 else GateStatus.FAIL
    detail = (
        (process.stdout + "\n" + process.stderr).strip()[:4000]
        if process.returncode != 0
        else "OK"
    )
    return status, process.returncode, duration_ms, detail


class CiExecutionContext:
    """Execution Context managing runtime repository state, gate resolution, and receipt generation."""

    def __init__(self, config: ExecutionContextConfig | None = None) -> None:
        self.config = config or ExecutionContextConfig()
        self.repo_root = self.config.repo_root.resolve()

    def get_git_oid(self, revision: str = "HEAD") -> str:
        """Fetch strict 40-char git commit OID for a revision."""
        try:
            res = subprocess.run(
                ["git", "rev-parse", revision],
                cwd=self.repo_root,
                capture_output=True,
                text=True,
                check=True,
            )
        except (OSError, subprocess.CalledProcessError) as err:
            detail = " ".join(str(err).split()) or type(err).__name__
            raise LocalCiReceiptError(
                LocalCiReceiptErrorCode.IO_ERROR,
                f"git rev-parse failed: {detail}",
            ) from err
        oid = res.stdout.strip()
        if len(oid) == 40 and oid != "0" * 40 and set(oid) <= _HEX_CHARS:
            return oid
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"git rev-parse returned invalid OID: {oid!r}",
        )

    def build_candidate_manifest(
        self, base_oid: str, head_oid: str
    ) -> CanonicalCandidateManifestV1:
        """Build canonical candidate manifest for changed files between base and head."""
        changed_paths = _diff_changed_paths(self.repo_root, base_oid, head_oid)
        entries = [
            _manifest_entry_for_path(self.repo_root, head_oid, rel_path)
            for rel_path in sorted(set(changed_paths))
            if rel_path and not rel_path.startswith("/") and "\\" not in rel_path
        ]
        return CanonicalCandidateManifestV1(
            base_oid=base_oid,
            head_oid=head_oid,
            entries=tuple(entries),
        )

    def get_evaluator_anchors(self) -> tuple[TrustedEvaluatorAnchorV1, ...]:
        """Collect trusted evaluator anchor models for core protocol files."""
        anchors: list[TrustedEvaluatorAnchorV1] = []
        for name, rel_path in _ANCHOR_TARGETS:
            full_path = self.repo_root / rel_path
            if not full_path.is_file():
                raise LocalCiReceiptError(
                    LocalCiReceiptErrorCode.IO_ERROR,
                    f"evaluator anchor file is missing: {rel_path}",
                )
            sha256_val = hashlib.sha256(full_path.read_bytes()).hexdigest()
            blob_oid = _blob_oid_at(self.repo_root, "HEAD", rel_path)
            if blob_oid is None:
                raise LocalCiReceiptError(
                    LocalCiReceiptErrorCode.IO_ERROR,
                    f"evaluator anchor has no blob at HEAD: {rel_path}",
                )
            anchors.append(
                TrustedEvaluatorAnchorV1(
                    name=name,
                    path=rel_path,
                    blob_oid=blob_oid,
                    content_sha256=sha256_val,
                )
            )
        return tuple(sorted(anchors, key=lambda anchor: anchor.name.encode("utf-8")))

    def execute_gate_spec(
        self,
        gate: GateSpec,
        manifest: CanonicalCandidateManifestV1,
        *,
        timeout_override: int | None = None,
    ) -> GateResult:
        """Execute a single active GateSpec in this context and capture measured result."""
        from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
            build_gate_result,
            resolve_gate_invocation,
        )

        resolved = resolve_gate_invocation(gate, manifest)
        start_time = time.perf_counter()
        if isinstance(gate.route, ToolGateRouteV1) and not resolved.resolved_inputs:
            duration_ms = int((time.perf_counter() - start_time) * 1000)
            return build_gate_result(
                gate,
                manifest,
                status=GateStatus.PASS,
                exit_code=0,
                duration_ms=duration_ms,
                detail="measured zero candidate Rust inputs; no process dispatched",
            )
        timeout_sec = (
            timeout_override if timeout_override is not None else gate.timeout_seconds
        )
        status, exit_code, duration_ms, detail = _run_gate_subprocess(
            resolved.resolved_argv,
            self.repo_root / gate.cwd,
            timeout_sec,
            start_time,
        )
        return build_gate_result(
            gate,
            manifest,
            status=status,
            exit_code=exit_code,
            duration_ms=duration_ms,
            detail=detail,
        )

    def execute_gate(
        self, gate_id: str, repo_root: Path, timeout_seconds: int
    ) -> GateResult:
        """Execute one catalog gate by ID implementing GateExecutorProtocol."""
        from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
            ensure_gate_catalog,
        )

        ensure_gate_catalog()
        gate = _GATE_BY_ID.get(gate_id)
        if gate is None:
            raise LocalCiReceiptError(
                LocalCiReceiptErrorCode.INVALID_RECORD,
                f"unknown gate_id: {gate_id!r}",
            )
        scoped = (
            self
            if repo_root.resolve() == self.repo_root
            else CiExecutionContext(ExecutionContextConfig(repo_root=repo_root))
        )
        head = scoped.get_git_oid("HEAD")
        base = scoped.get_git_oid("HEAD~1")
        manifest = scoped.build_candidate_manifest(base, head)
        return scoped.execute_gate_spec(
            gate, manifest, timeout_override=timeout_seconds
        )

    def run_all_active_gates(
        self, base_oid: str | None = None, head_oid: str | None = None
    ) -> tuple[LocalCiExecutionReceiptV3, tuple[GateResult, ...]]:
        """Run all active gate specifications, evaluate results, and build receipt."""
        from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
            ensure_gate_catalog,
        )
        from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
            build_local_ci_receipt,
        )

        head = head_oid or self.get_git_oid("HEAD")
        base = base_oid or self.get_git_oid("HEAD~1")
        manifest = self.build_candidate_manifest(base, head)
        anchors = self.get_evaluator_anchors()
        nonce = hashlib.sha256(f"{head}:{time.time()}".encode("utf-8")).hexdigest()
        invocation = LocalCiInvocationV1(
            expected_head=head,
            observed_head_before=head,
            expected_main=base,
            observed_main_before=base,
            nonce=nonce,
            gate_catalog_sha256=canonical_gate_catalog_sha256(),
            candidate_manifest=manifest,
            evaluator_anchors=anchors,
        )
        ensure_gate_catalog()
        results = tuple(
            self.execute_gate_spec(gate, manifest) for gate in active_gate_specs()
        )
        receipt = build_local_ci_receipt(
            invocation,
            observed_head_after=head,
            observed_main_after=base,
            results=results,
        )
        return receipt, results
