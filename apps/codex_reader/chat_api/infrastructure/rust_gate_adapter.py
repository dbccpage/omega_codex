"""Sovereign Rust dag_v2_gate subprocess adapter implementing RustGateVerifierPort."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile
from typing import Any

from ..domain.v2_models import ApiError, ApiErrorCode, Err, Ok, Result


class SubprocessRustGateAdapter:
    """Invokes compiled Rust `dag_v2_gate` (or `cargo run --offline`) and fails closed on errors."""

    def __init__(
        self,
        v2_root: Path,
        repo_root: Path,
        binary_path: Path | None = None,
        scratch_dir: Path | None = None,
    ) -> None:
        self._v2_root = Path(v2_root)
        self._repo_root = Path(repo_root)
        self._binary_path = Path(binary_path) if binary_path else self._discover_binary()
        self._scratch_dir = Path(scratch_dir) if scratch_dir else None

    def _discover_binary(self) -> Path | None:
        fallback_root = Path(__file__).resolve().parents[4]
        roots = (self._repo_root,) if self._repo_root == fallback_root else (self._repo_root, fallback_root)
        for root in roots:
            for rel in (
                "code/rust/target/release/dag_v2_gate.exe",
                "code/rust/target/release/dag_v2_gate",
                "code/rust/target/debug/dag_v2_gate.exe",
                "code/rust/target/debug/dag_v2_gate",
            ):
                cand = root / rel
                if cand.is_file():
                    return cand
        return None

    def _build_command(self, proposal_path: Path) -> list[str]:
        fallback_root = Path(__file__).resolve().parents[4]
        cargo_manifest = self._repo_root / "code" / "rust" / "Cargo.toml"
        if not cargo_manifest.is_file():
            cargo_manifest = fallback_root / "code" / "rust" / "Cargo.toml"
        base = (
            [str(self._binary_path)]
            if self._binary_path is not None and self._binary_path.is_file()
            else [
                "cargo",
                "run",
                "--offline",
                "--locked",
                "--manifest-path",
                str(cargo_manifest),
                "-p",
                "checks_g03",
                "--bin",
                "dag_v2_gate",
                "--",
            ]
        )
        return [
            *base,
            "verify",
            "--root",
            str(self._v2_root),
            "--repo-root",
            str(self._repo_root),
            "--proposal",
            str(proposal_path),
            "--mode",
            "strict",
            "--json",
        ]

    def verify_proposal(self, proposal_payload: dict[str, Any]) -> Result[dict[str, Any], ApiError]:
        if self._scratch_dir is not None:
            self._scratch_dir.mkdir(parents=True, exist_ok=True)
            tmp_ctx = tempfile.TemporaryDirectory(prefix="dag_v2_gate_", dir=str(self._scratch_dir))
        else:
            tmp_ctx = tempfile.TemporaryDirectory(prefix="dag_v2_gate_")

        with tmp_ctx as tmp:
            prop_path = Path(tmp) / "proposal.json"
            prop_path.write_text(json.dumps(proposal_payload, indent=2, sort_keys=True), encoding="utf-8")
            cmd = self._build_command(prop_path)
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=str(self._repo_root),
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
            except (OSError, subprocess.SubprocessError) as exc:
                return Err(
                    ApiError(
                        ApiErrorCode.INTERNAL_ERROR,
                        f"Failed to execute sovereign dag_v2_gate: {exc}",
                        500,
                    )
                )

        raw_out = proc.stdout.strip()
        if not raw_out:
            return Err(
                ApiError(
                    ApiErrorCode.INTERNAL_ERROR,
                    f"dag_v2_gate produced empty output (exit={proc.returncode}): {proc.stderr.strip()}",
                    500,
                )
            )
        try:
            receipt = json.loads(raw_out)
        except json.JSONDecodeError as exc:
            return Err(
                ApiError(
                    ApiErrorCode.INTERNAL_ERROR,
                    f"dag_v2_gate emitted invalid JSON (exit={proc.returncode}): {exc}",
                    500,
                )
            )
        if not isinstance(receipt, dict) or "status" not in receipt:
            return Err(
                ApiError(
                    ApiErrorCode.INTERNAL_ERROR,
                    "dag_v2_gate output missing required 'status' field",
                    500,
                )
            )
        return Ok(receipt)
