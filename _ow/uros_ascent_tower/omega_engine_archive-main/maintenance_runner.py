"""Trusted-host maintenance runner (OS/subprocess boundary).

Accepts only preconfigured argv tuples — never shell text from models or
proposals. Default gate: ``python scripts/local_ci.py``.

There is no full "Omega Engine Maintenance" composition root inside
omega_engine_py. This is the narrow typed integration: local_ci as the
minimum concrete post-landing check. AuthorityEffect remains None.
"""

from __future__ import annotations

import json
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

from omega_contract_core.kinds import AuthorityEffect
from omega_pipelines.research_iteration.types import (
    AgentIdentity,
    AgentRole,
    LandingReceipt,
    MaintenanceReceipt,
    MaintenanceStatus,
    config_hash,
    sha256_bytes,
)


def default_local_ci_argv(repo_root: Path | None = None) -> tuple[str, ...]:
    root = repo_root or Path.cwd()
    script = root / "scripts" / "local_ci.py"
    return (sys.executable, str(script))


@dataclass
class TrustedMaintenanceRunner:
    """Run trusted maintenance commands for a validated landing."""

    commands: tuple[tuple[str, ...], ...] = field(default_factory=tuple)
    cwd: str | Path | None = None
    runner_identity: AgentIdentity = field(
        default_factory=lambda: AgentIdentity(
            provider_id="host",
            model_id="local-ci",
            agent_id="trusted-maintenance-runner",
            role=AgentRole.MAINTENANCE,
        )
    )
    evidence_dir: str | Path | None = None
    timeout_seconds: float = 600.0
    # Test hook: when set, do not invoke subprocess.
    _forced_results: list[tuple[int, bytes, bytes]] | None = None

    def __post_init__(self) -> None:
        if self.runner_identity.role is not AgentRole.MAINTENANCE:
            raise ValueError("runner_identity must be AgentRole.MAINTENANCE")
        if not self.commands:
            root = Path(self.cwd) if self.cwd else Path.cwd()
            self.commands = (default_local_ci_argv(root),)
        # Refuse empty argv or shell-ish single strings
        normalized: list[tuple[str, ...]] = []
        for cmd in self.commands:
            if not cmd or any(not isinstance(part, str) or not part for part in cmd):
                raise ValueError("maintenance commands must be nonempty argv tuples")
            if len(cmd) == 1 and ("&&" in cmd[0] or "|" in cmd[0] or ";" in cmd[0]):
                raise ValueError("shell metacharacter strings are not trusted commands")
            normalized.append(tuple(cmd))
        self.commands = tuple(normalized)

    @property
    def identity(self) -> AgentIdentity:
        return self.runner_identity

    @property
    def command_config_sha256(self) -> str:
        return config_hash(
            {
                "commands": [list(cmd) for cmd in self.commands],
                "cwd": str(self.cwd) if self.cwd else None,
                "timeout_seconds": self.timeout_seconds,
            }
        )

    def run(self, landing: LandingReceipt) -> MaintenanceReceipt:
        exit_codes: list[int] = []
        evidence_hashes: list[str] = []
        notes_parts: list[str] = []
        evidence_root = Path(self.evidence_dir) if self.evidence_dir else None
        if evidence_root is not None:
            evidence_root.mkdir(parents=True, exist_ok=True)

        status = MaintenanceStatus.PASS
        for index, cmd in enumerate(self.commands):
            if self._forced_results is not None:
                if index >= len(self._forced_results):
                    code, stdout, stderr = (1, b"", b"missing forced result")
                else:
                    code, stdout, stderr = self._forced_results[index]
            else:
                try:
                    completed = subprocess.run(
                        list(cmd),
                        cwd=str(self.cwd) if self.cwd else None,
                        capture_output=True,
                        timeout=self.timeout_seconds,
                        check=False,
                    )
                    code = int(completed.returncode)
                    stdout = completed.stdout or b""
                    stderr = completed.stderr or b""
                except FileNotFoundError as error:
                    status = MaintenanceStatus.INFRASTRUCTURE_FAILURE
                    exit_codes.append(127)
                    notes_parts.append(f"infrastructure: {error}")
                    break
                except subprocess.TimeoutExpired as error:
                    status = MaintenanceStatus.INFRASTRUCTURE_FAILURE
                    exit_codes.append(124)
                    notes_parts.append(f"timeout: {error}")
                    break

            exit_codes.append(code)
            out_hash = sha256_bytes(stdout)
            err_hash = sha256_bytes(stderr)
            evidence_hashes.extend([out_hash, err_hash])
            if evidence_root is not None:
                (evidence_root / f"cmd{index}_stdout.sha256").write_text(
                    out_hash + "\n", encoding="utf-8"
                )
                (evidence_root / f"cmd{index}_stderr.sha256").write_text(
                    err_hash + "\n", encoding="utf-8"
                )
            if code != 0 and status is MaintenanceStatus.PASS:
                status = MaintenanceStatus.CHECK_FAILURE
                notes_parts.append(f"command {index} exit {code}")

        receipt = MaintenanceReceipt(
            landing_receipt_sha256=landing.receipt_sha256,
            landed_revision=landing.landed_revision,
            changed_paths=landing.changed_paths,
            command_config_sha256=self.command_config_sha256,
            exit_codes=tuple(exit_codes),
            evidence_artifact_hashes=tuple(evidence_hashes),
            status=status,
            runner_identity=self.runner_identity,
            authority_effect=AuthorityEffect.None_,
            notes="; ".join(notes_parts),
        )
        if evidence_root is not None:
            payload = json.dumps(
                receipt.canonical_payload(),
                ensure_ascii=False,
                indent=2,
                sort_keys=True,
            )
            (evidence_root / "maintenance_receipt.json").write_text(
                payload + "\n", encoding="utf-8"
            )
        return receipt


__all__ = [
    "TrustedMaintenanceRunner",
    "default_local_ci_argv",
]
