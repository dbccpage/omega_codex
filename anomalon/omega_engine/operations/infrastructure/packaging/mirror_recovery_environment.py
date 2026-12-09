"""Adapters for mirror-recovery custody, path safety, and locking."""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.os.adapters.intelligence_custody.ic_routing import (
    json_bytes,
    parse_json,
    read_activation,
    relative_parts,
    safe_path,
)
from anomalon.omega_engine.operations.domain.packaging.protocols import MirrorRecoveryPort
from anomalon.omega_engine.operations.domain.rop import Err, Ok, Refusal, Result
from anomalon.omega_engine.operations.infrastructure.concurrency import AdvisoryFileLockFactory


def _refusal(code: str, locus: str, exc: BaseException) -> Err[Refusal]:
    return Err(Refusal(code=code, message=str(exc), locus=locus))


class IcMirrorRecoveryEnvironment:
    """Bind recovery custody to the canonical intelligence-routing adapter."""

    def activate(self, repo_root: Path) -> Result[None, Refusal]:
        try:
            read_activation(repo_root)
            return Ok(None)
        except (OSError, RuntimeError, ValueError) as exc:
            return _refusal("MIRROR_ACTIVATION_REFUSED", str(repo_root), exc)

    def json_bytes(self, value: object) -> Result[bytes, Refusal]:
        try:
            return Ok(json_bytes(value))
        except (TypeError, ValueError) as exc:
            return _refusal("MIRROR_JSON_ENCODING_REFUSED", "mirror-recovery", exc)

    def parse_json(self, raw: bytes) -> Result[dict, Refusal]:
        try:
            return Ok(parse_json(raw))
        except (TypeError, ValueError) as exc:
            return _refusal("MIRROR_JSON_DECODING_REFUSED", "mirror-recovery", exc)

    def relative_parts(self, relative: str) -> Result[tuple[str, ...], Refusal]:
        try:
            return Ok(relative_parts(relative))
        except (TypeError, ValueError) as exc:
            return _refusal("MIRROR_RELATIVE_PATH_REFUSED", relative, exc)

    def safe_path(self, repo_root: Path, relative: str) -> Result[Path, Refusal]:
        try:
            return Ok(safe_path(repo_root, relative))
        except (OSError, RuntimeError, ValueError) as exc:
            return _refusal("MIRROR_SAFE_PATH_REFUSED", relative, exc)


class MirrorRecoveryFactory:
    """Composition helper binding production mirror-recovery adapters."""

    def __init__(self) -> None:
        self.environment = IcMirrorRecoveryEnvironment()
        self.locks = AdvisoryFileLockFactory()

    def create(self, mirror: object, names: list[str]) -> MirrorRecoveryPort:
        from anomalon.omega_engine.operations.use_cases.packaging.skill_mirror_recovery import (
            MirrorRecovery,
        )

        return MirrorRecovery(
            mirror,
            names,
            environment=self.environment,
            lock_factory=self.locks,
        )


__all__ = ["IcMirrorRecoveryEnvironment", "MirrorRecoveryFactory"]
