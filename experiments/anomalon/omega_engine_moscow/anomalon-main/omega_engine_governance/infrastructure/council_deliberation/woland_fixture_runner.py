"""Pinned native-backed council fixtures in owned attempt roots. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import stat
import uuid
from dataclasses import asdict, dataclass
from pathlib import Path

from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    ARTIFACT_NAMES,
    LEGACY_ARTIFACT_NAMES,
    LEGACY_DDA_TAPE,
    FixtureArtifact,
    FixtureObservationInput,
    FixtureObservationResult,
)
from omega_engine_governance.domain.intelligence_community import canonical_intelligence_route
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.specialization import SpecializationError, SwarmTypeV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.specialization_check import check_specialization
from omega_engine_woland.runtime import build_woland_spine, build_woland_swarm
from omega_engine_woland.use_cases.base_swarm.specializations import (
    OmegaEngineGoverningCouncilsSwarm,
)
from omega_engine_woland.use_cases.persistence import recompute_receipt_id

_LOCUS = "omega_engine_governance.infrastructure.council_deliberation.woland_fixture_runner"
_MAX_BUNDLE_BYTES = 4 * 1024 * 1024


def _safe_path(path: Path) -> None:
    if not path.is_absolute() or ".." in path.parts:
        raise ValueError("An absolute path without parent traversal is required")
    for component in (path, *path.parents):
        info = component.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError("Linked or reparse paths are not accepted")


def _sha256(raw: bytes) -> Digest:
    return Digest.sha256(hashlib.sha256(raw).hexdigest())


def _refused(code: str, underlying_code: str | None = None) -> Err:
    details = () if underlying_code is None else (("underlying_code", underlying_code),)
    return Err(Refusal(code, "The configured council fixture could not be retained.", _LOCUS, details))


@dataclass(frozen=True)
class WolandFixtureConfig:
    output_root: Path
    native_host: Path
    native_host_sha256: Digest

    def __post_init__(self) -> None:
        for path in (self.output_root, self.native_host):
            if not isinstance(path, Path):
                raise ValueError("Fixture paths must be Path values")
            _safe_path(path)
        if not self.output_root.is_dir() or not self.native_host.is_file():
            raise ValueError("An existing fixture directory and native executable are required")
        if type(self.native_host_sha256) is not Digest:
            raise ValueError("The native executable SHA-256 pin is required")
        Digest.sha256(self.native_host_sha256)


class NativeCouncilFixtureRunner:
    def __init__(self, config: WolandFixtureConfig) -> None:
        if type(config) is not WolandFixtureConfig:
            raise ValueError("An exact trusted fixture configuration is required")
        self.config = config

    def _check_host(self) -> Result[None, Refusal]:
        located = locate_host_binary()
        if isinstance(located, Err):
            return _refused("FIXTURE_RUNNER_UNAVAILABLE", located.error.code)
        _safe_path(self.config.native_host)
        _safe_path(located.value.binary.absolute())
        if located.value.binary.resolve() != self.config.native_host.resolve():
            return _refused("FIXTURE_HOST_MISMATCH")
        if _sha256(self.config.native_host.read_bytes()) != self.config.native_host_sha256:
            return _refused("FIXTURE_HOST_MISMATCH")
        return Ok(None)

    def run(self, input: FixtureObservationInput) -> Result[FixtureObservationResult, Refusal]:
        try:
            if type(input) is not FixtureObservationInput:
                return _refused("FIXTURE_EVIDENCE_INVALID")
            input.__post_init__()
            host = self._check_host()
            if isinstance(host, Err):
                return host
            _safe_path(self.config.output_root)
            # Composition caches accepted specializations; each attempt also verifies
            # the named specialization against the currently pinned native binary.
            checked = check_specialization(OmegaEngineGoverningCouncilsSwarm.SPECIALIZATION)
            if isinstance(checked, Err):
                return _refused("FIXTURE_BOUT_REFUSED", checked.error.code)
            result = self._execute(input)
            host_after = self._check_host()
            return host_after if isinstance(host_after, Err) else result
        except SpecializationError as exc:
            return _refused("FIXTURE_BOUT_REFUSED", exc.code)
        except OSError:
            return _refused("FIXTURE_OUTPUT_UNAVAILABLE")
        except (DomainInvariantError, ValueError, TypeError, KeyError):
            return _refused("FIXTURE_EVIDENCE_INVALID")

    def _execute(self, input: FixtureObservationInput) -> Result[FixtureObservationResult, Refusal]:
        task_key = "council-fixture-" + uuid.uuid4().hex
        attempt = self.config.output_root / task_key
        attempt.mkdir()
        _safe_path(attempt)
        spine = build_woland_spine(repo_root=attempt, swarm_type=SwarmTypeV1.GOVERNING_COUNCILS)
        swarm = build_woland_swarm(OmegaEngineGoverningCouncilsSwarm, spine=spine)
        executed = swarm.run_bout(
            objective="Council fixture observation " + input.input_digest.value,
            task_key=task_key, fixture_mode=True, carrier_context=json.loads(input.snapshot_json),
            request_external_admission=False, max_rounds=1,
        )
        if isinstance(executed, Err):
            return _refused("FIXTURE_BOUT_REFUSED", executed.error.code)
        wrapper = executed.value
        folder = attempt / canonical_intelligence_route("_intelligence/_woland") / "runs" / task_key
        self._check_returned_paths(wrapper.outcome, folder)
        raw_result = json.dumps(asdict(wrapper), sort_keys=True, ensure_ascii=False, allow_nan=False)
        artifacts = self._read_artifacts(folder, len(raw_result.encode("utf-8")))
        outcome = wrapper.outcome
        result = FixtureObservationResult(
            task_key=task_key, receipt_id=outcome.receipt_id,
            native_binary_sha256=self.config.native_host_sha256,
            status=outcome.status, disposition=outcome.disposition,
            routing_terminal=wrapper.routing_terminal,
            raw_result_json=raw_result, artifacts=artifacts,
        )
        result.validate_for(input)
        if recompute_receipt_id(folder, native_support=DefaultNativeOperationPort()) != result.receipt_id:
            return _refused("FIXTURE_EVIDENCE_INVALID")
        # Confirm that native verification read the same bytes retained above.
        if self._read_artifacts(folder, len(raw_result.encode("utf-8"))) != artifacts:
            return _refused("FIXTURE_EVIDENCE_INVALID")
        return Ok(result)

    @staticmethod
    def _check_returned_paths(outcome, folder: Path) -> None:
        _safe_path(folder)
        for field, name in (
            ("receipt_path", "receipt.json"), ("summary_path", "summary.json"),
            ("novella_path", "novella.md"), ("ddc_path", "ddc.jsonl"),
        ):
            reported = Path(getattr(outcome, field))
            _safe_path(reported)
            if reported.resolve() != (folder / name).resolve():
                raise ValueError("Fixture returned an unexpected artifact path")

    @staticmethod
    def _read_artifacts(folder: Path, result_bytes: int) -> tuple[FixtureArtifact, ...]:
        remaining = _MAX_BUNDLE_BYTES - result_bytes
        artifacts = []
        # A receipt from a legacy writer still binds its DDA copy. Retain those
        # exact bytes as well; dropping the copy makes that receipt unverifiable.
        names = LEGACY_ARTIFACT_NAMES if (folder / LEGACY_DDA_TAPE).exists() else ARTIFACT_NAMES
        for name in names:
            path = folder / name
            _safe_path(path)
            if not stat.S_ISREG(path.stat().st_mode) or remaining < 0:
                raise ValueError("Fixture artifact is not a bounded regular file")
            with path.open("rb") as stream:
                raw = stream.read(remaining + 1)
            remaining -= len(raw)
            if remaining < 0:
                raise ValueError("Fixture artifact bundle is too large")
            artifacts.append(FixtureArtifact(name, raw, _sha256(raw)))
        return tuple(artifacts)
