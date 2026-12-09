"""Restartable destination rollback for the four-host packaging CLI.

Canonical sources are never restored. OS locking excludes cooperating sync
processes; it cannot make uncooperative IDE readers observe four trees atomically.
"""

from __future__ import annotations

import base64
import hashlib
import os
import uuid
from pathlib import Path
from typing import TypeVar

from anomalon.omega_engine.operations.domain.packaging.protocols import (
    AdvisoryLockFactoryPort,
    MirrorRecoveryEnvironmentPort,
)
from anomalon.omega_engine.operations.domain.rop import Result

from . import sync_cross_host_skills as sync

CONTROL = "intelligence_community/odni/skill_mirrors"
SCHEMA = "omega.packaging.mirror-rollback.v2"
T = TypeVar("T")


def _demand(result: Result[T, object]) -> T:
    if result.is_err:
        refusal = result.unwrap_err()
        code = getattr(refusal, "code", "MIRROR_RECOVERY_REFUSED")
        message = getattr(refusal, "message", str(refusal))
        raise sync.PackagingReceiptError(str(code), str(message))
    return result.unwrap()


class MirrorRecovery:
    """Exact byte backups, pending marker, and verified last-good per scope."""

    def __init__(
        self,
        mirror: sync.FourHostSkillMirror,
        names: list[str],
        *,
        environment: MirrorRecoveryEnvironmentPort,
        lock_factory: AdvisoryLockFactoryPort,
    ) -> None:
        self.mirror = mirror
        self.names = sorted(set(names))
        self.root = mirror.root.absolute()
        _demand(environment.activate(self.root))
        self.environment = environment
        self.state = self._safe_path(CONTROL)
        self.scope = hashlib.sha256(self._json_bytes([mirror.source_host, self.names])).hexdigest()
        self.pending = self._path("pending.json")
        self.last_good = self._path(f"last-good-{self.scope}.json")
        self.lock = _demand(lock_factory.create(self._path("writer.lock"), timeout=0))

    def _json_bytes(self, value: object) -> bytes:
        return _demand(self.environment.json_bytes(value))

    def _parse_json(self, raw: bytes) -> dict:
        return _demand(self.environment.parse_json(raw))

    def _safe_path(self, relative: str) -> Path:
        return _demand(self.environment.safe_path(self.root, relative))

    def _relative_parts(self, relative: str) -> tuple[str, ...]:
        return _demand(self.environment.relative_parts(relative))

    def _path(self, name: str) -> Path:
        return self._safe_path(f"{CONTROL}/{name}")

    def _write(self, target: Path, raw: bytes) -> None:
        self.state.mkdir(parents=True, exist_ok=True)
        self._safe_path(target.relative_to(self.root).as_posix())
        temporary = self._path(f"{uuid.uuid4().hex}.tmp")
        try:
            with temporary.open("xb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(temporary, target)
            if target.read_bytes() != raw:
                raise sync.PackagingReceiptError("BACKUP_READBACK", str(target))
        finally:
            temporary.unlink(missing_ok=True)

    def _snapshot(self) -> dict:
        packages = {}
        for name in self.names:
            for host in self.mirror.hosts:
                if host == self.mirror.source_host:
                    continue
                path = self.mirror._package_path(name, host)
                packages[f"{host}/{name}"] = {
                    "exists": path.is_dir(),
                    "files": {
                        file.relative_to(path).as_posix(): base64.b64encode(
                            file.read_bytes()
                        ).decode("ascii")
                        for file in sync.iter_files(path)
                    },
                }
        return packages

    def _backup(self, packages: dict, *, verified: bool) -> dict:
        writes = {
            relative: sorted(
                set(package["files"])
                | {
                    path.relative_to(
                        self.mirror._package_path(relative.split("/")[-1], self.mirror.source_host)
                    ).as_posix()
                    for path in sync.iter_files(
                        self.mirror._package_path(relative.split("/")[-1], self.mirror.source_host)
                    )
                }
            )
            for relative, package in packages.items()
        }
        raw = self._json_bytes(
            {
                "schema": SCHEMA,
                "root": str(self.root),
                "source_host": self.mirror.source_host,
                "names": self.names,
                "verified": verified,
                "packages": packages,
                "writes": writes,
            }
        )
        digest = hashlib.sha256(raw).hexdigest()
        self._write(self._path(f"{digest}.json"), raw)
        return {"sha256": digest}

    def _load(self, reference: dict) -> tuple[dict, dict[str, dict[str, bytes]]]:
        digest = self._reference_digest(reference)
        raw = self._path(f"{digest}.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise sync.PackagingReceiptError("BACKUP_DIGEST", "backup bytes changed")
        record = self._parse_json(raw)
        expected = self._validate_record_binding(record)
        decoded = {
            relative: self._decode_package(relative, package, record["writes"][relative])
            for relative, package in record["packages"].items()
        }
        if set(decoded) != expected:
            raise sync.PackagingReceiptError("BACKUP_BINDING", "destination scope differs")
        return record, decoded

    @staticmethod
    def _reference_digest(reference: dict) -> str:
        if type(reference) is not dict or set(reference) != {"sha256"}:
            raise sync.PackagingReceiptError("BACKUP_REFERENCE", "invalid reference")
        digest = reference["sha256"]
        if type(digest) is not str or sync._DIGEST_HEX.fullmatch(digest) is None:
            raise sync.PackagingReceiptError("BACKUP_REFERENCE", "invalid digest")
        return digest

    def _validate_record_binding(self, record: dict) -> set[str]:
        fields = {"schema", "root", "source_host", "names", "verified", "packages", "writes"}
        valid_header = (
            set(record) != fields
            or record["schema"] != SCHEMA
            or record["root"] != str(self.root)
            or type(record["verified"]) is not bool
            or record["source_host"] not in (sync.CANONICAL_SKILL_ROOT, *sync.HOST_SKILL_ROOTS)
            or type(record["names"]) is not list
            or not record["names"]
            or any(type(name) is not str for name in record["names"])
            or record["names"] != sorted(set(record["names"]))
        )
        if valid_header:
            raise sync.PackagingReceiptError("BACKUP_BINDING", "backup scope differs")
        if record["source_host"] != self.mirror.source_host or record["names"] != self.names:
            raise sync.PackagingReceiptError(
                "RECOVERY_SCOPE", "retry the original source and selected skills"
            )
        names = [sync._package_name(name) for name in record["names"]]
        expected = {
            f"{host}/{name}"
            for name in names
            for host in sync.HOST_SKILL_ROOTS
            if host != record["source_host"]
        }
        if type(record["packages"]) is not dict or set(record["packages"]) != expected:
            raise sync.PackagingReceiptError("BACKUP_BINDING", "destination scope differs")
        if type(record["writes"]) is not dict or set(record["writes"]) != expected:
            raise sync.PackagingReceiptError("BACKUP_BINDING", "write scope differs")
        return expected

    def _decode_package(self, relative: str, package: object, writes: object) -> dict[str, bytes]:
        self._safe_path(relative)
        if not self._valid_package_record(package):
            raise sync.PackagingReceiptError("BACKUP_PACKAGE", relative)
        files = package["files"]
        if not self._valid_writes(writes, files):
            raise sync.PackagingReceiptError("BACKUP_BINDING", "write members differ")
        for member in writes:
            self._relative_parts(member)
            if sync._should_skip(Path(member)):
                raise sync.PackagingReceiptError("BACKUP_MEMBER", member)
            self._safe_path(f"{relative}/{member}")
        return {
            member: self._decode_member(relative, member, encoded)
            for member, encoded in files.items()
        }

    @staticmethod
    def _valid_package_record(package: object) -> bool:
        return (
            type(package) is dict
            and set(package) == {"exists", "files"}
            and type(package["exists"]) is bool
            and type(package["files"]) is dict
            and (package["exists"] or not package["files"])
        )

    @staticmethod
    def _valid_writes(writes: object, files: dict) -> bool:
        return (
            type(writes) is list
            and all(type(member) is str for member in writes)
            and len(writes) == len(set(writes))
            and set(files) <= set(writes)
        )

    def _decode_member(self, relative: str, member: str, encoded: object) -> bytes:
        self._relative_parts(member)
        self._safe_path(f"{relative}/{member}")
        if sync._should_skip(Path(member)) or type(encoded) is not str:
            raise sync.PackagingReceiptError("BACKUP_MEMBER", member)
        try:
            return base64.b64decode(encoded, validate=True)
        except ValueError as exc:
            raise sync.PackagingReceiptError("BACKUP_MEMBER", member) from exc

    def recover(self) -> bool:
        """Restore every destination only after validating the entire backup."""
        if not self.pending.exists():
            return False
        record, decoded = self._load(self._parse_json(self.pending.read_bytes()))
        current = {rel: sync.iter_files(self._safe_path(rel)) for rel in decoded}
        self._validate_current_destinations(record, current)
        for relative, files in decoded.items():
            self._restore_package(record, current, relative, files)
        self.pending.unlink()
        return True

    def _validate_current_destinations(self, record: dict, current: dict[str, list[Path]]) -> None:
        for relative, paths in current.items():
            package = self._safe_path(relative)
            known_writes = record["writes"][relative]
            if any(path.relative_to(package).as_posix() not in known_writes for path in paths):
                raise sync.PackagingReceiptError("ROLLBACK_FOREIGN_FILE", relative)

    def _restore_package(
        self,
        record: dict,
        current: dict[str, list[Path]],
        relative: str,
        files: dict[str, bytes],
    ) -> None:
        package = self._safe_path(relative)
        for path in current[relative]:
            if path.relative_to(package).as_posix() not in files:
                path.unlink()
        for member, raw in files.items():
            path = self._safe_path(f"{relative}/{member}")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        expected_exists = record["packages"][relative]["exists"]
        self._restore_directory_shape(package, expected_exists)
        actual = {
            path.relative_to(package).as_posix(): path.read_bytes()
            for path in sync.iter_files(package)
        }
        runtime_remains = self._runtime_remains(package)
        if actual != files or (package.is_dir() != expected_exists and not runtime_remains):
            raise sync.PackagingReceiptError("ROLLBACK_READBACK", relative)

    @staticmethod
    def _runtime_remains(package: Path) -> bool:
        from anomalon.omega_engine.operads.domain.ddc_execution.trace_contract import is_trace_runtime_name

        return package.is_dir() and any(
            is_trace_runtime_name(path.name) for path in package.rglob("*")
        )

    @staticmethod
    def _restore_directory_shape(package: Path, expected_exists: bool) -> None:
        if expected_exists:
            package.mkdir(parents=True, exist_ok=True)
            return
        if not package.exists():
            return
        if MirrorRecovery._runtime_remains(package):
            return
        for directory in sorted(package.rglob("*"), reverse=True):
            if directory.is_dir():
                directory.rmdir()
        package.rmdir()

    def begin(self) -> None:
        self.source_digests = {
            name: sync.package_tree_hash(self.mirror._package_path(name, self.mirror.source_host))
            for name in self.names
        }
        packages = self._snapshot()
        # A verified last-good is independently retained only after full parity.
        # Arbitrary pre-existing drift is backed up but never labelled verified.
        verified = self.mirror.receipt(self.names).all_agree()
        reference = self._backup(packages, verified=verified)
        if verified:
            self._write(self.last_good, self._json_bytes(reference))
        self._write(self.pending, self._json_bytes(reference))

    def finish(self) -> None:
        if any(
            sync.package_tree_hash(self.mirror._package_path(name, self.mirror.source_host))
            != digest
            for name, digest in self.source_digests.items()
        ):
            raise sync.PackagingReceiptError(
                "SOURCE_CHANGED", "canonical source changed during sync"
            )
        if not self.mirror.receipt(self.names).all_agree():
            raise sync.PackagingReceiptError("PARITY_CHANGED", "package bytes changed during sync")
        reference = self._backup(self._snapshot(), verified=True)
        self._write(self.last_good, self._json_bytes(reference))
        self.pending.unlink()
