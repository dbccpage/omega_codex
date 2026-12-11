"""Audit DB provisioning must plan by default and never replace existing bytes."""

from __future__ import annotations

import importlib.util
import json
import sqlite3
import stat
import sys
import uuid
from contextlib import closing
from pathlib import Path
from types import SimpleNamespace

import pytest


def source_file():
    for parent in Path(__file__).resolve().parents:
        candidate = parent / "tools/audit/provision_audit_db.py"
        if candidate.is_file():
            return candidate
    raise RuntimeError("audit DB provisioner not found")


@pytest.fixture
def provisioner():
    name = "audit_db_provision_fixture_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(name, source_file())
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    try:
        yield module
    finally:
        del sys.modules[name]


def forbid_side_effects(module, monkeypatch):
    def forbidden(*args, **kwargs):
        raise AssertionError("SQLite, toolchain or inventory reached before explicit fresh-output application")

    monkeypatch.setattr(module, "sqlite3", SimpleNamespace(connect=forbidden))
    monkeypatch.setattr(module, "get_toolchain_versions", forbidden)
    original_os = module.os

    class InventoryGuard:
        def walk(self, *args, **kwargs):
            return forbidden(*args, **kwargs)

        def __getattr__(self, name):
            return getattr(original_os, name)

    monkeypatch.setattr(module, "os", InventoryGuard())


def test_default_plan_has_no_creation_sqlite_toolchain_or_inventory(provisioner, tmp_path, monkeypatch):
    target = tmp_path / "uncreated-parent/audit.sqlite3"
    forbid_side_effects(provisioner, monkeypatch)
    original = Path.mkdir

    def guarded(path, *args, **kwargs):
        assert path != target.parent, "default plan attempted to create an output directory"
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "mkdir", guarded)
    result = provisioner.provision_database(target)
    assert result["status"] == "PLAN_ONLY"
    assert not target.parent.exists()


@pytest.mark.parametrize("value", (0, 1, "yes", None), ids=("zero", "one", "string", "none"))
def test_apply_requires_strict_boolean(provisioner, tmp_path, monkeypatch, value):
    target = tmp_path / "uncreated-parent/audit.sqlite3"
    forbid_side_effects(provisioner, monkeypatch)
    with pytest.raises(TypeError, match="apply must be bool"):
        provisioner.provision_database(target, apply=value)
    assert not target.parent.exists()


@pytest.mark.parametrize("kind", ("file", "directory"))
def test_apply_refuses_existing_target_without_changing_bytes(provisioner, tmp_path, monkeypatch, kind):
    target = tmp_path / "existing.sqlite3"
    if kind == "directory":
        target.mkdir()
        retained = target / "retained.txt"
    else:
        retained = target
    retained.write_bytes(b"retained synthetic audit bytes")
    forbid_side_effects(provisioner, monkeypatch)
    with pytest.raises(FileExistsError):
        provisioner.provision_database(target, apply=True)
    assert retained.read_bytes() == b"retained synthetic audit bytes"


def test_apply_refuses_dangling_link_target(provisioner, tmp_path, monkeypatch):
    target = tmp_path / "dangling.sqlite3"
    original = Path.lstat

    def linked(path, *args, **kwargs):
        if path == target:
            return SimpleNamespace(st_mode=stat.S_IFLNK | 0o777, st_file_attributes=0x400)
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "lstat", linked)
    forbid_side_effects(provisioner, monkeypatch)
    with pytest.raises(FileExistsError):
        provisioner.provision_database(target, apply=True)
    assert not target.exists()


def test_exclusive_creation_preserves_target_appearing_after_precheck(provisioner, tmp_path, monkeypatch):
    target = tmp_path / "raced.sqlite3"
    original = Path.open
    attempts = []

    def appeared(path, mode="r", *args, **kwargs):
        if path == target and "x" in mode:
            attempts.append(mode)
            with original(target, "wb") as peer:
                peer.write(b"synthetic peer output")
        return original(path, mode, *args, **kwargs)

    forbid_side_effects(provisioner, monkeypatch)
    monkeypatch.setattr(Path, "open", appeared)
    with pytest.raises(FileExistsError):
        provisioner.provision_database(target, apply=True)
    assert attempts, "provisioner did not attempt exclusive output reservation"
    assert target.read_bytes() == b"synthetic peer output"


def configure_empty_inventory(module, monkeypatch):
    monkeypatch.setattr(module, "MANDATORY_ROOTS", [])
    monkeypatch.setattr(module, "get_toolchain_versions", lambda: "{}")


def assert_real_database(target, module):
    assert target.is_file()
    with closing(sqlite3.connect(str(target))) as connection:
        assert connection.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
        assert connection.execute("PRAGMA foreign_key_check").fetchall() == []
        assert connection.execute("SELECT COUNT(*) FROM sqlite_master WHERE type='view'").fetchone() == (43,)
        assert connection.execute("SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'").fetchone() == (32,)
        assert connection.execute("SELECT COUNT(*) FROM artifacts").fetchone() == (0,)
        assert connection.execute("SELECT COUNT(*) FROM audit_files").fetchone() == (0,)
        row = connection.execute("SELECT run_id, timestamp_utc, git_revision, integrity_mode, toolchain_versions FROM audit_runs").fetchone()
        assert row == (module.RUN_ID, module.TIMESTAMP_UTC, module.GIT_REVISION, module.INTEGRITY_MODE, "{}")


def test_explicit_fresh_output_uses_real_sqlite_with_no_estate_inventory(provisioner, tmp_path, monkeypatch):
    target = tmp_path / "fresh/audit.sqlite3"
    configure_empty_inventory(provisioner, monkeypatch)
    result = provisioner.provision_database(target, apply=True)
    assert result["status"] == "SUCCESS"
    assert result["total_tables"] == 32 and result["total_views"] == 43
    assert result["audit_files_count"] == result["artifacts_count"] == 0
    assert_real_database(target, provisioner)


def test_cli_default_is_plan_without_database(provisioner, tmp_path, monkeypatch, capsys):
    target = tmp_path / "uncreated-parent/audit.sqlite3"
    forbid_side_effects(provisioner, monkeypatch)
    assert provisioner.main(["--output", str(target)]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "PLAN_ONLY"
    assert not target.parent.exists()


def test_cli_apply_creates_only_explicit_temporary_database(provisioner, tmp_path, monkeypatch, capsys):
    target = tmp_path / "fresh-cli/audit.sqlite3"
    configure_empty_inventory(provisioner, monkeypatch)
    assert provisioner.main(["--output", str(target), "--apply"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "SUCCESS"
    assert_real_database(target, provisioner)


def test_sqlite_uses_memory_while_exclusive_output_stream_stays_open(provisioner, tmp_path, monkeypatch):
    target = tmp_path / "held-output.sqlite3"
    configure_empty_inventory(provisioner, monkeypatch)
    original_open, original_connect = Path.open, sqlite3.connect
    streams, connections = [], []

    def observed_open(path, mode="r", *args, **kwargs):
        stream = original_open(path, mode, *args, **kwargs)
        if path == target and "x" in mode:
            streams.append(stream)
        return stream

    def memory_only(database, *args, **kwargs):
        connections.append(database)
        assert database == ":memory:", "SQLite reopened the user output pathname"
        assert streams and not streams[-1].closed, "exclusive reservation closed before serialization"
        return original_connect(database, *args, **kwargs)

    monkeypatch.setattr(Path, "open", observed_open)
    monkeypatch.setattr(provisioner, "sqlite3", SimpleNamespace(connect=memory_only))
    result = provisioner.provision_database(target, apply=True)
    assert result["status"] == "SUCCESS"
    assert connections == [":memory:"]
    assert streams and all(stream.closed for stream in streams)
    assert_real_database(target, provisioner)


def test_post_reservation_replacement_preserves_peer_bytes_and_refuses_success(
    provisioner, tmp_path, monkeypatch, record_property,
):
    target = tmp_path / "substituted.sqlite3"
    detached = tmp_path / "detached-reservation.sqlite3"
    configure_empty_inventory(provisioner, monkeypatch)
    original_connect = sqlite3.connect
    with closing(original_connect(":memory:")) as peer:
        peer.executescript(
            "CREATE TABLE peer_fixture(value TEXT);"
            "INSERT INTO peer_fixture VALUES ('synthetic peer bytes');"
            "DROP TABLE peer_fixture;"
            "PRAGMA user_version=731;"
        )
        peer.commit()
        peer_bytes = peer.serialize()
    attempts = []

    def replace_before_connect(database, *args, **kwargs):
        assert not attempts, "the provisioner opened SQLite more than once"
        try:
            target.rename(detached)
        except PermissionError:
            attempts.append("blocked-by-held-handle")
        else:
            attempts.append("pathname-replaced")
            with target.open("xb") as peer_output:
                peer_output.write(peer_bytes)
        return original_connect(database, *args, **kwargs)

    monkeypatch.setattr(provisioner, "sqlite3", SimpleNamespace(connect=replace_before_connect))
    result, refusal = None, None
    try:
        result = provisioner.provision_database(target, apply=True)
    except (OSError, RuntimeError) as error:
        refusal = error
    assert attempts, "replacement callback was never reached"
    record_property("post_reservation_replacement", attempts[0])
    if attempts == ["pathname-replaced"]:
        assert target.read_bytes() == peer_bytes, "provisioning changed the substituted peer database"
        assert refusal is not None, "pathname substitution did not produce a fail-closed refusal"
        assert result is None, "provisioner reported success after losing the reserved pathname"
    else:
        assert attempts == ["blocked-by-held-handle"]
        assert refusal is None
        assert result["status"] == "SUCCESS"
        assert_real_database(target, provisioner)


@pytest.mark.parametrize("observation", ("identity", "symlink", "parent-reparse", "missing", "non-file"))
def test_reserved_output_verifier_refuses_changed_metadata_without_removal(
    provisioner, tmp_path, monkeypatch, observation,
):
    target = tmp_path / "reserved.sqlite3"
    retained_bytes = b"synthetic reserved bytes"
    target.write_bytes(retained_bytes)
    reserved = target.stat()
    original_lstat, original_unlink = Path.lstat, Path.unlink
    removals = []

    def substituted_metadata(path, *args, **kwargs):
        if path == target and observation == "missing":
            raise FileNotFoundError(str(target))
        metadata = original_lstat(path, *args, **kwargs)
        if path == target:
            mode = metadata.st_mode
            if observation == "symlink":
                mode = stat.S_IFLNK | 0o777
            elif observation == "non-file":
                mode = stat.S_IFDIR | 0o700
            return SimpleNamespace(
                st_mode=mode,
                st_dev=metadata.st_dev,
                st_ino=metadata.st_ino + (observation == "identity"),
                st_file_attributes=getattr(metadata, "st_file_attributes", 0),
            )
        if path == target.parent and observation == "parent-reparse":
            return SimpleNamespace(st_mode=metadata.st_mode, st_file_attributes=0x400)
        return metadata

    def guarded_unlink(path, *args, **kwargs):
        if path == target:
            removals.append(path)
            raise AssertionError("verification must not unlink the observed pathname")
        return original_unlink(path, *args, **kwargs)

    with monkeypatch.context() as scoped:
        scoped.setattr(Path, "lstat", substituted_metadata)
        scoped.setattr(Path, "unlink", guarded_unlink)
        with pytest.raises((OSError, RuntimeError)):
            provisioner._verify_reserved_output(target, reserved)
    assert removals == []
    assert target.read_bytes() == retained_bytes


def test_post_fsync_identity_change_refuses_success_without_unlinking_peer(
    provisioner, tmp_path, monkeypatch,
):
    target = tmp_path / "post-fsync.sqlite3"
    peer = tmp_path / "retained-peer.sqlite3"
    peer_bytes = b"synthetic peer bytes retained after identity refusal"
    peer.write_bytes(peer_bytes)
    configure_empty_inventory(provisioner, monkeypatch)
    original_os = provisioner.os
    original_lstat, original_unlink = Path.lstat, Path.unlink
    phase = {"fsynced": False}
    changed_observations, removals = [], []

    class FsyncObserver:
        def fsync(self, descriptor):
            original_os.fsync(descriptor)
            phase["fsynced"] = True

        def __getattr__(self, name):
            return getattr(original_os, name)

    def substituted_after_fsync(path, *args, **kwargs):
        metadata = original_lstat(path, *args, **kwargs)
        if path == target and phase["fsynced"]:
            changed_observations.append(path)
            return SimpleNamespace(
                st_mode=metadata.st_mode,
                st_dev=metadata.st_dev,
                st_ino=metadata.st_ino + 1,
                st_file_attributes=getattr(metadata, "st_file_attributes", 0),
            )
        return metadata

    def guarded_unlink(path, *args, **kwargs):
        if path in (target, peer):
            removals.append(path)
            raise AssertionError("identity refusal must not unlink owned or peer bytes")
        return original_unlink(path, *args, **kwargs)

    result = None
    with monkeypatch.context() as scoped:
        scoped.setattr(provisioner, "os", FsyncObserver())
        scoped.setattr(Path, "lstat", substituted_after_fsync)
        scoped.setattr(Path, "unlink", guarded_unlink)
        with pytest.raises((OSError, RuntimeError)):
            result = provisioner.provision_database(target, apply=True)
    assert phase["fsynced"] and changed_observations
    assert result is None
    assert removals == []
    assert peer.read_bytes() == peer_bytes
    assert_real_database(target, provisioner)
