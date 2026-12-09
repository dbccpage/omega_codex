"""Real filesystem and two-process recovery at the production packaging seam."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.controllers import skill_mirror_cli
from anomalon.omega_engine.operations.infrastructure.concurrency import AdvisoryFileLockFactory
from anomalon.omega_engine.operations.infrastructure.packaging import IcMirrorRecoveryEnvironment
from anomalon.omega_engine.operations.use_cases.packaging import sync_cross_host_skills as sync
from anomalon.omega_engine.operations.use_cases.packaging.skill_mirror_recovery import (
    CONTROL,
    MirrorRecovery,
)

OLD = {"SKILL.md": b"# Demo\r\n", "references/guide.md": b"Old guide\r\n"}
NEW = {"SKILL.md": b"# Changed\n", "references/guide.md": b"Changed guide\n", "new.txt": b"new\n"}


@pytest.fixture
def estate(tmp_path, monkeypatch):
    for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS):
        for name, raw in OLD.items():
            path = tmp_path / host / "demo" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    monkeypatch.setattr(sync, "host_root_is_tracked", lambda *args: True)
    monkeypatch.setattr(sync, "git_tracked_relpaths", lambda *args: None)
    return tmp_path


def snapshot(root):
    return {
        host: {
            p.relative_to(root / host / "demo").as_posix(): p.read_bytes()
            for p in (root / host / "demo").rglob("*")
            if p.is_file()
        }
        for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS)
    }


def update(root):
    for name, raw in NEW.items():
        (root / sync.DEFAULT_SOURCE_HOST / "demo" / name).write_bytes(raw)


def run(root):
    return skill_mirror_cli.main(["--root", str(root), "--skills", "demo"])


def recovery(root):
    return MirrorRecovery(
        sync.FourHostSkillMirror(root),
        ["demo"],
        environment=IcMirrorRecoveryEnvironment(),
        lock_factory=AdvisoryFileLockFactory(),
    )


def test_error_restores_exact_destinations_and_preserves_authored_source(estate, monkeypatch):
    assert run(estate) == 0
    previous = recovery(estate).last_good.read_bytes()
    update(estate)
    real_copy = sync.shutil.copyfile

    def broken(src, dst):
        if Path(dst) == estate / sync.HOST_SKILL_ROOTS[2] / "demo" / "references/guide.md":
            Path(dst).write_bytes(b"partial")
            raise OSError("interruption after partial write")
        return real_copy(src, dst)

    with monkeypatch.context() as patch:
        patch.setattr(sync.shutil, "copyfile", broken)
        assert run(estate) == 1
    observed = snapshot(estate)
    assert observed[sync.DEFAULT_SOURCE_HOST] == NEW
    assert all(observed[host] == OLD for host in sync.HOST_SKILL_ROOTS)
    state = recovery(estate)
    assert not state.pending.exists()
    assert state.last_good.read_bytes() == previous
    assert not sync.FourHostSkillMirror(estate).receipt(["demo"]).all_agree()
    assert run(estate) == 0
    assert all(files == NEW for files in snapshot(estate).values())
    assert state.last_good.read_bytes() != previous


def test_corrupt_backup_refuses_before_restoration_and_then_recovers(estate):
    update(estate)
    state = recovery(estate)
    with state.lock:
        state.begin()
        state.mirror.copy_package("demo", sync.HOST_SKILL_ROOTS[1])
    pointer = json.loads(state.pending.read_bytes())
    backup = estate / CONTROL / f"{pointer['sha256']}.json"
    raw = backup.read_bytes()
    backup.write_bytes(raw + b" ")
    before = snapshot(estate)
    assert run(estate) == 1
    assert snapshot(estate) == before
    assert state.pending.exists()
    backup.write_bytes(raw)
    assert run(estate) == 1  # Recovery is explicit; it never silently continues.
    assert not state.pending.exists()
    assert snapshot(estate)[sync.DEFAULT_SOURCE_HOST] == NEW
    assert all(snapshot(estate)[host] == OLD for host in sync.HOST_SKILL_ROOTS)
    assert run(estate) == 0


def test_rollback_refuses_unrelated_new_destination_files(estate):
    state = recovery(estate)
    with state.lock:
        state.begin()
    foreign = estate / sync.HOST_SKILL_ROOTS[2] / "demo" / "host-authored.md"
    foreign.write_bytes(b"preserve")
    before = snapshot(estate)
    assert run(estate) == 1
    assert snapshot(estate) == before
    assert state.pending.exists()


def test_source_change_during_copy_is_refused_and_preserved(estate, monkeypatch):
    real_copy = sync.shutil.copyfile
    source = estate / sync.DEFAULT_SOURCE_HOST / "demo" / "SKILL.md"

    def edit(src, dst):
        value = real_copy(src, dst)
        source.write_bytes(b"Concurrent authored change\n")
        return value

    monkeypatch.setattr(sync.shutil, "copyfile", edit)
    assert run(estate) == 1
    assert source.read_bytes() == b"Concurrent authored change\n"
    assert all(snapshot(estate)[host] == OLD for host in sync.HOST_SKILL_ROOTS)


def test_hard_link_refuses_every_restore_write_and_preserves_canonical_bytes(estate):
    update(estate)
    state = recovery(estate)
    with state.lock:
        state.begin()
    state.mirror.copy_package("demo", sync.HOST_SKILL_ROOTS[1])
    source = estate / sync.DEFAULT_SOURCE_HOST / "demo" / "SKILL.md"
    alias = estate / sync.HOST_SKILL_ROOTS[2] / "demo" / "SKILL.md"
    alias.unlink()
    os.link(source, alias)
    before = snapshot(estate)
    assert run(estate) == 1
    assert snapshot(estate) == before
    assert state.pending.exists()
    alias.unlink()
    alias.write_bytes(OLD["SKILL.md"])
    assert run(estate) == 1
    assert snapshot(estate)[sync.DEFAULT_SOURCE_HOST] == NEW
    assert all(snapshot(estate)[host] == OLD for host in sync.HOST_SKILL_ROOTS)
    assert run(estate) == 0


CHILD = """
import sys
from pathlib import Path
from anomalon.omega_engine.operations.use_cases.packaging.sync_cross_host_skills import FourHostSkillMirror
from anomalon.omega_engine.operations.use_cases.packaging.skill_mirror_recovery import MirrorRecovery
from anomalon.omega_engine.operations.infrastructure.concurrency import AdvisoryFileLockFactory
from anomalon.omega_engine.operations.infrastructure.packaging import IcMirrorRecoveryEnvironment
r = MirrorRecovery(
    FourHostSkillMirror(Path(sys.argv[1])),
    ['demo'],
    environment=IcMirrorRecoveryEnvironment(),
    lock_factory=AdvisoryFileLockFactory(),
)
with r.lock:
    r.begin()
    for host in r.mirror.hosts[1:2]:
        r.mirror.copy_package('demo', host)
    print('READY', flush=True)
    sys.stdin.read()
"""


def test_live_second_process_is_excluded_and_killed_writer_is_recoverable(estate):
    update(estate)
    child = subprocess.Popen(
        [sys.executable, "-X", "utf8", "-c", CHILD, str(estate)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        cwd=Path(__file__).resolve().parents[3],
    )
    try:
        assert child.stdout.readline().strip() == "READY"
        before = snapshot(estate)
        assert run(estate) == 1
        assert snapshot(estate) == before
        child.kill()
        child.wait(timeout=10)
        # Simulates restart, not exception rollback: the OS releases the lock.
        recovered = False
        for _attempt in range(20):
            if run(estate) == 1 and all(
                snapshot(estate)[host] == OLD for host in sync.HOST_SKILL_ROOTS
            ):
                recovered = True
                break
            time.sleep(0.05)
        assert recovered
        assert snapshot(estate)[sync.DEFAULT_SOURCE_HOST] == NEW
        assert all(snapshot(estate)[host] == OLD for host in sync.HOST_SKILL_ROOTS)
        assert run(estate) == 0
        assert all(files == NEW for files in snapshot(estate).values())
    finally:
        if child.poll() is None:
            child.kill()
        child.communicate(timeout=10)
