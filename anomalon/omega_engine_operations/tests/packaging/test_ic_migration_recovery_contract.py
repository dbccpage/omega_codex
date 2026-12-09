"""Independent byte and recovery controls for the actual IC migration port."""

from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
    IcMigration,
    IcMigrationRefusal,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
)
from omega_engine_operating_system.infrastructure.checkout_lease import CheckoutLeaseManager


def checkout(tmp_path: Path):
    repo = tmp_path / "repo"
    repo.mkdir()

    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

    git("init", "-q")
    git("config", "user.email", "fixture@example.invalid")
    git("config", "user.name", "Fixture")
    git("remote", "add", "origin", "https://github.com/dbccpage/the_symbol_game.git")
    (repo / ".gitignore").write_text(
        "_intelligence/_oeos/checkout-writer.lock\n_ic/odni/migration/\n_ic/odni/oeos_control/\n"
    )
    git("add", ".gitignore")
    git("commit", "-qm", "fixture")
    head = git("rev-parse", "HEAD")
    source = repo / "_intelligence/_woland/runs/old"
    source.mkdir(parents=True)
    (source / "receipt.json").write_bytes(b'{"legacy":true}\r\n')
    (source / "payload.bin").write_bytes(b"\x00\xff\r\n")
    return repo, head


def migrator(repo):
    lease = CheckoutLeaseManager(repo, state_root=repo / "intelligence_community/odni/oeos_control")
    return IcMigration(repo, lease)


def test_inventory_activation_and_historical_binding(tmp_path):
    repo, head = checkout(tmp_path)
    run = "_intelligence/_woland/runs/old/receipt.json"
    original = (repo / run).read_bytes()
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    assert intelligence_path(repo, run) == repo / "intelligence_community/woland/runs/old/receipt.json"
    receipt = engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert receipt.state == "ACTIVATED"
    destination = repo / "intelligence_community/woland/runs/old/receipt.json"
    assert destination.read_bytes() == original
    assert (repo / run).read_bytes() == original
    assert intelligence_path(repo, run) == destination
    (repo / run).unlink()
    assert (
        migrator(repo).resolve_historical(
            run, inventory_digest=inventory.digest, sha256=hashlib.sha256(original).hexdigest()
        )
        == original
    )
    destination.write_bytes(original.replace(b"true", b"null"))
    with pytest.raises(IcMigrationRefusal, match="HISTORICAL_BYTES_MISMATCH"):
        migrator(repo).resolve_historical(
            run, inventory_digest=inventory.digest, sha256=hashlib.sha256(original).hexdigest()
        )


def test_interruption_changed_source_refuses_then_resumes(tmp_path, monkeypatch):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    real_copy = engine._copy_file
    calls = []

    def interrupted(source, destination):
        calls.append(source)
        if len(calls) == 2:
            raise OSError("injected interruption")
        real_copy(source, destination)

    monkeypatch.setattr(engine, "_copy_file", interrupted)
    with pytest.raises(OSError, match="interruption"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert not (repo / "intelligence_community/odni/migration/activation.json").exists()
    changed = repo / "_intelligence/_woland/runs/old/receipt.json"
    original = changed.read_bytes()
    changed.write_bytes(original + b"x")
    with pytest.raises(IcMigrationRefusal, match="SOURCE_CHANGED"):
        migrator(repo).apply(inventory, expected_digest=inventory.digest, quiesced=True)
    changed.write_bytes(original)
    assert (
        migrator(repo).apply(inventory, expected_digest=inventory.digest, quiesced=True).state
        == "ACTIVATED"
    )


def test_foreign_pin_conflicting_target_and_quiescence_refused(tmp_path):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_DIGEST_MISMATCH"):
        engine.apply(inventory, expected_digest="0" * 64, quiesced=True)
    with pytest.raises(IcMigrationRefusal, match="WRITERS_NOT_QUIESCED"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=False)
    target = repo / "intelligence_community/woland/runs/old/receipt.json"
    target.parent.mkdir(parents=True)
    target.write_bytes(b"foreign")
    with pytest.raises(IcMigrationRefusal, match="DESTINATION_CONFLICT"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert not (repo / "intelligence_community/odni/migration/activation.json").exists()


def test_sqlite_checkpointed_bytes_and_locator_identity_reopen(tmp_path):
    import sqlite3

    repo, head = checkout(tmp_path)
    source = repo / "_intelligence/oeos/snapshots/intelligence_state.sqlite3"
    source.parent.mkdir(parents=True)
    with sqlite3.connect(source) as connection:
        connection.execute("PRAGMA journal_mode=WAL")
        connection.execute("CREATE TABLE work (id TEXT, source_locator TEXT)")
        connection.execute(
            "INSERT INTO work VALUES (?, ?)",
            ("unchanged-work-id", "_intelligence/_woland/runs/old/receipt.json"),
        )
        connection.commit()
        connection.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    connection.close()
    before = source.read_bytes()
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    destination = intelligence_path(repo, "_intelligence/oeos/snapshots/intelligence_state.sqlite3")
    assert destination == repo / "intelligence_community/odni/oeos/snapshots/intelligence_state.sqlite3"
    assert source.read_bytes() == before == destination.read_bytes()
    with sqlite3.connect(destination) as connection:
        assert connection.execute("SELECT id, source_locator FROM work").fetchall() == [
            ("unchanged-work-id", "_intelligence/_woland/runs/old/receipt.json")
        ]


def test_source_growth_destination_extras_and_live_sqlite_refused(tmp_path):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    extra = repo / "_intelligence/new.txt"
    extra.write_bytes(b"new")
    with pytest.raises(IcMigrationRefusal, match="SOURCE_CHANGED"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    extra.unlink()
    destination = repo / "intelligence_community/nara/foreign.txt"
    destination.parent.mkdir(parents=True)
    destination.write_bytes(b"not inventoried")
    with pytest.raises(IcMigrationRefusal, match="DESTINATION_CHANGED"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert not (repo / "intelligence_community/odni/migration/activation.json").exists()
    sidecar = repo / "_intelligence/live.sqlite3-wal"
    sidecar.write_bytes(b"pending WAL")
    with pytest.raises(IcMigrationRefusal, match="SQLITE_NOT_QUIESCED"):
        engine.plan("dbccpage/the_symbol_game", head, quiesced=True)


def test_inventory_identity_paths_and_case_collisions(tmp_path):
    from dataclasses import replace

    from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
        InventoryFile,
    )
    from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
        ic_relative_path,
    )

    repo, head = checkout(tmp_path)
    inventory = migrator(repo).plan("dbccpage/the_symbol_game", head, quiesced=True)
    foreign = replace(inventory, repository_root=str(tmp_path / "other"))
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_IDENTITY_MISMATCH"):
        migrator(repo).apply(foreign, expected_digest=foreign.digest, quiesced=True)
    first = inventory.files[0]
    alias = InventoryFile(
        first.source.upper().replace("_INTELLIGENCE", "_intelligence"),
        ic_relative_path(first.source.upper().replace("_INTELLIGENCE", "_intelligence")),
        first.sha256,
        first.size,
    )
    with pytest.raises(IcMigrationRefusal, match="CASE_COLLISION"):
        replace(inventory, files=inventory.files + (alias,))
    for locator in (
        "../escape",
        "_intelligence/../escape",
        "C:/escape",
        "_intelligence/x:stream",
        "_intelligence/NUL",
        "_intelligence/x\\y",
        "_intelligence/trailing.",
        "_intelligence//empty",
    ):
        with pytest.raises(IcMigrationRefusal, match="UNSAFE_PATH"):
            ic_relative_path(locator)


def test_corrupt_activation_never_silently_falls_back(tmp_path):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    record = repo / "intelligence_community/odni/migration/activation.json"
    original = record.read_bytes()
    record.write_bytes(b'{"state":"ACTIVATED"}')
    with pytest.raises(IcMigrationRefusal, match="ACTIVATION_INVALID"):
        intelligence_path(repo, "_intelligence/_woland/runs/new")
    record.write_bytes(original)
    stored = repo / "intelligence_community/odni/migration/inventory.json"
    stored.write_bytes(stored.read_bytes() + b" ")
    with pytest.raises(IcMigrationRefusal, match="ACTIVATION_INVALID"):
        intelligence_path(repo, "_intelligence/_woland/runs/new")


def test_migration_uses_real_canonical_lock_before_copying(tmp_path):
    from omega_engine_operating_system.application import CheckoutLeaseRefusal

    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    competing = CheckoutLeaseManager(repo, state_root=repo / "intelligence_community/odni/oeos_control")
    with competing.claim_migration("dbccpage/the_symbol_game", head):
        with pytest.raises(CheckoutLeaseRefusal, match="CHECKOUT_LEASE_BUSY"):
            migrator(repo).apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert not (repo / "intelligence_community/woland").exists()
    assert (
        migrator(repo).apply(inventory, expected_digest=inventory.digest, quiesced=True).state
        == "ACTIVATED"
    )


def test_baseline_mutation_cannot_be_silently_accepted(tmp_path):
    repo, head = checkout(tmp_path)
    baseline = repo / "intelligence_community/nara/_archive/old.txt"
    baseline.parent.mkdir(parents=True)
    baseline.write_bytes(b"old archive bytes")
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    baseline.write_bytes(b"new archive bytes")
    with pytest.raises(IcMigrationRefusal, match="DESTINATION_CHANGED"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert baseline.read_bytes() == b"new archive bytes"
    assert not (repo / "intelligence_community/odni/migration/activation.json").exists()


def test_historical_directory_identity_and_missing_source_reader(tmp_path):
    from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
        intelligence_source_locator,
        resolve_source_directory,
    )

    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    origin = "_intelligence/_woland/runs/old"
    mapped = repo / "intelligence_community/woland/runs/old"
    assert intelligence_source_locator(repo, mapped) == origin
    old = repo / origin
    for path in old.iterdir():
        path.unlink()
    old.rmdir()
    assert resolve_source_directory(repo, origin) == mapped
    (mapped / "payload.bin").write_bytes(b"corrupt")
    with pytest.raises(IcMigrationRefusal, match="HISTORICAL_BYTES_MISMATCH"):
        intelligence_source_locator(repo, mapped)
    with pytest.raises(IcMigrationRefusal, match="HISTORICAL_BYTES_MISMATCH"):
        resolve_source_directory(repo, origin)


def test_real_destination_junction_refused_before_outside_write(tmp_path):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    outside = tmp_path / "outside"
    outside.mkdir()
    sentinel = outside / "keep.bin"
    sentinel.write_bytes(b"outside remains identical\r\n")
    (repo / "intelligence_community").mkdir(exist_ok=True)
    junction = repo / "intelligence_community/woland"
    subprocess.run(
        ["cmd", "/c", "mklink", "/J", str(junction), str(outside)], check=True, capture_output=True
    )
    assert junction.is_junction()
    before = {
        p.relative_to(outside).as_posix(): p.read_bytes() for p in outside.rglob("*") if p.is_file()
    }
    try:
        with pytest.raises(IcMigrationRefusal, match="REPARSE_REFUSED"):
            engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
        assert not (repo / "intelligence_community/odni/migration/activation.json").exists()
        after = {
            p.relative_to(outside).as_posix(): p.read_bytes()
            for p in outside.rglob("*")
            if p.is_file()
        }
        assert before == after
    finally:
        junction.rmdir()


def test_matching_digest_does_not_activate_malformed_inventory(tmp_path):
    from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
        CONTROL,
        json_bytes,
    )

    repo = tmp_path / "repo"
    control = repo / CONTROL
    control.mkdir(parents=True)
    raw = json_bytes(
        {
            "schema": "omega.ic.inventory.v1",
            "routing_profile": "omega.ic.routes.v1",
            "repository_root": str(repo),
            "source_revision": "a" * 40,
        }
    )
    (control / "inventory.json").write_bytes(raw)
    (control / "activation.json").write_bytes(
        json_bytes(
            {
                "schema": "omega.ic.activation.v1",
                "state": "ACTIVATED",
                "authority_effect": "None",
                "repository_root": str(repo),
                "source_revision": "a" * 40,
                "inventory_sha256": hashlib.sha256(raw).hexdigest(),
            }
        )
    )
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_INVALID"):
        intelligence_path(repo, "_intelligence/_woland/runs/new")


def test_hard_process_termination_partial_cannot_activate_and_resumes(tmp_path):
    import sys

    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    saved = tmp_path / "pinned-inventory.json"
    saved.write_bytes(inventory.bytes)
    child = """
import os, shutil, sys
from pathlib import Path
from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import IcMigration, MigrationInventory
from omega_engine_operating_system.infrastructure.checkout_lease import CheckoutLeaseManager
repo=Path(sys.argv[1]); inv=MigrationInventory.from_bytes(Path(sys.argv[2]).read_bytes())
def terminate(incoming, outgoing):
    outgoing.write(incoming.read(2)); outgoing.flush(); os.fsync(outgoing.fileno())
    os._exit(73)
shutil.copyfileobj=terminate
engine=IcMigration(repo, CheckoutLeaseManager(repo,state_root=repo/'intelligence_community/odni/oeos_control'))
engine.apply(inv,expected_digest=inv.digest,quiesced=True)
"""
    result = subprocess.run(
        [sys.executable, "-B", "-c", child, str(repo), str(saved)],
        cwd=Path.cwd(),
        capture_output=True,
    )
    assert result.returncode == 73, result.stderr.decode()
    assert not (repo / "intelligence_community/odni/migration/activation.json").exists()
    partials = list((repo / "intelligence_community/odni/migration/staging").glob("*.part"))
    assert len(partials) == 1 and partials[0].read_bytes() == b"\x00\xff"
    assert (
        migrator(repo).apply(inventory, expected_digest=inventory.digest, quiesced=True).state
        == "ACTIVATED"
    )
    assert (repo / "intelligence_community/woland/runs/old/payload.bin").read_bytes() == b"\x00\xff\r\n"
    assert partials[0].exists()  # retained partial has no activation authority


def test_unreadable_subtree_cannot_disappear_from_inventory(tmp_path, monkeypatch):
    import os

    repo, head = checkout(tmp_path)
    blocked = repo / "_intelligence/blocked"
    blocked.mkdir()
    (blocked / "evidence.bin").write_bytes(b"must be inventoried")
    real_scandir = os.scandir

    def denied(path):
        if Path(path) == blocked:
            raise PermissionError("injected actual scandir failure")
        return real_scandir(path)

    monkeypatch.setattr(os, "scandir", denied)
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_SCAN_UNAVAILABLE"):
        migrator(repo).plan("dbccpage/the_symbol_game", head, quiesced=True)
    assert not (repo / "intelligence_community/woland").exists()


def test_activation_is_final_publication_without_fallible_journal_after(tmp_path, monkeypatch):
    repo, head = checkout(tmp_path)
    engine = migrator(repo)
    inventory = engine.plan("dbccpage/the_symbol_game", head, quiesced=True)
    real_atomic = engine._atomic
    writes = []

    def failing_ancillary(relative, raw):
        writes.append(relative)
        if relative.endswith("state.json") and b"ACTIVATED" in raw:
            raise OSError("ancillary journal unavailable")
        real_atomic(relative, raw)

    monkeypatch.setattr(engine, "_atomic", failing_ancillary)
    receipt = engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert receipt.state == "ACTIVATED"
    assert writes[-1] == "intelligence_community/odni/migration/activation.json"


def test_inventory_sizes_share_native_signed_filesystem_bound():
    from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
        InventoryFile,
    )

    with pytest.raises(IcMigrationRefusal, match="INVENTORY_INVALID"):
        InventoryFile("_intelligence/a", "intelligence_community/nara/legacy/a", "a" * 64, 2**63)
