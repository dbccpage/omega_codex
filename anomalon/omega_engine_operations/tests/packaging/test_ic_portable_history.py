"""Portable historical custody and pinned path equivalence controls."""

import hashlib
import shutil

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
    IcMigration,
    InventoryFile,
    MigrationInventory,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    HISTORY,
    IcMigrationRefusal,
    _bound_inventory,
    _casefold_table,
    historical_snapshot_path,
    intelligence_path,
    json_bytes,
    path_casefold,
    relative_parts,
    resolve_historical_path,
    resolve_source_directory,
)


def test_pinned_unicode_fold_and_scalar_paths():
    # Exhaustive oracle comparison against the declared CPython15.1 producer.
    import unicodedata

    if unicodedata.unidata_version != "15.1.0":
        pytest.skip("Exhaustive producer oracle requires Unicode15.1; runtime uses the pinned resource")
    text = "".join(chr(n) for n in range(0x110000) if not 0xD800 <= n <= 0xDFFF)
    assert path_casefold(text) == text.casefold()
    assert path_casefold("Straße/Σς/İ") == path_casefold("STRASSE/σσ/i\u0307")
    with pytest.raises(IcMigrationRefusal, match="UNSAFE_PATH"):
        relative_parts("_intelligence/bad\ud800")


def test_missing_or_corrupt_casefold_resource_refuses(monkeypatch):
    import omega_engine_operating_system.adapters.intelligence_custody.ic_routing as routing

    class Resource:
        def joinpath(self, _):
            return self

        def read_bytes(self):
            return b"{}"

    _casefold_table.cache_clear()
    monkeypatch.setattr(routing, "files", lambda _: Resource())
    with pytest.raises(IcMigrationRefusal, match="CASEFOLD_RESOURCE_INVALID"):
        path_casefold("a")
    _casefold_table.cache_clear()


@pytest.mark.parametrize("recorded_root", [None, "/old/checkout", r"C:\old\checkout", r"\\server\share\checkout"])
def test_canonical_default_and_portable_history_survive_new_checkout(tmp_path, recorded_root):
    repo = tmp_path / "old"
    repo.mkdir()
    origin = "_intelligence/_woland/runs/old/receipt.json"
    canonical = "intelligence_community/woland/runs/old/receipt.json"
    raw = b'{"old":true}\r\n'
    digest = hashlib.sha256(raw).hexdigest()
    inventory = MigrationInventory(
        recorded_root or str(repo),
        "dbccpage/the_symbol_game",
        "a" * 40,
        (InventoryFile(origin, canonical, digest, len(raw)),),
        ("_intelligence/_woland", "_intelligence/_woland/runs", "_intelligence/_woland/runs/old"),
        (),
    )
    folder = repo / HISTORY
    folder.mkdir(parents=True)
    (folder / "inventory.json").write_bytes(inventory.bytes)
    (folder / "receipt.json").write_bytes(
        json_bytes(
            {
                "schema": "omega.ic.portable_history.v1",
                "repository": inventory.repository,
                "source_revision": inventory.source_revision,
                "inventory_sha256": inventory.digest,
                "authority_effect": "None",
            }
        )
    )
    snapshot = repo / historical_snapshot_path(origin)
    snapshot.parent.mkdir(parents=True)
    snapshot.write_bytes(raw)
    target = repo / canonical
    target.parent.mkdir(parents=True)
    target.write_bytes(raw + b"new active bytes")
    clone = tmp_path / "another-checkout"
    shutil.copytree(repo, clone)
    assert intelligence_path(clone, origin) == clone / canonical
    assert _bound_inventory(clone).digest == inventory.digest
    assert resolve_historical_path(clone, origin) == clone / historical_snapshot_path(origin)
    assert (
        resolve_source_directory(clone, "_intelligence/_woland/runs/old")
        == (clone / historical_snapshot_path(origin)).parent
    )

    # Read-only historical resolution needs no checkout writer lock or Git mutation.
    class Lease:
        repository_root = clone.absolute()

    engine = IcMigration(clone, Lease())
    # A portable historical identity never authorizes migration into this clone.
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_IDENTITY_MISMATCH"):
        engine.apply(inventory, expected_digest=inventory.digest, quiesced=True)
    assert (
        engine.resolve_historical(origin, inventory_digest=inventory.digest, sha256=digest) == raw
    )
    (clone / historical_snapshot_path(origin)).write_bytes(raw + b"tamper")
    with pytest.raises(IcMigrationRefusal, match="HISTORICAL_BYTES_MISMATCH"):
        engine.resolve_historical(origin, inventory_digest=inventory.digest, sha256=digest)
    (clone / HISTORY / "inventory.json").write_bytes(inventory.bytes + b" ")
    with pytest.raises(IcMigrationRefusal, match="HISTORICAL_BINDING_MISMATCH"):
        _bound_inventory(clone)


@pytest.mark.parametrize("recorded_root", ["", "relative/checkout", r"C:relative", r"\root-relative"])
def test_portable_inventory_still_refuses_nonabsolute_roots(recorded_root):
    with pytest.raises(IcMigrationRefusal, match="INVENTORY_INVALID"):
        MigrationInventory(recorded_root, "dbccpage/the_symbol_game", "a" * 40, (), (), ())
