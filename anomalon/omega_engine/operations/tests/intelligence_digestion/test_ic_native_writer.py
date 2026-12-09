"""Real Python-to-native canonical bundle persistence; no providers or admission."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import pytest

from anomalon.omega_engine.os.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
    json_bytes,
)
from anomalon.omega_engine.operations.infrastructure.intelligence_digestion.collection import (
    DurableIntelligenceCollector,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.native_bout import run_native_bout
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    DigestionReceipt,
    IntelligenceDigestionService,
)


def _activate(root: Path) -> None:
    control = root / "intelligence_community/odni/migration"
    control.mkdir(parents=True)
    inventory = json_bytes({"schema": "omega.ic.inventory.v1", "routing_profile": "omega.ic.routes.v1",
                            "repository_root": str(root), "source_revision": "a" * 40,
                            "repository": "dbccpage/the_symbol_game", "authority_effect": "None",
                            "files": [], "directories": [], "destination_baseline": []})
    (control / "inventory.json").write_bytes(inventory)
    (control / "activation.json").write_bytes(json_bytes({
        "schema": "omega.ic.activation.v1", "state": "ACTIVATED", "authority_effect": "None",
        "repository_root": str(root), "source_revision": "a" * 40,
        "inventory_sha256": hashlib.sha256(inventory).hexdigest(),
    }))


@pytest.mark.parametrize("active", [False, True])
def test_real_native_writer_to_queue_and_discovery_uses_canonical_default(tmp_path, active):
    binary = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    if not binary:
        pytest.skip("explicit native host is required for this integration control")
    assert Path(binary).is_file()
    if active:
        _activate(tmp_path)
    result = run_native_bout("canonical_native", "Bounded canonical writer fixture", repo_root=tmp_path,
                             ledger_path=tmp_path / "calls.jsonl", bout_id="canonical1", live=False,
                             environ={})
    assert result.is_ok, result
    outcome = result.unwrap()
    assert outcome.is_check_passed is False
    folder = Path(outcome.receipt_path).parent
    assert folder.parent == tmp_path / "intelligence_community/darpa/woland/runs"
    frozen = {path.name: path.read_bytes() for path in folder.iterdir()}
    assert set(frozen) == {"novella.md", "dda_actions.jsonl", "ddc.jsonl", "summary.json", "receipt.json"}
    assert frozen["dda_actions.jsonl"] == frozen["ddc.jsonl"]
    assert json.loads(frozen["summary.json"])["authority_effect"] == "None"
    collector = DurableIntelligenceCollector(tmp_path)
    first = collector.collect(folder, outcome=outcome.status, origin="woland", producer_id="omega_woland")
    reopened = DurableIntelligenceCollector(tmp_path)
    assert reopened.pending_work()[0]["work_key"] == first.work_key
    service = IntelligenceDigestionService(tmp_path, collection=reopened, intelligence_path=intelligence_path, native_support=DefaultNativeOperationPort())
    receipt = DigestionReceipt("fixture", "fixture", "None", 0, 0)
    discovered = service._source_work_items(receipt)
    assert len(discovered) == 1
    assert discovered[0].run_path == folder
    assert discovered[0].work_keys == (first.work_key,)
    assert not receipt.errors
    assert {path.name: path.read_bytes() for path in folder.iterdir()} == frozen
    assert not (tmp_path / "_intelligence").exists()
    # Fixture seats emit no SGT packet; this control attests only the five sealed files.
