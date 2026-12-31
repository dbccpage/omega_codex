"""Scenario G: a legacy generated contract and what replaced it."""
import hashlib
import json
from pathlib import Path

import yaml

from frontend.contracts import ContractDescriptor

CODE = Path(__file__).resolve().parents[2]
ROOT = CODE.parent


def test_legacy_twin_data_survives_in_the_yaml():
    legacy = json.loads((CODE / "tests/fixtures/legacy_twin_candidate_proposal.json").read_text())
    current = yaml.safe_load((ROOT / "docs/packet_candidate_proposal_v2_0_0.contract.yaml").read_text())
    assert legacy == current
    model = ContractDescriptor.model_validate(current)
    assert model.contract_id == legacy["contract_id"]
    assert model.model_dump(exclude_unset=True) == legacy, "no field is dropped or defaulted"


def test_every_retained_contract_yaml_loads():
    paths = [*ROOT.glob("docs/*.contract.yaml"), *ROOT.glob("prompts/*.contract.yaml")]
    for path in paths:
        ContractDescriptor.model_validate(yaml.safe_load(path.read_text()))
    assert len(paths) >= 181


def test_the_ledger_accounts_for_every_retired_module():
    ledger = json.loads((CODE / "contract_migration.json").read_text())
    assert len(ledger["entries"]) == ledger["retirement"]["count"] == 181
    for entry in ledger["entries"]:
        assert entry["data_equal"]
        assert not (ROOT / entry["retired"]).exists()
        kept = (ROOT / entry["kept"]).read_bytes()
        assert hashlib.sha256(kept).hexdigest() == entry["kept_sha256"], entry["kept"]


def test_a_missing_contract_id_stays_missing():
    """One retired class filled in 'urn:omega:unnamed'. The replacement says None."""
    ledger = json.loads((CODE / "contract_migration.json").read_text())
    unnamed = []
    for entry in ledger["entries"]:
        data = yaml.safe_load((ROOT / entry["kept"]).read_text())
        if "contract_id" not in data:
            unnamed.append(entry)
            assert ContractDescriptor.model_validate(data).contract_id is None
    assert [e["retired"] for e in unnamed] == ["docs/pcc_obstruction_contract.py"]
    assert [e["retired"] for e in ledger["entries"] if e["differences"]] == ["docs/pcc_obstruction_contract.py"]
    data = yaml.safe_load((ROOT / unnamed[0]["kept"]).read_text())
    assert data["packet_id"] == "urn:omega:packet:omega:pcc_obstruction:v1.0.0", "its real name is here"
