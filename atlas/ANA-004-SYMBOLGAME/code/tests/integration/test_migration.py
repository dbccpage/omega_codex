"""Scenario G: a legacy generated contract and what replaced it."""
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


def test_the_ledger_accounts_for_every_deleted_twin():
    ledger = json.loads((CODE / "contract_migration.json").read_text())
    assert len(ledger["entries"]) == ledger["twins_deleted"] == 181
    for entry in ledger["entries"]:
        assert not (ROOT / entry["original_path"]).exists()
        assert (ROOT / entry["replacement"][0]).is_file()
