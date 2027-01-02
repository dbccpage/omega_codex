import pytest
from pydantic import ValidationError

import coda_contracts as contracts


def test_every_contract_has_its_own_id():
    groups = (
        contracts.RUST_STATE_CONTRACTS
        + contracts.RUST_FILE_CONTRACTS
        + contracts.EXECUTION_CONTRACTS
        + contracts.PACKET_CONTRACTS
    )
    assert len(contracts.CONTRACTS) == len(groups)


def test_rule_specs_are_in_pipeline_order():
    layers = [spec.layer.split()[1] for spec in contracts.RULE_SPECS]
    assert layers == [str(n) for n in range(1, 10)]


def test_unknown_contract_field_is_refused():
    data = contracts.RUST_FILE_CONTRACTS[0].model_dump()
    with pytest.raises(ValidationError):
        contracts.RustFileContract(**data, unexpected=True)
