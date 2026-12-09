"""The retired WAS consolidation replay harness must refuse, typed, and write nothing.

AuthorityEffect: None.
"""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.domain.rop.result import Err, Refusal
from anomalon.omega_engine.operations.infrastructure.was_shadow_replay_harness import (
    run_was_consolidation_replay,
)


@pytest.fixture
def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent.parent


def test_harness_refuses_as_runtime_retired_and_writes_no_receipt(
    repo_root: Path, tmp_path: Path
) -> None:
    receipt_file = tmp_path / "test_was_consolidation_receipt.json"

    result = run_was_consolidation_replay(
        repo_root=repo_root,
        output_receipt_path=receipt_file,
    )

    assert isinstance(result, Err)
    refusal = result.unwrap_err()
    assert type(refusal) is Refusal
    assert refusal.code == "RUNTIME_RETIRED"
    assert refusal.locus == "anomalon.omega_engine.operations.infrastructure.was_shadow_replay_harness"
    assert "omega_engine/crates_rs/omega_operad_theory" in refusal.message
    assert not receipt_file.exists()
    with pytest.raises(ValueError):
        result.unwrap()
