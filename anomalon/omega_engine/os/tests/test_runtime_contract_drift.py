"""The Python seam agrees with the runtime contract the binary publishes. AuthorityEffect: None.

``--describe-runtime`` (v2) lists, per action, the request byte ceiling and the input binding,
derived in Rust from the dispatch table. ``ffi.py`` still keeps its own copy of both, because
it checks them before and after every call. This test fails, by action, wherever the copy and
the published contract differ, so the copy cannot drift silently. It needs a built host.
"""

from __future__ import annotations

import json
import subprocess

import pytest

from anomalon.omega_engine.os.adapters.rust_host import ffi
from anomalon.omega_engine.operations.domain.rop.result import Err

LOCATED = ffi.locate_host_binary()
pytestmark = pytest.mark.skipif(
    isinstance(LOCATED, Err), reason="native Symbol Game host is not built"
)


@pytest.fixture(scope="module")
def contract() -> dict:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    described = json.loads(completed.stdout)
    assert described["schema_version"] == "omega.symbol-game.runtime-description.v2"
    assert described["authority_effect"] == "None"
    return {entry["action"]: entry for entry in described["actions"]}


def test_every_published_binding_is_checked_by_the_seam(contract) -> None:
    published = {
        action: (entry["input_binding"]["subject"], entry["input_binding"]["domain"])
        for action, entry in contract.items()
        if entry["input_binding"] is not None
    }
    mirrored = dict(ffi._INPUT_BINDINGS)
    missing = sorted(set(published) - set(mirrored))
    extra = sorted(set(mirrored) - set(published))
    differing = sorted(a for a in set(published) & set(mirrored) if published[a] != mirrored[a])
    assert (missing, extra, differing) == ([], [], [])


def test_every_published_ceiling_is_the_seam_ceiling(contract) -> None:
    differing = {
        action: (entry["max_request_bytes"], ffi.runtime_request_byte_limit(action))
        for action, entry in contract.items()
        if entry["max_request_bytes"] != ffi.runtime_request_byte_limit(action)
    }
    assert differing == {}


def test_the_contract_lists_every_advertised_adapter(contract) -> None:
    completed = subprocess.run(
        [str(LOCATED.value.binary), "--describe-runtime"],
        capture_output=True, timeout=60, check=True,
    )
    adapters = json.loads(completed.stdout)["adapters"]
    assert sorted({entry["adapter"] for entry in contract.values()}) == sorted(adapters)
