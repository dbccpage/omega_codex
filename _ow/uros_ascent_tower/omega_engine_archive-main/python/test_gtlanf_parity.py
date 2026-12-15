"""M10 — F7 parity leg, Python half: consume the SHARED frozen golden fixture.

The Rust half is omega_engine/crates/omega_pipelines/tests/gtlanf_parity.rs,
which reads the SAME file. The fixture's terminal_mapping is the declared
contract between the Python str spellings and the Rust Outcome arms — the
"str mirror" comment the Inspector flagged as an unexecutable claim is now
executed on both sides of one artifact.

THEORETICAL MINIMUM
  INVARIANT  Over every (terminal, payload) cell of the shared fixture:
             T(T(x)) == T(x); is_fixed(T(x)); T preserves the terminal;
             normalize(raw) equals the frozen normalized_expected; fixedness
             matches fixed_expected. The golden F1 packet byte-pin holds.
  BREAK      Either language drifts from the frozen payload family or the
             declared mapping; the shared file makes the drift a red test
             instead of a stale comment.
  WITNESS    Equality against fixture-frozen values only (no locally
             invented expectations).
  MUTATION   Change normalize_l to skip payload normalization -> the raw
             rows go red in BOTH languages.

AuthorityEffect: None throughout.
"""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from omega_pipelines.gtlanf import FinClaim, complete_t, is_fixed, normalize_l
from omega_replay import ReplayTracePacket

FIXTURE_RELATIVE = (
    "omega_engine/research/published/001_coda/007_gtla/tests/fixtures/"
    "gtlanf_parity_v1.json"
)


def _fixture() -> dict:
    override = os.environ.get("GTLA_PARITY_FIXTURE")
    path = (
        Path(override)
        if override
        else Path(__file__).resolve().parents[3] / FIXTURE_RELATIVE
    )
    return json.loads(path.read_text(encoding="utf-8"))


class Tags:
    """Concrete Normalize witness shared with the Rust side: sorted + deduped."""

    def __init__(self, values) -> None:
        self.values = list(values)

    def normalize(self) -> "Tags":
        return Tags(sorted(set(self.values)))

    def is_normal(self) -> bool:
        return self.normalize() == self

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Tags) and self.values == other.values

    def __repr__(self) -> str:
        return f"Tags({self.values!r})"


@pytest.fixture(scope="module")
def fixture() -> dict:
    return _fixture()


def test_fixture_declares_the_three_way_terminal_mapping(fixture: dict) -> None:
    mapping = fixture["terminal_mapping"]
    assert [row["python_str"] for row in mapping] == [
        "CheckPassed",
        "NoRule",
        "Refused",
    ]
    assert [row["rust_outcome"] for row in mapping] == [
        "Terminal(ExactRuleDerived)",
        "ScopedNegative(NoRule)",
        "Refused(Repair)",
    ]
    assert fixture["authority_effect"] == "None"


def test_f7_laws_hold_on_every_shared_cell(fixture: dict) -> None:
    payloads = fixture["tags_payloads"]
    normalized = fixture["normalized_expected"]
    fixed_expected = fixture["fixed_expected"]
    cells = 0
    for row in fixture["terminal_mapping"]:
        terminal = row["python_str"]
        for name, values in payloads.items():
            claim = FinClaim(terminal=terminal, payload=Tags(values))
            once = complete_t(claim)
            twice = complete_t(once)
            assert twice == once  # T idempotent
            assert is_fixed(once)  # image of T is fixed
            assert once.terminal == terminal  # terminal preserved, no minting
            assert once.payload == Tags(normalized[name])  # frozen normal form
            assert is_fixed(claim) is fixed_expected[name]
            nf = normalize_l(claim)
            assert nf.terminal == terminal
            assert nf.payload == Tags(normalized[name])
            cells += 1
    assert cells == 9  # 3 terminals x 3 payloads, same grid as the Rust side


def test_golden_f1_packet_byte_pin_from_the_shared_fixture(fixture: dict) -> None:
    packet = ReplayTracePacket(**fixture["golden_f1_packet"])
    assert packet.replay_hash == fixture["golden_f1_replay_hash"]
