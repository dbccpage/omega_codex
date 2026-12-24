"""F7 frozen-fixture tests for the sealed GtlaNf reference interpreter.

frozen_fixtures_v1.md F7: ``t(t(x)) == t(x)``; ``is_fixed(t(x))``; direct
Python construction of GtlaNf refused after sealing; identical terminal +
payload round-trip on the golden claim fixture (terminal ``"CheckPassed"``,
payload = the F1 packet dict, byte-pinned via omega_replay's canonical
discipline). Tests invoke repository code only — no mocks.
"""

from __future__ import annotations

import pytest

from omega_pipelines.gtlanf import (
    FinClaim,
    GtlaNf,
    complete_t,
    include_i,
    is_fixed,
    normalize_l,
)
from omega_replay import ReplayTracePacket

GOLDEN_F1_REPLAY_HASH = (
    "00d4f4499db810b77f6a16320e6ea2ff7ce13065532d0aaec140bc1e81b89351"
)
GOLDEN_F1_PACKET = {
    "paper_sha256": "541a24e49c97ec678db613d09aa06dda12497853d79975db3dc46cca5e7cb18e",
    "proposal_sha256": "a" * 64,
    "gate_receipt_sha256": "b" * 64,
    "loop_pass": 1,
    "step_index": 1,
    "status": "CheckPassed",
}


class Tags:
    """Concrete Normalize witness mirroring the Rust test payload (sorted+deduped)."""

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


# Representative terminal classes across the three-way cosmos (str mirror of
# the Rust Outcome arms; parity claimed only for the frozen golden fixtures).
TERMINALS = ("CheckPassed", "NoRule", "Refused")


def _samples() -> list[FinClaim[Tags]]:
    payloads = [
        Tags([3, 1, 2, 1]),  # not normal (unsorted, dup)
        Tags([1, 2, 3]),  # already normal
        Tags([]),  # normal (empty)
    ]
    return [
        FinClaim(terminal=terminal, payload=Tags(list(p.values)))
        for terminal in TERMINALS
        for p in payloads
    ]


def test_f7_direct_construction_of_gtlanf_is_sealed() -> None:
    with pytest.raises(TypeError, match="key"):
        GtlaNf(terminal="CheckPassed", payload=Tags([1]))  # type: ignore[call-arg]
    with pytest.raises(TypeError, match="sealed"):
        GtlaNf(object(), "CheckPassed", Tags([1]))


def test_f7_gtlanf_is_immutable() -> None:
    nf = normalize_l(FinClaim(terminal="CheckPassed", payload=Tags([2, 1])))
    with pytest.raises(AttributeError):
        nf.terminal = "Refused"  # type: ignore[misc]


def test_f7_t_is_idempotent() -> None:
    for claim in _samples():
        once = complete_t(claim)
        twice = complete_t(once)
        assert twice == once, f"T(T(x)) must equal T(x) for {claim!r}"


def test_f7_t_image_is_always_fixed() -> None:
    for claim in _samples():
        assert is_fixed(complete_t(claim)), "T(x) must be T-fixed"


def test_f7_fixed_points_are_exactly_normal_payloads() -> None:
    for claim in _samples():
        normal = claim.payload.is_normal()
        assert (complete_t(claim) == claim) is normal
        assert is_fixed(claim) is normal


def test_f7_normalizing_an_included_normal_form_is_identity() -> None:
    for claim in _samples():
        a = normalize_l(claim)
        assert normalize_l(include_i(a)) == a, "L∘I must be identity on GTLANF"


def test_f7_t_preserves_terminal_class() -> None:
    for claim in _samples():
        assert complete_t(claim).terminal == claim.terminal


def test_f7_golden_claim_round_trip() -> None:
    """Golden claim fixture: terminal 'CheckPassed', payload = F1 packet dict."""
    claim = FinClaim(terminal="CheckPassed", payload=dict(GOLDEN_F1_PACKET))

    nf = normalize_l(claim)
    assert nf.terminal == "CheckPassed"
    assert nf.payload == GOLDEN_F1_PACKET

    back = include_i(nf)
    assert back == claim

    completed = complete_t(claim)
    assert completed.terminal == "CheckPassed"
    assert completed.payload == GOLDEN_F1_PACKET
    assert is_fixed(claim)  # dict payload has no normalize: carried unchanged

    # Byte-level pin via the live owner's canonical discipline: the payload
    # dict reconstructs the F1 packet whose replay hash is frozen.
    assert ReplayTracePacket(**completed.payload).replay_hash == GOLDEN_F1_REPLAY_HASH
