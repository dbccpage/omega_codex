"""Integrity residual: A3-L2-N5-0 freeze draft is documentation only.

AuthorityEffect: None.
Under OMEGA-RESEARCH-INTEGRITY-1 + rh_stop, a freeze draft must:
  - exist as named capital
  - declare NOT AUTHORIZED
  - not authorize derivation via rh_execute / authority gate
"""

from __future__ import annotations

import sys
from pathlib import Path

PLAYPEN = Path(__file__).resolve().parents[1]
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from omega_integrity.authority_gate import (  # noqa: E402
    Terminal,
    check_rh_derivation_allowed,
    run_if_authorized,
    gate_from_playpen,
)


def test_freeze_draft_exists_and_not_authorized() -> None:
    path = PLAYPEN / "proof" / "a3_l2_n5_0_symbol_freeze_draft.md"
    assert path.is_file()
    text = path.read_text(encoding="utf-8")
    assert "NOT AUTHORIZED" in text
    assert "AuthorityEffect:** None" in text or "AuthorityEffect: None" in text
    assert "W_5(F) = Q_5(F) - U_5(F)" in text or "W_5" in text
    assert "spawn_next_packet:** false" in text or "spawn_next_packet: false" in text
    # must not claim RH or inequality success
    assert "PROVES RH" not in text.upper()
    assert not _has_ascii_nonnegativity_claim(text)


def _has_ascii_nonnegativity_claim(text: str) -> bool:
    """Narrow ASCII claim guard; not a parser of arbitrary mathematical prose."""
    return "W5>=0" in "".join(text.split())


def test_ascii_claim_guard_does_not_erase_only_one_side_of_the_comparison() -> None:
    for text in ("W5 >= 0", "W5>=0", "W5\t>=\t0"):
        assert _has_ascii_nonnegativity_claim(text)
    assert not _has_ascii_nonnegativity_claim("W5 = Q5 - U5")


def test_derivation_still_blocked_under_stop(halted_root) -> None:
    """On a halted root -- not the live estate, whose halt state is operational."""
    r = check_rh_derivation_allowed(halted_root, packet_id="A3-L2-N5")
    assert r.terminal == Terminal.BLOCKED
    assert "stop" in r.reason.lower()


def test_freeze_draft_not_usable_as_execution_token() -> None:
    called = {"n": 0}

    def fn() -> int:
        called["n"] += 1
        return 1

    gate = gate_from_playpen(
        PLAYPEN, packet_id="OMEGA-RESEARCH-INTEGRITY-1", action_kind="integrity"
    )
    out = run_if_authorized(gate, fn)
    assert out.terminal == Terminal.REFUSED
    assert called["n"] == 0
