"""The ownership ruling packet is complete and still proposed. AuthorityEffect: None."""

from __future__ import annotations

import re
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1] / "docs" / "governance" / "rust_ownership_ruling_2026-11-16.md"
PAIRS = (
    ("omega_symbol_game_runtime", "pfp_runtime"),
    ("omega_symbol_game", "pfp"),
    ("omega_woland", "core_adversary"),
    ("omega_epistemic_immune_system", "core_epistemic_immune_system"),
    ("omega_prompt_civilization", "core_prompt_civilization"),
    ("omega_operads", "core_operads"),
    ("omega_operad_canon", "core_operad_canon"),
    ("pfp_operads", "pfp_operads"),
    ("pfp_immune", "pfp_immune"),
)


def test_the_packet_is_proposed_and_names_its_decision() -> None:
    text = PACKET.read_text(encoding="utf-8")
    assert "Status: PROPOSED" in text
    assert "Decision: D-wo_005-1" in text
    assert "AuthorityEffect: None" in text


def test_every_pair_has_one_row_with_three_options_and_a_decision_line() -> None:
    text = PACKET.read_text(encoding="utf-8")
    for anomalon, pfp in PAIRS:
        rows = [line for line in text.splitlines() if f"`{anomalon}`" in line and f"`{pfp}`" in line]
        assert len(rows) == 1, (anomalon, pfp, rows)
        section = text.split(f"### {anomalon} / {pfp}", 1)[1].split("\n### ", 1)[0]
        for option in ("(a)", "(b)", "(c)"):
            assert option in section, (anomalon, option)
        assert re.search(r"^Jeremy's ruling: _+$", section, re.MULTILINE), anomalon


def test_the_packet_cites_the_codex_lines_and_receipts() -> None:
    text = PACKET.read_text(encoding="utf-8")
    for needle in ("e973e3db", "line 157", "line 568", "lines 562-566",
                   "evidence/pfp_native_body_drift/receipt.json",
                   "evidence/remaining_rust_body_drift/receipt.json",
                   "evidence/renamed_rust_body_index/receipt.json"):
        assert needle in text, needle
