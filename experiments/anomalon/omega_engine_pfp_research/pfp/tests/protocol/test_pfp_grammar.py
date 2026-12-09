"""Targeted pytest suite for pfp.ebnf conformance verification.

AuthorityEffect: None. GenesisEffect: None.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# The education grammar tree is gone. The EBNF lives with the anomalon packet,
# and the parser lives with the cosmos grammar tools.
HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / ".git").exists())
EBNF_DIR = REPO / "experiments" / "anomalon" / "000_oepfp" / "grammar"
GRAMMAR_DIR = (
    REPO / "atlas" / "papers" / "000_anomalon_cosmos" / "ANA-003-GEN" / "code" / "grammar"
)
for _entry in (GRAMMAR_DIR, EBNF_DIR):
    if str(_entry) not in sys.path:
        sys.path.insert(0, str(_entry))
PFP_EBNF_PATH = EBNF_DIR / "pfp.ebnf"
CASES_PATH = EBNF_DIR / "pfp_conformance_cases.json"
from check_grammars import Grammar


@pytest.fixture(scope="module")
def pfp_grammar() -> Grammar:
    ebnf = PFP_EBNF_PATH.read_text(encoding="utf-8")
    return Grammar(ebnf)


def test_pfp_conformance(pfp_grammar: Grammar):
    cases = json.loads(CASES_PATH.read_text(encoding="utf-8"))
    for c in cases:
        start = c["start"]
        text = c["text"]
        expected = c["accept"]
        actual = pfp_grammar.accepts(start, text)
        assert actual == expected, (
            f"Case {c['id']} failed: text={text!r}, expected={expected}, got={actual}"
        )
