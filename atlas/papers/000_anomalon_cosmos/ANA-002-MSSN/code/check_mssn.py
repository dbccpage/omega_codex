"""Verify mssn.ebnf and its 22 declared public starts against test cases.

A passing parse is not a decoder, an evaluation, or an Aleph theorem.

Development evidence only; not a production parser or semantic verifier.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

def _find_repo_root(start: Path) -> Path:
    for candidate in start.parents:
        if (candidate / "atlas" / "papers" / "000_anomalon_cosmos" / "ANA-003-GEN" / "code" / "grammar").is_dir():
            return candidate
    raise FileNotFoundError(
        f"Could not locate atlas/papers/000_anomalon_cosmos/ANA-003-GEN/code/grammar above {start}"
    )


HERE = Path(__file__).resolve().parent
REPO = _find_repo_root(HERE)
_MSSN_GRAMMAR = (
    HERE.parent.parent / "ANA-051-PFP-SYMGAME" / "grammar" / "ANA-002-MSSN"
)
MSSN_EBNF_PATH = _MSSN_GRAMMAR / "mssn.ebnf"
CASES_PATH = _MSSN_GRAMMAR / "mssn_conformance_cases.json"

GRAMMAR_DIR = REPO / "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/code/grammar"
sys.path.insert(0, str(GRAMMAR_DIR))
from check_grammars import Grammar


def main() -> int:
    ebnf_source = MSSN_EBNF_PATH.read_text(encoding="utf-8")
    grammar = Grammar(ebnf_source)
    cases = json.loads(CASES_PATH.read_text(encoding="utf-8"))

    failures = []
    for c in cases:
        case_id = c["id"]
        start = c["start"]
        text = c["text"]
        expected = c["accept"]
        actual = grammar.accepts(start, text)
        if actual != expected:
            failures.append((case_id, start, text, expected, actual))

    if failures:
        print(f"FAILED: {len(failures)} cases failed:")
        for fid, start, text, exp, act in failures:
            print(f"  [{fid}] start={start} text={text!r} expected={exp} got={act}")
        return 1

    print(f"PASS: {len(cases)} cases accepted/refused across {len({c['start'] for c in cases})} starts in mssn.ebnf")
    print(f"Grammar source: {MSSN_EBNF_PATH}")
    print("AuthorityEffect: None.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
