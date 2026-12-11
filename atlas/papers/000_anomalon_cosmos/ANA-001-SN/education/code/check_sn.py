"""Verify sn.ebnf and its declared public starts against test cases.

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
SN_EBNF_PATH = HERE.parent / "grammar" / "sn.ebnf"
CASES_PATH = HERE.parent / "grammar" / "sn_conformance_cases.json"

GRAMMAR_DIR = REPO / "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/code/grammar"
sys.path.insert(0, str(GRAMMAR_DIR))
from check_grammars import Grammar


def main() -> int:
    ebnf_source = SN_EBNF_PATH.read_text(encoding="utf-8")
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

    starts_covered = {c["start"] for c in cases}
    print(
        f"PASS: {len(cases)} cases accepted/refused across {len(starts_covered)} starts in sn.ebnf"
    )
    print(f"Grammar source: {SN_EBNF_PATH}")
    print("AuthorityEffect: None.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
