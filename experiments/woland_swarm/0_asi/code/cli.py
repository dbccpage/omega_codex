"""CLI entrypoint for the unified 0_asi program under woland_swarm."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

from zero_asi.solver import run_integrated_suite  # noqa: E402


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="0_asi unified Woland solver CLI")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--self-check", action="store_true", help="Run integrated verification suite and output JSON receipt")
    group.add_argument("--demo", action="store_true", help="Print compact human-readable status summary")
    args = parser.parse_args(argv)

    result = run_integrated_suite()
    ok = (
        result["authority_effect"] == "None"
        and result["authorized"] is False
        and result["integrated_pass"]["status"] == "PASS"
        and result["integrated_refusal"]["status"] == "REFUSED"
        and result["open_terms_and_bisim"]["sealed_blind_status"] == "INVARIANT"
        and result["open_terms_and_bisim"]["revealed_addr1_status"] == "SEPARATED"
        and result["open_terms_and_bisim"]["lamp_wired_status"] == "SEPARATED"
        and result["open_terms_and_bisim"]["destructive_two_bit_status"] == "SEPARATED"
    )

    if args.demo and not args.self_check:
        print(f"0_asi integrated suite: ok={ok}, authority_effect={result['authority_effect']}")
        print(f"  PASS receipt tape: {[t['letter'] for t in result['integrated_pass']['tape']]}")
        print(f"  REFUSED reason: {result['integrated_refusal']['tower_result']['reason']}")
        print(f"  OpenTerms/Bisim: {result['open_terms_and_bisim']}")
        print(f"  Quantum finite: {result['quantum_checks']}")
    else:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
