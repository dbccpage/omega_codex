#!/usr/bin/env python3
"""RH continuum work program — status CLI.

AuthorityEffect: None. Reports only. Runs no experiment and writes no receipt.

  python rh_program.py              # full board
  python rh_program.py --ready      # what can be started right now
  python rh_program.py --next       # the single cheapest ready step
  python rh_program.py --json       # machine-readable, for other models/agents
  python rh_program.py --check      # exit 1 if any step is FAILED_ACCEPTANCE

Statuses are computed from the tree, never read from the program file. See
omega_integrity/work_program.py for why there is no way to mark a step done.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

PLAYPEN = Path(__file__).resolve().parent
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from omega_integrity.work_program import (  # noqa: E402
    Status,
    WorkProgramError,
    critical_path,
    evaluate,
    ready_steps,
)

EFFORT_ORDER = {"hours": 0, "days": 1, "weeks": 2, "months": 3, "": 4}

GLYPH = {
    Status.DONE: "[x]",
    Status.READY: "[ ]",
    Status.BLOCKED_BY_DEPS: " . ",
    Status.BLOCKED_BY_AUTHORITY: "[!]",
    Status.FAILED_ACCEPTANCE: "[X]",
}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="RH continuum work program status")
    ap.add_argument("--ready", action="store_true", help="only steps that can start now")
    ap.add_argument("--next", action="store_true", help="the cheapest ready step")
    ap.add_argument("--json", action="store_true", help="machine-readable board")
    ap.add_argument("--check", action="store_true", help="exit 1 on any FAILED_ACCEPTANCE")
    ap.add_argument("--verbose", action="store_true", help="show every predicate")
    args = ap.parse_args(argv)

    try:
        states = evaluate(PLAYPEN)
    except WorkProgramError as exc:
        print(f"RH_PROGRAM: REFUSED: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(
            json.dumps(
                {
                    "program": "RH-CONTINUUM-LEDGER-1",
                    "authority_effect": "None",
                    "critical_path": critical_path(states),
                    "steps": [
                        {
                            "id": s.id,
                            "title": s.title,
                            "status": s.status.value,
                            "packet": s.packet,
                            "needs": list(s.needs),
                            "effort": s.effort,
                            "decisive": s.decisive,
                            "claim_type_on_discharge": s.claim_type_on_discharge,
                            "failing_checks": [
                                {"kind": c.kind, "detail": c.detail} for c in s.failing
                            ],
                        }
                        for s in states
                    ],
                },
                indent=1,
            )
        )
        return 0

    ready = sorted(ready_steps(states), key=lambda s: EFFORT_ORDER.get(s.effort, 4))

    if args.next:
        if not ready:
            print("nothing ready")
            return 0
        s = ready[0]
        print(f"{s.id}  {s.title}")
        print(f"  packet {s.packet} | effort {s.effort or 'unspecified'} | "
              f"discharges at {s.claim_type_on_discharge}")
        print(f"  unblocks: {', '.join(s.unblocks) or '(terminal)'}")
        print("  outstanding:")
        for c in s.failing:
            print(f"    - {c.kind}: {c.detail}")
        return 0

    shown = ready if args.ready else states
    counts: dict[Status, int] = {}
    for s in states:
        counts[s.status] = counts.get(s.status, 0) + 1

    width = max(len(s.id) for s in shown) if shown else 4
    for s in shown:
        mark = "*" if s.decisive else " "
        print(f"{GLYPH[s.status]}{mark} {s.id:<{width}}  {s.title}")
        if s.status is Status.BLOCKED_BY_DEPS:
            print(f"        {s.authority}")
        elif s.status is Status.BLOCKED_BY_AUTHORITY:
            print(f"        packet {s.packet}: {s.authority}")
        if args.verbose or s.status is Status.FAILED_ACCEPTANCE:
            for c in s.failing:
                print(f"        - {c.kind}: {c.detail}")

    print()
    print("  ".join(f"{k.value}={v}" for k, v in sorted(counts.items(), key=lambda kv: kv[0].value)))
    path = critical_path(states)
    if path:
        print("critical path: " + " -> ".join(path))
    print("* = decisive; either answer is a result")

    if args.check:
        broken = [s for s in states if s.status is Status.FAILED_ACCEPTANCE]
        if broken:
            print(
                "\nFAILED_ACCEPTANCE: "
                + ", ".join(s.id for s in broken)
                + "\n(a predicate that used to hold and stopped is a regression)",
                file=sys.stderr,
            )
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
