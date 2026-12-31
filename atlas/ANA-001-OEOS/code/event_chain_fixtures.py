#!/usr/bin/env python3
"""Generate the OEOS event-chain test fixtures into a directory.

The valid chain is the happy-path event sequence of `Tests.lean`
(admit is a request, not an `Event`; the events applied by `step` are
enqueue, preflight, start, finishExecution, verify), with the verify
event naming verifier 9 and attempt 1 as in the fixture path.

Fixtures:
  valid.json         the chain and its true head -> ACCEPT
  tampered.json      one payload field changed (finishExecution
                     costMicro 20 -> 21), head unchanged -> REFUSE
  reordered.json     events 2 and 3 (preflight, start) swapped,
                     head unchanged -> REFUSE
  truncated.json     last event dropped, head unchanged -> REFUSE
  wrong_genesis.json genesis field set to 32 bytes of 0x01,
                     head unchanged -> REFUSE (wrong-genesis)

Usage: event_chain_fixtures.py <output-dir>
"""

import copy
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from event_chain_check import GENESIS, chain_head  # noqa: E402

EVENTS = [
    {"tag": "enqueue"},
    {"tag": "preflight"},
    {
        "tag": "start",
        "executor": 7,
        "budget": {"steps": 1, "wallSeconds": 1, "costMicro": 10},
    },
    {
        "tag": "finishExecution",
        "disposition": "succeeded",
        "budget": {"steps": 2, "wallSeconds": 3, "costMicro": 20},
    },
    {"tag": "verify", "verifier": 9, "attempt": 1, "disposition": "accepted"},
]


def write(outdir: str, name: str, chain: dict) -> None:
    with open(os.path.join(outdir, name), "w", encoding="utf-8") as f:
        json.dump(chain, f, indent=2, sort_keys=True)
        f.write("\n")


def main(argv) -> int:
    outdir = argv[1]
    os.makedirs(outdir, exist_ok=True)
    head = chain_head(EVENTS).hex()

    write(outdir, "valid.json", {"events": EVENTS, "head": head})

    tampered = copy.deepcopy(EVENTS)
    tampered[3]["budget"]["costMicro"] = 21
    write(outdir, "tampered.json", {"events": tampered, "head": head})

    reordered = copy.deepcopy(EVENTS)
    reordered[1], reordered[2] = reordered[2], reordered[1]
    write(outdir, "reordered.json", {"events": reordered, "head": head})

    write(outdir, "truncated.json", {"events": EVENTS[:-1], "head": head})

    write(
        outdir,
        "wrong_genesis.json",
        {"events": EVENTS, "head": head, "genesis": (b"\x01" * 32).hex()},
    )

    assert GENESIS == bytes(32)
    print(f"fixtures written to {outdir}; valid head = {head}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
