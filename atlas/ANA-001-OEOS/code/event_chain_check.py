#!/usr/bin/env python3
"""OEOS SHA-256 event-chain checker (host layer).

Implements, byte for byte, the canonical encoding specified in
`EventChain.lean` (the Lean kernel module beside this file):

  encNat(n)        = n as 8 bytes, big-endian (n < 2**64)
  encBudget(b)     = encNat(steps) ++ encNat(wallSeconds) ++ encNat(costMicro)
  encodeEvent(e)   = tag byte ++ fields in constructor order
                     tags: enqueue 0, preflight 1, start 2,
                     finishExecution 3, verify 4, requestCancel 5,
                     cancel 6, provideInput 7, markUnknown 8, requeue 9,
                     resumeVerification 10, refuse 11, fail 12
                     execution dispositions: succeeded 0, needsInput 1,
                     refused 2, failed 3, statusUnknown 4, obstructed 5
                     verification dispositions: accepted 0, refused 1,
                     failed 2
  encodeEntry(prev, e) = prev_digest_bytes (32)
                         ++ encNat(len(encodeEvent(e))) ++ encodeEvent(e)
  digest_0         = genesis = 32 zero bytes
  digest_{i+1}     = SHA-256(encodeEntry(digest_i, event_i))

SHA-256 is computed here, in the host layer, by Python's `hashlib`
(OpenSSL-backed). Lean core has no SHA-256; the Lean module proves the
binding logic over an abstract digest function with collision-freeness
as an explicit hypothesis. This checker therefore establishes exactly:
the recorded event sequence, under this encoding, hashes to the claimed
head — relative to SHA-256 collision resistance. It does not establish
that the events occurred, that any execution was verified, or anything
about encrypted storage, isolation, or persistence (all fail-closed,
out of scope; see EVENT_CHAIN_RECEIPT.md).

Chain file format (JSON):
  {"events": [ <event>, ... ], "head": "<64 hex chars>"}
  <event> is one of:
    {"tag": "enqueue"}                                  (and the other
    {"tag": "preflight"}                                 nullary tags)
    {"tag": "start", "executor": 7,
     "budget": {"steps": 1, "wallSeconds": 1, "costMicro": 10}}
    {"tag": "finishExecution", "disposition": "succeeded",
     "budget": {"steps": 2, "wallSeconds": 3, "costMicro": 20}}
    {"tag": "verify", "verifier": 9, "attempt": 1,
     "disposition": "accepted"}
  An optional "genesis" field (64 hex chars) overrides the genesis
  digest; the specification fixes genesis to 32 zero bytes, so a chain
  recorded against any other genesis is refused as wrong-genesis.

Exit code 0 and "ACCEPT" iff the recomputed head equals the claimed
head; otherwise exit code 1 and "REFUSE <reason>".
"""

import hashlib
import json
import sys

GENESIS = bytes(32)

EXEC_DISPOSITIONS = {
    "succeeded": 0,
    "needsInput": 1,
    "refused": 2,
    "failed": 3,
    "statusUnknown": 4,
    "obstructed": 5,
}

VERIF_DISPOSITIONS = {"accepted": 0, "refused": 1, "failed": 2}

NULLARY_TAGS = {
    "enqueue": 0,
    "preflight": 1,
    "requestCancel": 5,
    "cancel": 6,
    "provideInput": 7,
    "markUnknown": 8,
    "requeue": 9,
    "resumeVerification": 10,
    "refuse": 11,
    "fail": 12,
}


def enc_nat(n: int) -> bytes:
    if not isinstance(n, int) or n < 0 or n >= 2**64:
        raise ValueError(f"encNat out of range: {n!r}")
    return n.to_bytes(8, "big")


def enc_budget(b: dict) -> bytes:
    return (
        enc_nat(b["steps"])
        + enc_nat(b["wallSeconds"])
        + enc_nat(b["costMicro"])
    )


def encode_event(e: dict) -> bytes:
    tag = e["tag"]
    if tag in NULLARY_TAGS:
        return bytes([NULLARY_TAGS[tag]])
    if tag == "start":
        return bytes([2]) + enc_nat(e["executor"]) + enc_budget(e["budget"])
    if tag == "finishExecution":
        return (
            bytes([3, EXEC_DISPOSITIONS[e["disposition"]]])
            + enc_budget(e["budget"])
        )
    if tag == "verify":
        return (
            bytes([4])
            + enc_nat(e["verifier"])
            + enc_nat(e["attempt"])
            + bytes([VERIF_DISPOSITIONS[e["disposition"]]])
        )
    raise ValueError(f"unknown event tag: {tag!r}")


def encode_entry(prev: bytes, e: dict) -> bytes:
    payload = encode_event(e)
    return prev + enc_nat(len(payload)) + payload


def chain_head(events, genesis: bytes = GENESIS) -> bytes:
    digest = genesis
    for e in events:
        digest = hashlib.sha256(encode_entry(digest, e)).digest()
    return digest


def check(chain: dict) -> tuple[bool, str]:
    genesis_hex = chain.get("genesis")
    if genesis_hex is not None and bytes.fromhex(genesis_hex) != GENESIS:
        return False, "wrong-genesis"
    events = chain["events"]
    claimed = bytes.fromhex(chain["head"])
    if len(claimed) != 32:
        return False, "malformed-head"
    actual = chain_head(events)
    if actual != claimed:
        return False, "head-mismatch"
    return True, "ok"


def main(argv) -> int:
    if len(argv) != 2:
        print("usage: event_chain_check.py <chain.json>", file=sys.stderr)
        return 2
    with open(argv[1], "r", encoding="utf-8") as f:
        chain = json.load(f)
    try:
        ok, reason = check(chain)
    except (ValueError, KeyError) as exc:
        print(f"REFUSE malformed: {exc}")
        return 1
    if ok:
        print(f"ACCEPT head={chain['head']} events={len(chain['events'])}")
        return 0
    print(f"REFUSE {reason}")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
