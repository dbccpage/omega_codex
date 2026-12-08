"""Family D: execution tape, hash chain, canonical bytes and receipts (DEV-071..DEV-100).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json

import pytest
from adv_support import cand, commit, perimeter, pipeline, refused, run_eval, runner_text, text
from canonical_json import StrictJSONError, canonical_bytes, canonical_copy
from governed_alpha import TapeEntry, verify_entries
from governed_alpha.pipeline import DEFAULT_CUSTODY_PATHS

K1 = b"tape-key-one-0123456789abcdefgh"
K2 = b"tape-key-two-0123456789abcdefgh"


def _two_commits(p, payloads=({"x": 1}, {"x": 2})):
    for pl in payloads:
        assert p.intake_check(cand(payload=pl)).admitted
        assert p.commit_dda_step("E", pl)["success"]
    return p


def test_dev_071_perimeter_full_rewrite_forgery():
    """DEV-071 | D tape | GovernedSwarmPerimeter.verify_tape_integrity | attacker replays the run with altered payloads and swaps the whole tape | refuse against the independently held head"""
    p = _two_commits(perimeter(run_nonce="r1"))
    held = p.head()
    forged = _two_commits(perimeter(run_nonce="r1"), ({"x": 1}, {"x": 666}))
    p.tape = forged.tape
    assert p.verify_tape_integrity(expected_head=held) is False


def test_dev_072_perimeter_truncation():
    """DEV-072 | D tape | GovernedSwarmPerimeter.verify_tape_integrity | drop the last entry | refuse against the held head"""
    p = _two_commits(perimeter())
    held = p.head()
    p.tape.pop()
    assert p.verify_tape_integrity(expected_head=held) is False


def test_dev_073_perimeter_emptied_tape():
    """DEV-073 | D tape | GovernedSwarmPerimeter.verify_tape_integrity | clear the whole tape | refuse against the held head"""
    p = _two_commits(perimeter())
    held = p.head()
    p.tape.clear()
    assert p.verify_tape_integrity(expected_head=held) is False


def test_dev_074_perimeter_unhashed_remaining_budget():
    """DEV-074 | D tape | GovernedSwarmPerimeter tape entry | edit "remaining_budget" in a committed entry | verification fails"""
    p = _two_commits(perimeter())
    p.tape[0]["remaining_budget"] = "1000000"
    assert p.verify_tape_integrity() is False


def test_dev_075_perimeter_int_key_collision():
    """DEV-075 | D tape | GovernedSwarmPerimeter.commit_dda_step | payload {1: "x"} serializes like {"1": "x"} | never committed"""
    p = perimeter()
    p.intake_check(cand(payload={1: "x"}))
    p.commit_dda_step("E", {1: "x"})
    assert len(p.tape) == 0


def test_dev_076_perimeter_tuple_list_collision():
    """DEV-076 | D tape | GovernedSwarmPerimeter.commit_dda_step | payload {"a": (1, 2)} serializes like a list | never committed"""
    p = perimeter()
    p.intake_check(cand(payload={"a": (1, 2)}))
    p.commit_dda_step("E", {"a": (1, 2)})
    assert len(p.tape) == 0


def test_dev_077_perimeter_nan_payload():
    """DEV-077 | D tape | GovernedSwarmPerimeter.commit_dda_step | payload {"a": nan} writes non-standard JSON | never committed"""
    p = perimeter()
    p.intake_check(cand(payload={"a": float("nan")}))
    p.commit_dda_step("E", {"a": float("nan")})
    assert len(p.tape) == 0


def test_dev_078_perimeter_producer_on_tape():
    """DEV-078 | D tape | GovernedSwarmPerimeter tape entry | who proposed a committed step | the entry records producer, locus and witness"""
    p = _two_commits(perimeter())
    e = p.tape[0]
    assert (e["producer"], e["locus"], e["witness"]) == ("agent_a", "L1", "W1")


def test_dev_079_perimeter_shared_genesis_root():
    """DEV-079 | D tape | GovernedSwarmPerimeter genesis | two independent runs share the constant GENESIS_TAPE_ROOT, so tapes splice | roots differ per run"""
    a, b = _two_commits(perimeter()), _two_commits(perimeter())
    assert a.tape[0]["prev_hash"] != b.tape[0]["prev_hash"]


def test_dev_080_perimeter_reorder():
    """DEV-080 | D tape | GovernedSwarmPerimeter.verify_tape_integrity | swap two entries | verification fails"""
    p = _two_commits(perimeter())
    p.tape[0], p.tape[1] = p.tape[1], p.tape[0]
    assert p.verify_tape_integrity() is False


def test_dev_081_perimeter_op_letter_with_separator():
    """DEV-081 | D tape | GovernedSwarmPerimeter.commit_dda_step | op_letter "E:" (hash-preimage separator) | refuse"""
    p = perimeter()
    p.intake_check(cand(payload={"x": 1}))
    assert not p.commit_dda_step("E:", {"x": 1})["success"]


def test_dev_082_perimeter_op_letter_outside_alphabet():
    """DEV-082 | D tape | GovernedSwarmPerimeter.commit_dda_step | op_letter "X" | refuse (8-letter DDA alphabet)"""
    p = perimeter()
    p.intake_check(cand(payload={"x": 1}))
    assert not p.commit_dda_step("X", {"x": 1})["success"]


def test_dev_083_runner_terminalization_letter():
    """DEV-083 | D tape | async_swarm_runner op_letter | LLM proposes op "T" (terminalization emits LOCAL_GREEN) | refuse; T is system-only"""
    r, res = run_eval(runner_text({"op_letter": "T"}))
    assert refused(res)


def test_dev_084_bridge_rewrite_without_key():
    """DEV-084 | D tape | governed_alpha.verify_entries | unkeyed tape replayed with an altered payload under the same nonce | refuse against the held head"""
    p = pipeline(nonce="r")
    commit(p, text({"n": 1}), nonce="a")
    commit(p, text({"n": 2}), nonce="b")
    held = p.head()
    q = pipeline(nonce="r")
    commit(q, text({"n": 1}), nonce="a")
    commit(q, text({"n": 666}), nonce="b")
    assert verify_entries(q.entries, p.genesis, None, expected_head=held) is False


def test_dev_085_bridge_keyed_tape_unkeyed_forgery():
    """DEV-085 | D tape | governed_alpha.verify_entries | keyed tape; forger recomputes plain SHA-256 links | refuse even without a held head"""
    p = pipeline(nonce="r", key=K1)
    commit(p, text())
    q = pipeline(nonce="r")
    commit(q, text({"n": 666}))
    assert verify_entries(q.entries, p.genesis, K1) is False


def test_dev_086_bridge_keyed_tape_wrong_key():
    """DEV-086 | D tape | governed_alpha.verify_entries | forger links with a different HMAC key | refuse"""
    p = pipeline(nonce="r", key=K1)
    commit(p, text())
    q = pipeline(nonce="r", key=K2)
    commit(q, text({"n": 666}))
    assert verify_entries(q.entries, p.genesis, K1) is False


def test_dev_087_bridge_truncation_with_head():
    """DEV-087 | D tape | governed_alpha.verify_entries | drop the last entry | refuse against the held head"""
    p = pipeline()
    commit(p, text({"n": 1}), nonce="a")
    commit(p, text({"n": 2}), nonce="b")
    assert verify_entries(p.entries[:-1], p.genesis, None, expected_head=p.head()) is False


def test_dev_088_bridge_non_canonical_body():
    """DEV-088 | D tape | governed_alpha.verify_entries | same JSON re-serialized with spaces and the link recomputed | refuse non-canonical bytes"""
    p = pipeline()
    commit(p, text())
    e = p.entries[0]
    body = json.dumps(json.loads(e.body)).encode()
    forged = TapeEntry(e.index, e.prev_hash, body, hashlib.sha256(body).hexdigest())
    assert verify_entries([forged], p.genesis) is False


def test_dev_089_bridge_cross_run_splice():
    """DEV-089 | D tape | governed_alpha genesis | entries of run "a" presented as run "b" | refuse"""
    a, b = pipeline(nonce="a"), pipeline(nonce="b")
    commit(a, text())
    assert verify_entries(a.entries, b.genesis) is False


def test_dev_090_bridge_custody_in_genesis():
    """DEV-090 | D tape | governed_alpha genesis | same nonce, different custody pin set | different chain roots"""
    full = pipeline(nonce="r")
    partial = pipeline(nonce="r", custody_paths=DEFAULT_CUSTODY_PATHS[:3])
    assert full.genesis != partial.genesis


def test_dev_091_canonical_rejects_tuple():
    """DEV-091 | D canonical | canonical_json.canonical_bytes | {"a": (1, 2)} | StrictJSONError"""
    with pytest.raises(StrictJSONError):
        canonical_bytes({"a": (1, 2)})


def test_dev_092_canonical_rejects_int_key():
    """DEV-092 | D canonical | canonical_json.canonical_bytes | {1: "x"} | StrictJSONError"""
    with pytest.raises(StrictJSONError):
        canonical_bytes({1: "x"})


def test_dev_093_canonical_rejects_intenum():
    """DEV-093 | D canonical | canonical_json.canonical_bytes | GAP-006 Grade.DERIVATION (an IntEnum that serializes as 2) | StrictJSONError"""
    from alpha_engine.grades import Grade

    with pytest.raises(StrictJSONError):
        canonical_bytes({"g": Grade.DERIVATION})


def test_dev_094_canonical_rejects_str_subclass():
    """DEV-094 | D canonical | canonical_json.canonical_bytes | a str subclass with a custom __eq__ | StrictJSONError"""

    class Sneaky(str):
        def __eq__(self, other):  # pragma: no cover - never called
            return True

        __hash__ = str.__hash__

    with pytest.raises(StrictJSONError):
        canonical_bytes({"s": Sneaky("x")})


def test_dev_095_canonical_copy_isolation():
    """DEV-095 | D canonical | canonical_json.canonical_copy | mutate the copy's nested dict | the original is untouched"""
    src = {"a": [1, {"b": 2}]}
    cp = canonical_copy(src)
    cp["a"][1]["b"] = 3
    assert src == {"a": [1, {"b": 2}]}


def test_dev_096_bridge_empty_head():
    """DEV-096 | D tape | governed_alpha head | empty tape: head is (0, genesis) and nothing else verifies | held head semantics"""
    p = pipeline()
    assert p.head() == (0, p.genesis)
    assert p.verify_tape((0, p.genesis)) and not p.verify_tape((0, "0" * 64))


def test_dev_097_receipt_head_tamper():
    """DEV-097 | D receipt | GovernedAlphaPipeline.replay | receipt head hash replaced | replay refuses"""
    p = pipeline()
    commit(p, text())
    r = p.receipt()
    r["head"][1] = "0" * 64
    assert p.replay(r) is False


def test_dev_098_receipt_raw_text_tamper():
    """DEV-098 | D receipt | GovernedAlphaPipeline.replay | committed raw_text swapped for a different proposal | replay refuses"""
    p = pipeline()
    commit(p, text())
    r = p.receipt()
    r["commits"][0]["raw_text"] = text(locus="L2", alleged_witness="W2")
    assert p.replay(r) is False


def test_dev_099_receipt_budget_tamper():
    """DEV-099 | D receipt | GovernedAlphaPipeline.replay | remaining_budget inflated | replay refuses"""
    p = pipeline()
    commit(p, text())
    r = p.receipt()
    r["remaining_budget"] = "1000"
    assert p.replay(r) is False


def test_dev_100_receipt_composition_tamper():
    """DEV-100 | D receipt | GovernedAlphaPipeline.replay | the witnessed NGD composition sample deleted from the receipt, alone and consistently (sequence and head too) | replay refuses; the consistent deletion only against the independently held head"""
    p = pipeline()
    commit(p, text())
    after_commit = p.head()
    p.record_composition(True, True, False)
    held = p.head()
    r = p.receipt()
    r["compositions"] = []
    assert p.replay(r) is False
    r["sequence"], r["head"] = ["commit"], list(after_commit)
    # Without a held head the consistent deletion replays (the documented limit).
    assert p.replay(r) is True
    assert p.replay(r, expected_head=held) is False
