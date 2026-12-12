"""
Unit tests for the governed_alpha bridge (GAP-007 x GAP-006): solver-path validation,
constructor refusals and tape verification branches. The adversarial suite lives in
tests/adversarial; these cover the remaining refusal branches.
AuthorityEffect: None.
"""

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent / "adversarial"))

from adv_support import KEY, commit, decl, evaluate, pipeline, text  # noqa: E402
from dda_solver_tool import DDASolverTool  # noqa: E402
from governed_alpha import (  # noqa: E402
    AnchoredTape,
    Authorizer,
    BridgeLicense,
    GovernedAlphaPipeline,
    TapeEntry,
    Verdict,
    genesis_hash,
    verify_entries,
)

CYCLE = [["a", "b"], ["b", "c"], ["c", "a"]]


def _solver_eval(solver_input, op="E", witness="W1"):
    return evaluate(
        pipeline(), text({"op_letter": op, "solver_input": solver_input}, alleged_witness=witness)
    )


def test_residual_projection_witness_is_recomputed():
    defect = {("a", "b"): Fraction(2), ("b", "c"): Fraction(4), ("c", "a"): Fraction(3)}
    wid = (
        DDASolverTool()
        .project_residual_circulation([tuple(e) for e in CYCLE], defect, locus="L1")
        .witness_id
    )
    ev = _solver_eval(
        {"operation": "R", "cycle_edges": CYCLE, "defect": {"a->b": "2", "b->c": "4", "c->a": "3"}},
        "R",
        wid,
    )
    assert ev.admissible and ev.witness_digest


@pytest.mark.parametrize(
    "solver_input, op",
    [
        ({"operation": "R", "cycle_edges": CYCLE, "defect": {}, "extra": 1}, "R"),
        ({"operation": "R", "cycle_edges": CYCLE[:2], "defect": {}}, "R"),
        (
            {"operation": "R", "cycle_edges": [["a", "b"], ["c", "d"], ["d", "a"]], "defect": {}},
            "R",
        ),
        (
            {
                "operation": "R",
                "cycle_edges": [
                    ["a", "b"],
                    ["b", "c"],
                    ["c", "a"],
                    ["a", "d"],
                    ["d", "e"],
                    ["e", "a"],
                ],
                "defect": {},
            },
            "R",
        ),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [["a", "b"]], "defect": {}}, "R"),
        (
            {
                "operation": "E",
                "vertices": ["a", "b"],
                "edges": [["a", "b"]],
                "defect": {},
                "extra": 1,
            },
            "E",
        ),
        ({"operation": "E", "vertices": [], "edges": [["a", "b"]], "defect": {}}, "E"),
        ({"operation": "E", "vertices": ["a", "a"], "edges": [["a", "b"]], "defect": {}}, "E"),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [], "defect": {}}, "E"),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [["a"]], "defect": {}}, "E"),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [["a", "a"]], "defect": {}}, "E"),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [["a", "z"]], "defect": {}}, "E"),
        (
            {
                "operation": "E",
                "vertices": ["a", "b"],
                "edges": [["a", "b"], ["b", "a"]],
                "defect": {},
            },
            "E",
        ),
        ({"operation": "E", "vertices": ["a", "b"], "edges": [["a", "b"]], "defect": []}, "E"),
        (
            {
                "operation": "E",
                "vertices": ["a", "b"],
                "edges": [["a", "b"]],
                "defect": {"b->a": "1"},
            },
            "E",
        ),
        (
            {
                "operation": "E",
                "vertices": ["a", "b"],
                "edges": [["a", "b"]],
                "defect": {"a->b": "0.5"},
            },
            "E",
        ),
        (
            {
                "operation": "E",
                "vertices": ["a", "b"],
                "edges": [["a", "b"]],
                "defect": {},
                "gauge_vertex": "z",
            },
            "E",
        ),
        (
            {
                "operation": "E",
                "vertices": ["a", "b", "c"],
                "edges": [["a", "b"], ["b", "c"], ["c", "a"]],
                "defect": {"a->b": "1", "b->c": "1", "c->a": "1"},
            },
            "E",
        ),
    ],
)
def test_solver_input_refusals(solver_input, op):
    ev = _solver_eval(solver_input, op)
    assert ev.verdict is Verdict.REFUSED_SOLVER_INPUT


def test_stage_refusals_and_obstruction():
    obj = json.loads(text())
    del obj["carrier_type"]
    assert evaluate(pipeline(), json.dumps(obj)).verdict is Verdict.REFUSED_SCHEMA_INVALID
    assert (
        evaluate(pipeline(), text(status="promoted")).verdict is Verdict.REFUSED_AUTHORITY_SMUGGLING
    )
    assert evaluate(pipeline(), text({"op_letter": "Q"})).verdict is Verdict.REFUSED_OP_LETTER
    ev = evaluate(pipeline(), text({"declaration": decl("OTHER")}))
    assert ev.verdict is Verdict.REFUSED_WITNESS_MISMATCH
    assert ev.obstruction().as_terminal().startswith("NO_REFUSED_WITNESS_MISMATCH")
    assert evaluate(pipeline(), text()).obstruction() is None


def test_constructor_and_propose_refusals(tmp_path):
    base = dict(
        loci={"L1"}, witnesses={"W1": "L1"}, initial_budget=5, authorizers={"h": KEY}, run_nonce="r"
    )
    for bad in (
        {"loci": set()},
        {"witnesses": {"W1": "L9"}},
        {"initial_budget": True},
        {"authorizers": {"h": b"short"}},
        {"run_nonce": "bad nonce"},
        {"custody_root": tmp_path},
        {"custody_paths": ()},
    ):
        with pytest.raises((ValueError, FileNotFoundError)):
            GovernedAlphaPipeline(**{**base, **bad})
    p = GovernedAlphaPipeline(**base)
    assert p.config_digest and p.refusals == ()
    with pytest.raises(TypeError):
        p.propose(b"bytes", "agent")
    with pytest.raises(ValueError):
        p.propose("{}", "bad producer")
    with pytest.raises(ValueError):
        Authorizer("bad granter", KEY)
    with pytest.raises(ValueError):
        Authorizer("h", b"short")
    ev = evaluate(p, text())
    with pytest.raises(ValueError):
        Authorizer("h", KEY).grant(ev, "bad nonce")
    assert p.authorize("not an evaluation", "nor a license") is None
    assert p.refusals and p.refusals[-1].startswith("NO_AUTHORIZATION")
    with pytest.raises(TypeError):
        p.record_composition(1, True, True)


def test_license_with_non_string_field_does_not_verify():
    assert BridgeLicense("h", "d", "E", "n", 5).verify(KEY) is False


def test_promotion_refuses_tampered_tape():
    p = pipeline()
    commit(p, text())
    e = p.entries[0]
    p._tape._entries[0] = TapeEntry(
        e.index, e.prev_hash, e.body.replace(b'"L1"', b'"L2"'), e.current_hash
    )
    assert p.promote("LOCAL_GREEN_FOR_SCOPE")[0] is False


def test_replay_refusals():
    p = pipeline()
    commit(p, text())
    good = p.receipt()
    assert p.replay(good, expected_head=p.head())
    assert p.replay(good, expected_head=(0, p.genesis)) is False
    assert p.replay({**good, "schema": "other"}) is False
    assert p.replay({**good, "custody_digest": "0" * 64}) is False
    assert p.replay({**good, "custody_pins": good["custody_pins"][:-1]}) is False
    assert p.replay({**good, "sequence": ["unknown"]}) is False
    assert (
        p.replay(
            {
                **good,
                "commits": [
                    {
                        **good["commits"][0],
                        "license": {**good["commits"][0]["license"], "mac": "0" * 64},
                    }
                ],
            }
        )
        is False
    )
    assert p.replay("not a receipt") is False


def test_tape_refusals():
    with pytest.raises(ValueError):
        genesis_hash("", "c")
    with pytest.raises(ValueError):
        AnchoredTape("n", "c", mac_key=b"short")
    tape = AnchoredTape("n", "c")
    with pytest.raises(ValueError):
        tape.prepare({"index": 1})
    entry = tape.prepare({"x": 1})
    tape.append_prepared(entry)
    with pytest.raises(ValueError):
        tape.append_prepared(entry)
    assert verify_entries([object()], tape.genesis) is False
    bad_json = TapeEntry(0, tape.genesis, b"{not json", entry.current_hash)
    assert verify_entries([bad_json], tape.genesis) is False
    wrong_index = TapeEntry(
        0, tape.genesis, entry.body.replace(b'"index":0', b'"index":7'), entry.current_hash
    )
    assert verify_entries([wrong_index], tape.genesis) is False
