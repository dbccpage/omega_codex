"""Python models against the schema the Rust engine emits, and values crossing
the boundary in both directions."""
import json
from pathlib import Path
from typing import get_args

from hypothesis import HealthCheck, given, settings, strategies as st

from frontend import contracts
from frontend.infrastructure import engine
from tests import reference

CODE = Path(__file__).resolve().parents[2]
CASES = [json.loads(line) for line in (CODE / "tests/fixtures/host_cases.jsonl").read_text().splitlines()]
SCHEMA = engine.call("schema")


def shape(schema):
    return set(schema.get("properties", {})), set(schema.get("required", []))


def rust_def(name):
    for root in SCHEMA.values():
        if name in root.get("definitions", {}):
            return root["definitions"][name]
    raise KeyError(name)


def test_object_fields_and_required_sets_match():
    for model, rust in [(contracts.ProblemSpec, SCHEMA["problem"]), (contracts.Proposal, SCHEMA["proposal"]),
                        (contracts.Edge, rust_def("Edge"))]:
        assert shape(model.model_json_schema(by_alias=True)) == shape(rust), model.__name__
        assert rust["additionalProperties"] is False


def test_move_variants_match():
    rust = {v["properties"]["op"]["enum"][0]: shape(v) for v in rust_def("Move")["oneOf"]}
    python = {get_args(m.model_fields["op"].annotation)[0]: shape(m.model_json_schema())
              for m in (contracts.Cut, contracts.VerifyZero, contracts.VerifyDual, contracts.Retract, contracts.Assert)}
    assert python == rust


def test_rational_pattern_accepts_no_more_than_rust():
    problem = CASES[0]["problem"]
    for text in ["0", "1", "-1", "3/4", "-0", "01", "2/4", "4/1", "1/0", "+1", " 1", "1 "]:
        sent = {**problem, "claims": [text] * len(problem["claims"])}
        rust_ok = engine.call_raw(json.dumps({"command": "validate_problem", "problem": sent}).encode())["ok"]
        try:
            contracts.ProblemSpec.model_validate(sent)
            python_ok = True
        except ValueError:
            python_ok = False
        # Python checks spelling only; Rust also requires lowest terms. So Rust
        # must be at least as strict.
        assert not rust_ok or python_ok, text
        assert rust_ok == (text in {"0", "1", "-1", "3/4"}), text


def test_every_lean_case_crosses_both_ways():
    for case in CASES:
        sent = contracts.dump(contracts.ProblemSpec.model_validate(case["problem"]))
        assert sent == case["problem"]
        back = engine.call("validate_problem", problem=sent)["problem"]
        assert contracts.dump(contracts.ProblemSpec.model_validate(back)) == sent
        assert str(reference.defect(sent, case["section"])) == case["defect"]
        assert reference.dual_ok(sent, case["section"], case["dual"]) == (case["dual_verdict"] == "OK")


rationals = st.fractions(min_value=-20, max_value=20, max_denominator=7).map(str)


@settings(max_examples=60, deadline=None, suppress_health_check=[HealthCheck.too_slow])
@given(section=st.lists(rationals, min_size=3, max_size=3), claims=st.lists(rationals, min_size=3, max_size=3))
def test_engine_defect_equals_reference_on_rationals(section, claims):
    problem = {"schema": "sg.problem/v1", "problem_id": "h", "vertices": ["a", "b", "c"], "claims": claims,
               "edges": [{"u": "a", "v": "b", "weight": "1/3"}, {"u": "b", "v": "c", "weight": "2"},
                         {"u": "c", "v": "a", "weight": "5/7"}]}
    result = engine.call("preview", problem=problem, log=[], move={"op": "cut", "section": section}, proposer_id="h")
    expected = reference.defect(problem, section)
    start = reference.defect(problem, ["0", "0", "0"])
    if result["proposal"]:
        assert result["proposal"]["claimed_defect"] == str(expected) and expected <= start
    else:
        code = result["refusal"]["code"]
        assert (code == "DEFECT_INCREASE" and expected > start) or (code == "STATIONARY_CUT" and section == ["0"] * 3)
