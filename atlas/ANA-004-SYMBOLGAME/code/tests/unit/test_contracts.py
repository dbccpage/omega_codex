"""The Python boundary refuses one-field deviations early."""
import copy
import json
from pathlib import Path

import pytest
from pydantic import TypeAdapter, ValidationError

from frontend.contracts import ContractDescriptor, Move, ProblemSpec, Proposal, dump
from frontend.domain.session import Session

HERE = Path(__file__).parent
PROBLEM = json.loads((HERE.parents[1] / "examples" / "path_solvable.json").read_text())
PROPOSAL = {"schema": "sg.proposal/v1", "proposer_id": "p", "problem_digest": "d", "parent_state_digest": "s",
            "move": {"op": "cut", "section": ["0"]}, "claimed_post_state_digest": "x"}


def mutate(base, path, value):
    out = copy.deepcopy(base)
    node = out
    for key in path[:-1]:
        node = node[key]
    if value is Ellipsis:
        del node[path[-1]]
    else:
        node[path[-1]] = value
    return out


@pytest.mark.parametrize("path,value", [
    (["schema"], ...), (["vertices"], ...), (["extra"], 1), (["claims", 0], 1), (["claims", 0], 1.5),
    (["claims", 0], "01"), (["claims", 0], "1.5"), (["claims", 0], "1" * 8301), (["edges", 0, "extra"], 1),
    (["edges", 0, "weight"], True), (["vertices", 0], 3),
])
def test_bad_problem_is_refused(path, value):
    ProblemSpec.model_validate(PROBLEM)
    with pytest.raises(ValidationError):
        ProblemSpec.model_validate(mutate(PROBLEM, path, value))


@pytest.mark.parametrize("path,value", [
    (["move", "op"], "teleport"), (["move", "section"], ...), (["move", "extra"], 1), (["canonical_digest"], "x"),
    (["claimed_post_state_digest"], ...), (["claimed_defect"], 0),
])
def test_bad_proposal_is_refused(path, value):
    Proposal.model_validate(PROPOSAL)
    with pytest.raises(ValidationError):
        Proposal.model_validate(mutate(PROPOSAL, path, value))


def test_dump_round_trips_with_wire_names():
    once = dump(Proposal.model_validate(PROPOSAL))
    assert once["schema"] == "sg.proposal/v1" and "schema_" not in once
    assert dump(Proposal.model_validate(once)) == once
    assert TypeAdapter(Move).validate_python({"op": "verify_zero"}).op == "verify_zero"


def test_session_record_is_exact():
    record = Session(PROBLEM).extended(PROPOSAL).to_record()
    assert Session.from_record(record).log == (PROPOSAL,)
    for bad in ({**record, "state": {}}, {**record, "schema": "sg.session/v2"}):
        with pytest.raises(ValueError):
            Session.from_record(bad)


def test_descriptor_does_not_admit_a_move():
    with pytest.raises(ValidationError):
        ContractDescriptor.model_validate(PROPOSAL)
