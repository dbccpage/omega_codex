"""Scenarios A to F through the HTTP API and the real engine."""
import json
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from frontend.api.app import create_app
from frontend.infrastructure import engine

CODE = Path(__file__).resolve().parents[2]


def example(name):
    return json.loads((CODE / "examples" / f"{name}.json").read_text())


@pytest.fixture
def api():
    return TestClient(create_app())


def start(api, name):
    made = api.post("/api/sessions", json=example(name)).json()
    return f"/api/sessions/{made['session_id']}", made["state"]


def propose(api, url, move):
    preview = api.post(url + "/preview", json={"move": move}).json()
    proposal = preview["proposal"]
    if proposal is None:
        state = api.get(url).json()["state"]
        proposal = {"schema": "sg.proposal/v1", "proposer_id": "ui", "problem_digest": state["problem_digest"],
                    "parent_state_digest": state["state_digest"], "move": move, "claimed_post_state_digest": "none"}
    done = api.post(url + "/proposals", json=proposal)
    assert done.status_code == 200, done.text
    return done.json()


def test_a_valid_execution(api):
    url, state = start(api, "path_solvable")
    assert state["status"] == "OPEN"
    done = propose(api, url, {"op": "cut", "section": ["0", "1", "3"]})
    assert done["verdict"]["accepted"] and done["state"]["status"] == "SOLVED"
    assert done["events"][0]["evidence"]["kind"] == "descent"


def test_b_invalid_proposal_changes_nothing(api):
    url, before = start(api, "path_solvable")
    done = propose(api, url, {"op": "assert", "edge_index": 0, "claim": "0"})
    assert done["verdict"]["refusal"]["code"] == "UNLICENSED_PROBLEM_MUTATION"
    assert done["state"] == before and done["events"] == []


def test_c_obstruction_is_certified_not_assumed(api):
    url, _ = start(api, "triangle_obstructed")
    assert propose(api, url, {"op": "verify_zero"})["state"]["status"] == "OPEN"
    done = propose(api, url, {"op": "verify_dual", "dual": ["1", "1", "1"]})
    assert done["state"]["status"] == "OBSTRUCTED_AT_MINIMUM"
    assert done["events"][-1]["evidence"] == {"kind": "minimal", "dual": ["1", "1", "1"], "lower_bound": "3"}


def test_d_rewrite_rule_application(api):
    rules = [{"name": "swap", "lhs": "ba", "rhs": "ab"}]
    trace = api.post("/api/rewrite", json={"rules": rules, "source": "bab", "steps": [{"rule": "swap", "position": 0}]})
    assert trace.json() == {"trace": ["bab", "abb"]}
    bad = api.post("/api/rewrite", json={"rules": rules, "source": "bab", "steps": [{"rule": "swap", "position": 1}]})
    assert bad.status_code == 422
    assert api.post("/api/rewrite", json={"rules": rules, "source": "bab"}).json()["closed"] is True


def test_e_known_failure_is_rejected(api):
    """The stationary-cut antibody: a move that repeats the current section."""
    url, _ = start(api, "triangle_obstructed")
    done = propose(api, url, {"op": "cut", "section": ["0", "0", "0"]})
    assert done["verdict"]["refusal"]["code"] == "STATIONARY_CUT"


def test_f_replay_recomputes_the_same_state(api):
    url, _ = start(api, "triangle_obstructed")
    propose(api, url, {"op": "cut", "section": ["0", "1", "2"]})
    propose(api, url, {"op": "verify_zero"})
    original = api.get(url).json()
    record = api.get(url + "/export").json()
    replayed = api.post("/api/sessions/load", json=record).json()
    for key in ("state", "events", "verdicts", "log_digest"):
        assert replayed[key] == original[key]
    # Rewording a proposal or dropping a refused one leaves the events alone, so
    # only the log digest shows that the record is a different one.
    reworded = json.loads(json.dumps(record))
    reworded["log"][0]["rationale"] = "someone else wrote this"
    dropped = record | {"log": record["log"][:1]}
    for other in (reworded, dropped):
        seen = api.post("/api/sessions/load", json=other).json()
        assert seen["events"] == original["events"] and seen["log_digest"] != original["log_digest"]
    record["log"][0]["move"]["section"] = ["0", "1", "1"]
    tampered = api.post("/api/sessions/load", json=record).json()
    assert tampered["verdicts"][0]["refusal"]["code"] == "POST_STATE_DIGEST_MISMATCH"
    assert tampered["events"] == []


def test_g_the_search_finishes_a_game_through_the_host(api):
    for name, status in (("path_solvable", "SOLVED"), ("triangle_obstructed", "OBSTRUCTED_AT_MINIMUM")):
        url, before = start(api, name)
        found = api.get(url + "/completion").json()
        assert found["outcome"] == "FOUND" and api.get(url).json()["state"] == before, "searching changes nothing"
        for proposal in found["proposals"]:
            done = api.post(url + "/proposals", json=proposal).json()
            assert done["verdict"]["accepted"]
        assert done["state"]["status"] == status


def test_boundary_errors_survive_the_api(api, monkeypatch):
    bad = example("path_solvable") | {"claims": ["1"]}
    assert api.post("/api/sessions", json=bad).status_code == 422
    assert api.post("/api/sessions", json=bad | {"surprise": 1}).status_code == 422
    assert api.get("/api/sessions/nope").status_code == 404
    url, _ = start(api, "path_solvable")
    assert "claim 1" in api.get(url + "/prompt").json()["text"]
    assert api.get("/api/capabilities").json()["always_refused_moves"] == ["assert"]
    assert set(api.get("/api/examples").json()) == {"path_solvable", "triangle_obstructed"}
    monkeypatch.setenv("SG_ENGINE", "/nonexistent")
    down = api.get(url)
    assert down.status_code == 503
    with pytest.raises(engine.EngineUnavailable):
        engine.call("capabilities")


TRIANGLE = (CODE / "examples/triangle_obstructed.json").read_text()


@pytest.mark.parametrize("body", [
    TRIANGLE.replace('"claims"', '"claims": ["1", "1", "9"], "claims"', 1),
    TRIANGLE.replace('"weight"', '"weight": "5", "weight"', 1),
    "[" * 200_000, '{"a":' * 100_000, "NaN", '"\\ud800"', b"\xff\xfe", "\ufeff" + TRIANGLE, "9" * 10_000, "{",
], ids=["duplicate field", "nested duplicate", "deep list", "deep object", "NaN", "surrogate", "not UTF-8", "BOM",
        "long number", "cut short"])
def test_json_with_no_single_reading_is_refused(body):
    api = TestClient(create_app(), raise_server_exceptions=False)
    headers = {"content-type": "application/json"}
    for path in ("/api/sessions", "/api/validate", "/api/sessions/load", "/api/rewrite"):
        assert api.post(path, content=body, headers=headers).status_code == 400, path
    assert api.post("/api/sessions", content=TRIANGLE, headers=headers).status_code == 200


def test_a_forged_outcome_is_refused_or_recomputed(api):
    """Nothing a client can send sets a status, a minimum or an event."""
    url, _ = start(api, "triangle_obstructed")
    propose(api, url, {"op": "cut", "section": ["0", "1", "2"]})
    end = propose(api, url, {"op": "verify_dual", "dual": ["1", "1", "1"]})
    assert end["state"]["status"] == "OBSTRUCTED_AT_MINIMUM"
    record = api.get(url + "/export").json()
    cut, dual_check = record["log"]
    for extra in ({"status": "SOLVED"}, {"certified_minimum": "0"}, {"evidence": {"kind": "solved"}}):
        assert api.post(url + "/proposals", json={**cut, **extra}).status_code == 422
    for extra in ({"state": {"status": "SOLVED"}}, {"events": []}, {"verdicts": []}):
        assert api.post("/api/sessions/load", json={**record, **extra}).status_code == 422
    # The last proposal of a finished game, sent to a new one.
    fresh, _ = start(api, "triangle_obstructed")
    late = api.post(fresh + "/proposals", json=dual_check).json()
    assert late["verdict"]["refusal"]["code"] == "PARENT_STATE_MISMATCH"
    assert (late["state"]["status"], late["state"]["certified_minimum"]) == ("OPEN", None)
    for dual, code in ((["0", "0", "0"], "DUALITY_GAP"), (["2", "2", "2"], "DUAL_EXCEEDS_WEIGHT"),
                       (["1", "1", "0"], "DUAL_NOT_CIRCULATION")):
        forged = {**dual_check, "parent_state_digest": late["state"]["state_digest"],
                  "move": {"op": "verify_dual", "dual": dual}}
        out = api.post(fresh + "/proposals", json=forged).json()
        assert out["verdict"]["refusal"]["code"] == code
        assert (out["state"]["status"], out["state"]["certified_minimum"]) == ("OPEN", None)


def test_the_newest_build_is_used(tmp_path, monkeypatch):
    """A stale release binary used to win over a fresh debug one."""
    import os
    monkeypatch.delenv("SG_ENGINE", raising=False)
    monkeypatch.setattr(engine, "CODE_DIR", tmp_path)
    with pytest.raises(engine.EngineUnavailable):
        engine.binary()
    for age, profile in ((200, "release"), (100, "debug")):
        path = tmp_path / "target" / profile / "sg"
        path.parent.mkdir(parents=True)
        path.touch()
        os.utime(path, (1_000_000 - age, 1_000_000 - age))
    assert engine.binary().parent.name == "debug"
