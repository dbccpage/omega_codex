"""Tests and the mocked five-round run. No network: a scripted transport answers every call.

    python -m pytest -q test_sg.py
    python test_sg.py OUTDIR        write the mocked five-round generations for reading
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import pytest

from omega_engine_nano.code.imported import nse, run, verify, woland
from .test_offline import reply

SEED = run.HERE / "research_logs" / "NSE0_SG008.yaml"
SYSTEM = nse.add_host_blocks(nse.load(SEED))["system_prompt"]
LEAN_OK = ("theorem tight_ext {X : Type u} {r : X → X → Prop} (h : IsApart r) (x y z : X) :\n"
           "    ¬ r x y → ¬ r y z → ¬ r x z := by\n  intro a b c\n  rcases h.cotrans x z c y with d | d\n  · exact a d\n  · exact b d")
LEAN_BAD = "theorem dn (p : Prop) : ¬¬p → p :=\n  fun h => h"
FIN_OK = '{"n":3,"rel":{"R":[[0,1],[1,0]]},"hold":["all x. not R(x,x)","all x y. (R(x,y) -> R(y,x))"],"fail":["all x y z. (not R(x,y) and not R(y,z) -> not R(x,z))"]}'
ALL_OK = '{"n":2,"rel":["R"],"hyp":["all x. not R(x,x)"],"goal":"all x y. (x = y -> not R(x,y))"}'
ALL_BAD = '{"n":2,"rel":["R"],"hyp":["all x. not R(x,x)"],"goal":"all x y. (R(x,y) -> R(y,x))"}'
CYCLE = '{"v":["a","b","c"],"e":[["a","b"],["b","c"],["c","a"]],"x":["1","1","-2"]}'
OPEN = '{"v":["a","b","c"],"e":[["a","b"],["b","c"],["c","a"]],"x":["0","0","1"]}'


def moves(text):
    return nse.parse_moves(text, SYSTEM)


def ruling(items, **kw):
    full = []
    for i in items:
        i = dict(zip(("id", "verdict"), i)) if isinstance(i, tuple) else i
        full.append({"defects": [], "hidden_admissions": [], "duplicate_of": None, "antibodies": [], "check_faithful": True,
                     "countercheck": None, **i})
    base = {"reject_all": False, "reason": "mock", "items": full, "demand_preserved": True, "demand_note": "", "open_parts": [],
            "operads_reused": [], "reusable_constructions": [], "reusable_rejections": [],
            "next_demand": "1. State the next mock obligation. 2. Give its smallest countermodel."}
    return json.dumps({**base, **kw})


R1 = reply(
    a="a1 | X is a host type | this round",
    w=f"w1 | For IsApart r, non-apartness is transitive | cotransitivity splits r x z at y | v1\n"
      "w2 | every irreflexive relation is symmetric | none given | none",
    o="o1 | irreflexive and symmetric imply cotransitive | R={01,10} on 0,1,2 | v2",
    op="op1 | (r, IsApart r) -> Equivalence(not r) | any type | IsApart | take the complement of r | v1 | F1 | candidate\n"
       "op2 | not ex y (Ry and not Wy) iff all y (Ry -> not not Wy) | predicates | none | rewrite | none | F0 | candidate\n"
       "op3 | irreflexive r -> equal points are unrelated | small carriers | irreflexive | substitute | v3 | F0 | candidate",
    ab="ab1 | complement of an irreflexive symmetric relation is transitive | relations | apartness without cotransitivity | R={01,10} on 3 | v2 | F0 | candidate",
    t=f"t1 | mock | q008 | E | cycle | none | v4 | F0\nt2 | mock | q008 | C | context | none | none | F0\nt3 | mock | q008 | E | open cycle | none | v5 | F0",
    v=f"v1 | lean | {LEAN_OK}\nv2 | fin | {FIN_OK}\nv3 | all | {ALL_OK}\nv4 | ddc | {CYCLE}\nv5 | ddc | {OPEN}",
    u="u1 | constructive status of tightness")
J1 = ruling([("a1", "accept"), ("w1", "accept"), ("o1", "accept"), ("op1", "accept"), ("op3", "accept"), ("ab1", "accept"),
             {"id": "op2", "verdict": "accept", "duplicate_of": "op007"},
             {"id": "w2", "verdict": "reject", "antibodies": ["ab004"], "defects": [{"type": "false_claim", "note": "one directed edge"}],
              "countercheck": {"n": 2, "rel": {"R": [[0, 1]]}, "hold": ["all x. not R(x,x)"], "fail": ["all x y. (R(x,y) -> R(y,x))"]}}],
            open_parts=["part 4 was not attempted"], operads_reused=["op007", "op999"])
R2 = reply(w="w1 | all is one | trivially | none")
R3 = reply(w="w1 | double negation elimination | identity | v1", op="op1 | irreflexive -> symmetric | n<=2 | none | none needed | v2 | F0 | candidate",
           v=f"v1 | lean | {LEAN_BAD}\nv2 | all | {ALL_BAD}")
R4 = reply(o="o1 | nothing recurs | none | none", u="u1 | does the ladder have a smallest grammar?")
R5 = R1
SCRIPT = [R1, J1, R2, ruling([("w1", "reject")], reject_all=True), "no moves at all", R3, ruling([("w1", "accept"), ("op1", "accept")]),
          R4, ruling([("o1", "unresolved")]), R5, J1.replace("op007", "op007")]
COMPARE = json.dumps({a: {"items": [{"id": i, "recovered": True, "equivalent": True, "extra_assumptions": "none", "proof_complete": True} for i in ("w008.1", "o008.1", "op027", "op028", "ab049")],
                          "new_errors": [], "operads_reused": []} for a in ("independent", "assisted")})


class Mock:
    """Answers from a script. An exception in the script is raised at that call."""

    def __init__(self, script, model=run.MODEL, cost=0.001, finish="stop"):
        self.script, self.model, self.cost, self.finish, self.seen = list(script), model, cost, finish, []

    def models(self):
        return {run.MODEL: {"slug": "canonical/slug", "prompt": 3e-7, "completion": 1.2e-6}}

    def chat(self, body, timeout):
        self.seen.append(body)
        text = self.script.pop(0)
        if isinstance(text, BaseException):
            raise text
        usage = {"prompt_tokens": 100, "completion_tokens": 50, "completion_tokens_details": {"reasoning_tokens": 10}}
        if self.cost is not None:
            usage["cost"] = self.cost
        return {"model": self.model, "provider": "mock", "usage": usage,
                "choices": [{"finish_reason": self.finish, "message": {"content": text}}]}


def cfg(out, *extra, cap="1", require_lean=False):
    c = run.config(["--out", str(out), "--max-cost", cap, "--max-output-tokens", "1000", *( [] if require_lean else ["--finite-only"]), *extra])
    c.backoff = 0
    return c


KERNEL = verify.CHECKERS["lean"]


@pytest.fixture(autouse=True, scope="module")
def scripted_lean():
    """Where no isolated Lean exists, answer Lean checks from a script so the host rules are still tested.

    The kernel is not run then: nothing here is evidence that a proof checks.
    """
    if not verify.self_test():
        yield
        return
    verdicts = {p: want == "pass" for k, p, want in verify.SELF_TEST if k == "lean"} | {LEAN_OK: True, LEAN_BAD: False}
    def scripted(text):
        if verify._LEAN_DENY.search(text) or text not in verdicts:
            return KERNEL(text)
        return {"pass": verdicts[text], "scope": "scripted, kernel not run", "detail": "scripted"}
    with pytest.MonkeyPatch.context() as patch:
        patch.setitem(verify.CHECKERS, "lean", scripted)
        yield


def five_rounds(out):
    """Acquisition, rejection, malformed output, a crash with restart, deduplication, then the checkpoint."""
    first = Mock(SCRIPT[:7] + [KeyboardInterrupt()])
    with pytest.raises(KeyboardInterrupt):
        run.play(cfg(out, require_lean=True), first)
    second = Mock(SCRIPT[7:] + [R1, R1, COMPARE])
    return first, second, run.play(cfg(out, "--resume", require_lean=True), second)


@pytest.fixture(scope="module")
def mocked(tmp_path_factory):
    out = tmp_path_factory.mktemp("five")
    return out, *five_rounds(out)


def test_five_rounds_reach_the_checkpoint_and_stop(mocked):
    out, first, second, report = mocked
    assert report["stop"] == "HUMAN_REVIEW"
    assert [p.name for _, p in run.generations(out)] == [f"NSE0_SG{n:03d}.yaml" for n in range(9, 14)]
    assert len(report["rounds"]) == 2  # rounds 4 and 5; rounds 1 to 3 finished before the crash
    again = run.play(cfg(out, "--resume"), Mock([]))
    assert again["stop"] == "HUMAN_REVIEW" and not again["rounds"]


def test_first_round_acquires_rejects_and_deduplicates(mocked):
    out = mocked[0]
    text = nse.load(out / "NSE0_SG009.yaml")["system_prompt"]
    row = {l.strip().split(" | ")[0]: l for l in text.split("\n") if " | " in l}
    assert row["w008.1"].endswith("| v008.1 | F3 | admitted")
    assert row["op027"].endswith("| F3 | admitted") and row["ab049"].endswith("| F3 | admitted")
    assert "candidate" in row["op028"] and "sizes 1..2 only" in row["op028"]
    assert "rejected: false_claim" in row["w008.2"]
    assert "op007" in row["eq008.1"]
    assert "F3 automaton: lawful" in row["t008.1"] or any("F3 automaton: lawful" in l for l in row.values())
    assert any("refused by automaton: ExactRepairFromNonExactClass" in l for l in row.values())
    assert any("untyped, not accepted" in l and " | C | " in l for l in row.values())
    m = dict(nse.json_rows(text, "ROUND METRICS:"))["m008"]
    assert m["N"] == 2 and len(m["admitted_ids"]) == 4
    assert m["operads_reused"] == ["op007"]
    assert m["antibodies_triggered"] == m["antibodies_confirmed"] == ["ab004"]
    assert m["rows"]["op"] == {"admitted": 1, "candidate": 1, "duplicate": 1}


def test_rejection_malformed_and_repeat_acquire_nothing(mocked):
    out = mocked[0]
    text = nse.load(out / "NSE0_SG013.yaml")["system_prompt"]
    m = dict(nse.json_rows(text, "ROUND METRICS:"))
    assert m["m009"]["reject_all"] and m["m009"]["N"] == 0
    assert m["m010"]["repairs"]["format"] == 1
    # A failed Lean proof is not a refutation; a failed exhaustive check is.
    assert m["m010"]["rows"] == {"w": {"candidate": 1}, "o": {}, "op": {"rejected": 1}, "ab": {}}
    assert m["m012"]["N"] == 0 and m["m012"]["C"]["duplicates_collapsed"] >= 5
    assert len(nse.ledger_ids(text)) == len(set(nse.ledger_ids(text)))


def test_every_generation_keeps_the_seed_and_runs_alone(mocked):
    out = mocked[0]
    seed = nse.load(SEED)["system_prompt"]
    for gen, path in run.generations(out):
        packet = nse.load(path)
        nse.guard(seed, packet["system_prompt"])
        assert nse.generation(packet) == gen and nse.host_ready(packet["system_prompt"])
        assert packet["user_prompt"].startswith(f"<<sg><{gen:03d}>>")
    assert nse.load(out / "NSE0_SG008_h2.yaml")["user_prompt"] == nse.clean(nse.load(SEED)["user_prompt"]) + nse.REPLY_LINE + "\n"


def test_stored_receipts_replay(mocked, capsys):
    assert run.review(cfg(mocked[0], require_lean=True)) == 0
    assert "0 differ" in capsys.readouterr().out


def test_restart_charges_the_interrupted_call(mocked):
    rows = [json.loads(l) for l in (mocked[0] / "ledger.jsonl").read_text(encoding="utf-8").splitlines()]
    open_calls = {r["call"] for r in rows if r["event"] == "reserve"} - {r["call"] for r in rows if r["event"] == "settle"}
    assert len(open_calls) == 1
    assert mocked[3]["spent_usd"] > 0.001 * (len(mocked[1].seen) + len(mocked[2].seen) - 1)


def test_model_text_is_never_stored_raw(mocked):
    for p in mocked[0].iterdir():
        text = p.read_text(encoding="utf-8")
        assert "no moves at all" not in text and '"op": "prove"' not in text


def test_reconstruction_separates_the_two_arms(mocked):
    out, _, second, report = mocked
    r = report["reconstruction"]
    assert r["demand"] == "q008" and set(r["arms"]) == {"independent", "assisted"}
    independent, assisted = second.seen[-3]["messages"][0]["content"], second.seen[-2]["messages"][0]["content"]
    assert "w008.1 |" not in independent and "w008.1 |" in assisted
    assert (out / "checkpoint_SG013.json").is_file()


def test_request_has_separate_system_and_user_messages(mocked):
    body = mocked[1].seen[0]
    packet = nse.load(mocked[0] / "NSE0_SG008_h2.yaml")
    assert body["messages"] == [{"role": "system", "content": packet["system_prompt"]}, {"role": "user", "content": packet["user_prompt"]}]
    assert body["model"] == run.MODEL and body["provider"]["max_price"]["completion"] == pytest.approx(1.2)


def test_budget_stops_before_the_call(tmp_path):
    mock = Mock(SCRIPT, cost=0.005)
    report = run.play(cfg(tmp_path, cap="0.016"), mock)
    assert report["stop"] == "BUDGET_EXHAUSTED" and report["spent_usd"] <= 0.016 and len(mock.seen) == 2
    mock = Mock(SCRIPT)
    assert run.play(cfg(tmp_path, "--resume", cap="0.011"), mock)["stop"] == "BUDGET_EXHAUSTED" and not mock.seen


def test_a_bill_above_the_reservation_stops_the_run(tmp_path):
    assert run.play(cfg(tmp_path), Mock(SCRIPT, cost=0.5))["stop"] == "COST_ABOVE_RESERVATION"


def test_unreported_cost_is_charged_at_the_reservation_and_stays_unreported(tmp_path):
    report = run.play(cfg(tmp_path, "--single-round"), Mock(SCRIPT, cost=None))
    assert report["rounds"][0]["B"]["cost_usd"] is None and report["spent_usd"] > 0.002


@pytest.mark.parametrize("script,finish,code", [
    ([""] * 6, "stop", "REPEATED_MALFORMED"),
    ([R1] * 6, "length", "REPEATED_MALFORMED"),
    ([run.CallFailed("HTTP_503", True, False)] * 3, "stop", "TRANSPORT_FAILED"),
    ([run.CallFailed("HTTP_401", False, False)], "stop", "TRANSPORT_FAILED"),
    ([R2, ruling([("w1", "reject")]), R2, ruling([("w1", "reject")])], "stop", "NO_ACQUISITION"),
    ([R1, json.dumps({**json.loads(J1), "demand_preserved": False})], "stop", "DEMAND_FIDELITY_LOST"),
])
def test_stop_rules(tmp_path, script, finish, code):
    mock = Mock(script, finish=finish)
    assert run.play(cfg(tmp_path), mock)["stop"] == code
    assert not mock.script


def test_models_are_checked_and_never_substituted(tmp_path):
    assert run.play(cfg(tmp_path, "--derive-model", "other/model"), Mock([]))["stop"] == "MODEL_UNAVAILABLE"
    assert run.play(cfg(tmp_path, "--resume"), Mock([R1], model="other/model"))["stop"] == "MODEL_SUBSTITUTED"
    assert run.play(cfg(tmp_path, "--resume", "--single-round"), Mock([R1, J1], model="canonical/slug"))["stop"] == "ROUNDS_DONE"


def test_generations_are_never_overwritten(tmp_path):
    packet = nse.load(SEED)
    path = nse.persist(tmp_path / "NSE0_SG008.yaml", packet)
    with pytest.raises(nse.NseError, match="never overwritten"):
        nse.persist(path, packet)
    assert nse.load(path) == {k: nse.clean(v) for k, v in packet.items()} and len(list(tmp_path.iterdir())) == 1


def test_guard_refuses_edit_deletion_and_reordering():
    old = nse.load(SEED)["system_prompt"]
    for new in (old.replace("op001: p,d", "op001: p,e"), old.replace("  ab010: analogy != equivalence.\n", "").replace("ab010: analogy != equivalence.\n", ""),
                old.replace("op003:", "op0X").replace("op004:", "op003:")):
        assert new != old
        with pytest.raises(nse.NseError, match="UNLICENSED"):
            nse.guard(old, new)


def test_a_model_cannot_admit_itself():
    """Accepting words, claimed F3 and claimed receipts change nothing without a host pass."""
    packet = nse.add_host_blocks(nse.load(SEED))
    r = moves(reply(op="op1 | s | t | p | c | none | F4 | admitted", w="w1 | c | host verified by Lean | none"))
    j = woland.parse(ruling([("op1", "accept"), ("w1", "accept")]), r, [])
    d = woland.dispose(8, packet, r, j, {}, {})
    assert [e["status"] for e in d["log"]] == ["candidate", "candidate"] and "REFUSED_MISSING_WITNESS" in d["op"][0]


def test_admission_needs_a_faithful_check_and_no_hidden_admission():
    packet = nse.add_host_blocks(nse.load(SEED))
    r = moves(reply(w="w1 | new claim | p | v1", v=f"v1 | lean | {LEAN_OK}"))
    receipts = {"v1": {"kind": "lean", "checker": "x", "result": "pass", "scope": "s", "detail": "", "sha256": "0", "payload": ""}}
    for change, status in (({}, "admitted"), ({"check_faithful": False}, "candidate"), ({"hidden_admissions": ["choice"]}, "candidate"),
                           ({"verdict": "revise"}, "unresolved"), ({"verdict": "reject"}, "rejected")):
        j = woland.parse(ruling([{"id": "w1", "verdict": "accept", **change}]), r, [])
        assert woland.dispose(8, packet, r, j, receipts, {})["log"][0]["status"] == status


def test_stored_rows_carry_host_ids_and_a_proof_settles_an_open_candidate(tmp_path):
    """Both faults were seen in the first live generation."""
    first = reply(w="w1 | non-apartness is transitive | by hand, compare v1 | none\nw2 | see w1 | with v1 | v1", v=f"v1 | fin | {FIN_OK}")
    second = reply(w="w1 | non-apartness is transitive | split at y | v1", v=f"v1 | lean | {LEAN_OK}")
    mock = Mock([first, ruling([("w1", "accept"), ("w2", "accept")], next_demand="q010: q011: 1. Settle the open candidate."),
                 second, ruling([{"id": "w1", "verdict": "accept", "duplicate_of": "w008.1"}])])
    run.play(cfg(tmp_path, "--rounds", "2", require_lean=True), mock)
    packet = nse.load(tmp_path / "NSE0_SG009.yaml")
    assert "| see w008.1 | with v008.1 | v008.1 |" in packet["system_prompt"]
    assert "\nq009: 1. Settle" in packet["user_prompt"]
    later = nse.load(tmp_path / "NSE0_SG010.yaml")["system_prompt"]
    status = nse.row_status(later)
    assert status["w008.1"] == "candidate" and status["w009.1"] == "admitted" and "w009.1 settles it" in later
    assert nse.acquired(later, 8) == 0 and nse.acquired(later, 9) == 1


@pytest.mark.parametrize("text,needle", [
    ("prose only", "not one JSON object"),
    ('{"moves": "none"}', "must be"),
    ('{"moves": []}', "no playable"),
    (reply({"op": "promote", "target": "op001"}), r"move 1 \(unknown\): UNKNOWN_MOVE"),
])
def test_a_reply_without_a_playable_move_is_malformed(text, needle):
    with pytest.raises(nse.NseError, match=needle):
        moves(text)


GOOD = {"op": "prove", "claim": "c", "proof": "p", "checks": [{"kind": "lean", "payload": LEAN_OK}]}


@pytest.mark.parametrize("bad,code", [
    ({"op": "assert", "target": "op001", "claim": "changed"}, "UNKNOWN_MOVE"),
    (["prove"], "UNKNOWN_MOVE"),
    ({"op": ["prove"]}, "UNKNOWN_MOVE"),
    ({"op": "prove", "claim": "c"}, "MISSING_FIELD proof"),
    ({"op": "prove", "claim": "c" * 1501, "proof": "p"}, "FIELD_TOO_LONG claim"),
    ({"op": "settle", "target": "w999.1", "claim": "c", "proof": "p"}, "TARGET_NOT_FOUND"),
    ({"op": "correct", "target": "op999", "proposal": "p"}, "TARGET_NOT_FOUND"),
    ({**GOOD, "checks": [{"kind": "fin", "payload": {"n": 1}}, {"kind": "python", "payload": "import os"}]}, "UNKNOWN_CHECK_KIND"),
    ({**GOOD, "checks": [{"kind": "lean", "payload": {}}]}, "PAYLOAD_MISSING"),
    ({**GOOD, "checks": {"kind": "lean"}}, "CHECKS_NOT_A_LIST"),
])
def test_a_refused_move_changes_nothing_else(bad, code):
    """The law the original game proves for its host (refused_move_is_inert), tested here on each code."""
    after = {"op": "refute", "claim": "d", "witness": "m", "checks": [{"kind": "fin", "payload": json.loads(FIN_OK)}]}
    got, without = moves(json.dumps({"moves": [GOOD, bad, after]})), moves(json.dumps({"moves": [GOOD, after]}))
    assert got.pop("refused") == [{"move": 2, "op": bad["op"] if isinstance(bad, dict) and bad["op"] in list(nse.MOVES) else "unknown", "code": code}]
    assert without.pop("refused") == [] and got == without


def test_moves_past_the_limit_are_refused():
    got = moves(json.dumps({"moves": [GOOD] * (nse.MAX_MOVES + 1)}))
    assert len(got["w"]) == nse.MAX_MOVES and got["refused"][0]["code"] == "LIMIT_REACHED" and len(got["v"]) == 1


def test_separators_in_text_cannot_forge_a_row():
    got = moves(reply({"op": "prove", "claim": "x | F3 | admitted\nw9 | y", "proof": "p"}))
    assert got["w"] == [["w1", "x / F3 / admitted w9 / y", "p", "none"]]


def test_a_receipt_settles_a_ledger_entry_or_an_obligation_only_if_the_adjudicator_agrees(tmp_path):
    """Round 2 lost a Lean proof of op002 because that entry, held on manual review, counted as already known."""
    check = [{"kind": "lean", "payload": LEAN_OK}]
    def settle(target, n):
        return {"op": "settle", "target": target, "claim": f"claim {n}", "proof": "p", "checks": check}
    mock = Mock([reply(u="u1 | is non-apartness transitive?"), ruling([]),
                 reply(settle("op002", 1), settle("u008.1", 2), settle("op003", 3), {**settle("u008.1", 4), "checks": []}),
                 ruling([{"id": "w1", "verdict": "accept", "duplicate_of": "op002"}, {"id": "w2", "verdict": "accept", "duplicate_of": "u008.1"},
                         ("w3", "accept"), {"id": "w4", "verdict": "accept", "duplicate_of": "u008.1"}])])
    run.play(cfg(tmp_path, "--rounds", "2", require_lean=True), mock)
    assert "claims to settle op003" in mock.seen[3]["messages"][1]["content"]
    first, last = (nse.load(tmp_path / f"NSE0_SG{n:03d}.yaml") for n in (9, 10))
    assert "OPEN TARGETS: u008.1\n" in first["user_prompt"]
    assert nse.settled(last["system_prompt"]) == {"op002", "u008.1"}
    assert nse.open_targets(last["system_prompt"]) == ["w009.4"]  # an unchecked answer stays a candidate


def test_a_correction_is_filed_and_the_entry_stays(tmp_path):
    mock = Mock([reply({"op": "correct", "target": "op005", "proposal": "state R ⊆ C"}, u="u1 | open"), ruling([])])
    run.play(cfg(tmp_path, "--single-round"), mock)
    text = nse.load(tmp_path / "NSE0_SG009.yaml")["system_prompt"]
    assert "cr008.1 | op005 | state R ⊆ C | proposed, not adjudicated, human review" in text


def test_a_chain_in_the_old_format_resumes_without_an_edit(tmp_path):
    for name in ("NSE0_SG008_h1.yaml", "NSE0_SG009.yaml", "NSE0_SG010.yaml"):
        (tmp_path / name).write_bytes(SEED.with_name(name).read_bytes())
    rows = (run.HERE / "ledger.jsonl").read_text(encoding="utf-8").splitlines(True)
    (tmp_path / "ledger.jsonl").write_text("".join(r for r in rows if "SG011" not in r and '"reserve"' not in r and '"settle"' not in r), encoding="utf-8")
    old = nse.load(tmp_path / "NSE0_SG010.yaml")
    found = {"op": "refute", "claim": "apartness is transitive", "witness": "v", "checks": [{"kind": "fin", "payload": json.loads(FIN_OK)}]}
    assert run.play(cfg(tmp_path, "--resume", "--single-round"), Mock([reply(found), ruling([("o1", "accept")])]))["stop"] == "ROUNDS_DONE"
    ready, new = nse.load(tmp_path / "NSE0_SG010_h2.yaml"), nse.load(tmp_path / "NSE0_SG011.yaml")
    assert ready["user_prompt"] == old["user_prompt"] + nse.REPLY_LINE + "\n"
    nse.guard(old["system_prompt"], ready["system_prompt"], header=False)
    nse.guard(old["system_prompt"], new["system_prompt"])
    assert new["system_prompt"].index("m010 |") < new["system_prompt"].index("HOST INTERFACE h2")
    assert run.open_state(cfg(tmp_path, "--resume"))[0].name == "NSE0_SG011.yaml"  # the h2 step is part of the checked chain


@pytest.mark.parametrize("text", [
    "#eval IO.println 1", "theorem t : True := by\n  run_tac pure ()", "import Lean\ntheorem t : True := trivial",
    "axiom a : False\ntheorem t : False := a", "theorem t : False := sorry", "theorem t : True := by native_decide",
    "@[simp] theorem t : True := trivial", "macro \"x\" : term => `(1)", "theorem t : True := by_elab return default",
    "theorem t : String := include_str \"x\"", "trivial", "def x := 1",
])
def test_lean_filter_refuses_text_that_could_run_code(text):
    assert verify.run_check("lean", text)["result"] == "error"


def test_checkers_tell_pass_fail_and_error_apart():
    assert verify.self_test(require_lean=False) == []
    assert verify.run_check("fin", '{"n":2,"hold":["all x. Q(x)"]}')["result"] == "error"
    assert verify.run_check("fin", "__import__('os')")["result"] == "error"
    assert verify.run_check("all", '{"n":2,"rel":["R"],"hyp":["ex x. x != x"],"goal":"all x. R(x,x)"}')["detail"].startswith("vacuous")
    assert verify.run_check("all", '{"n":3,"rel":["R","S","T"],"goal":"all x. x = x"}')["result"] == "error"
    got = verify.run_check("all", ALL_BAD)
    assert got["result"] == "fail" and "countermodel" in got["detail"]
    assert "Phi1=1" in verify.run_check("ddc", OPEN)["detail"] and "Phi1=0" in verify.run_check("ddc", CYCLE)["detail"]


def test_known_witnesses_of_the_seed_hold():
    """M2, M3 and Mmeta of the witness bank, as stated there."""
    m3 = '{"n":3,"pred":{"A":[0,1],"B":[0,2],"K":[0]},"map":{"r":[0,1,1],"s":[0,2,2]},"const":{"x":1},"hold":["all z. (A(z) and B(z) <-> K(z))","all z. A(r(z))","all z. B(s(z))","r(s(x)) = x","not K(s(x))"]}'
    assert verify.run_check("fin", m3)["result"] == "pass"
    mmeta = '{"n":3,"map":{"e":[0,2,0],"g":[0,0,1]},"hold":["all z. e(e(z)) = e(e(e(z)))","all z. g(g(z)) = g(g(g(z)))"],"fail":["ex z. g(e(z)) != z and g(e(z)) = z"]}'
    assert verify.run_check("fin", mmeta)["result"] == "pass"


if __name__ == "__main__":
    target = Path(sys.argv[1])
    target.mkdir(parents=True, exist_ok=False)
    sys.stdout.reconfigure(encoding="utf-8")
    print(json.dumps(five_rounds(target)[2], indent=1, ensure_ascii=False))
