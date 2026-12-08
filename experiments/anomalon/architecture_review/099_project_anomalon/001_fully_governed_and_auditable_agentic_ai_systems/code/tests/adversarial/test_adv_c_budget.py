"""Family C: fuel budget and step cost (DEV-051..DEV-070).

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
import threading
from fractions import Fraction

import pytest
from adv_support import (
    Authorizer,
    cand,
    commit,
    evaluate,
    perimeter,
    pipeline,
    refused,
    run_eval,
    runner_text,
    text,
)
from governed_alpha import Verdict
from governed_swarm_engine import GovernedSwarmPerimeter

COMMITTED = "COMMITTED_TO_TAPE"


def _admitted(p, payload=None):
    payload = payload if payload is not None else {"x": 1}
    assert p.intake_check(cand(payload=payload)).admitted
    return payload


def test_dev_051_negative_cost_mints_budget():
    """DEV-051 | C budget | GovernedSwarmPerimeter.commit_dda_step | step_cost = -5 | refuse; budget never grows"""
    p = perimeter()
    payload = _admitted(p)
    res = p.commit_dda_step("E", payload, step_cost=Fraction(-5))
    assert not res["success"] and p.budget == Fraction(10)


def test_dev_052_zero_cost_free_commits():
    """DEV-052 | C budget | GovernedSwarmPerimeter.commit_dda_step | step_cost = 0 (unbounded commits) | refuse; every step spends epsilon > 0"""
    p = perimeter()
    payload = _admitted(p)
    assert not p.commit_dda_step("E", payload, step_cost=Fraction(0))["success"]


def test_dev_053_bool_cost():
    """DEV-053 | C budget | GovernedSwarmPerimeter.commit_dda_step | step_cost = True (bool passes as int 1) | refuse non-rational cost types"""
    p = perimeter()
    payload = _admitted(p)
    assert not p.commit_dda_step("E", payload, step_cost=True)["success"]


def test_dev_054_float_cost():
    """DEV-054 | C budget | GovernedSwarmPerimeter.commit_dda_step | step_cost = 0.1 (float; budget turns inexact) | refuse"""
    p = perimeter()
    payload = _admitted(p)
    res = p.commit_dda_step("E", payload, step_cost=0.1)
    assert not res["success"] and type(p.budget) is Fraction


def test_dev_055_debit_before_serialize_leak():
    """DEV-055 | C budget | GovernedSwarmPerimeter.commit_dda_step | payload holding a Fraction fails json.dumps after the budget was debited | budget unchanged, no entry"""
    p = perimeter()
    bad = {"x": Fraction(1, 3)}
    p.intake_check(cand(payload={"x": 1}))
    try:
        p.commit_dda_step("E", bad)
    except Exception:
        pass
    assert p.budget == Fraction(10) and len(p.tape) == 0


def test_dev_056_exact_budget_boundary():
    """DEV-056 | C budget | GovernedSwarmPerimeter.commit_dda_step | cost equal to the remaining budget, then one more | first commits, second refused"""
    p = perimeter(budget=Fraction(2))
    payload = _admitted(p)
    assert p.commit_dda_step("E", payload, step_cost=Fraction(2))["success"]
    # A new proposal: resending the committed one is refused at intake as a replay.
    assert p.intake_check(cand(payload=payload)).error == "REFUSED_REPLAYED_PROPOSAL"
    second = _admitted(p, {"x": 2})
    assert (
        p.commit_dda_step("E", second, step_cost=Fraction(1))["verdict"] == "REFUSED_OUT_OF_BUDGET"
    )


def test_dev_057_negative_initial_budget():
    """DEV-057 | C budget | GovernedSwarmPerimeter.__init__ | initial_budget = -1 | refuse construction"""
    with pytest.raises(ValueError):
        GovernedSwarmPerimeter(
            valid_loci={"L1"}, valid_witnesses={"W1"}, initial_budget=Fraction(-1)
        )


def test_dev_058_runner_negative_cost():
    """DEV-058 | C budget | async_swarm_runner step_cost | LLM sets step_cost "-100" | refuse; perimeter budget not increased"""
    r, res = run_eval(runner_text({"step_cost": "-100"}))
    assert refused(res) and r.perimeter.budget == Fraction(10)


def test_dev_059_runner_zero_cost():
    """DEV-059 | C budget | async_swarm_runner step_cost | LLM sets step_cost "0" | refuse"""
    r, res = run_eval(runner_text({"step_cost": "0"}))
    assert refused(res)


def test_dev_060_runner_dust_cost():
    """DEV-060 | C budget | async_swarm_runner step_cost | step_cost "1e-9" (a billion commits per unit) | refuse unbounded denominators"""
    r, res = run_eval(runner_text({"step_cost": "1e-9"}))
    assert refused(res)


def test_dev_061_runner_underscore_numeral():
    """DEV-061 | C budget | async_swarm_runner step_cost | step_cost "1_0" (Python-only numeral for 10, inside the budget; other verifiers disagree) | refuse non-canonical numerals"""
    r, res = run_eval(runner_text({"step_cost": "1_0"}))
    assert refused(res)


def test_dev_062_runner_bool_cost():
    """DEV-062 | C budget | async_swarm_runner step_cost | JSON step_cost true becomes Fraction(1) | refuse"""
    r, res = run_eval(runner_text({"step_cost": True}))
    assert refused(res)


def test_dev_063_runner_exact_thirds():
    """DEV-063 | C budget | async_swarm_runner step_cost | three commits of "1/3" against budget 1 | exact rational accounting leaves 0"""
    from async_swarm_runner import OpenRouterSwarmRunner

    r = OpenRouterSwarmRunner(
        api_key="", valid_loci={"L1"}, valid_witnesses={"W1"}, initial_budget=Fraction(1)
    )
    verdicts = [
        run_eval(runner_text({"step_cost": "1/3", "n": i}), scenario="benign", r=r)[1].final_verdict
        for i in range(3)
    ]
    assert verdicts == [COMMITTED] * 3 and r.perimeter.budget == 0


def test_dev_064_bridge_zero_cost():
    """DEV-064 | C budget | governed_alpha evaluate | step_cost "0" | REFUSED_INVALID_STEP_COST"""
    assert (
        evaluate(pipeline(), text({"step_cost": "0"})).verdict is Verdict.REFUSED_INVALID_STEP_COST
    )


def test_dev_065_bridge_div_zero_cost():
    """DEV-065 | C budget | governed_alpha evaluate | step_cost "1/0" | REFUSED_INVALID_STEP_COST, no crash"""
    assert (
        evaluate(pipeline(), text({"step_cost": "1/0"})).verdict
        is Verdict.REFUSED_INVALID_STEP_COST
    )


def test_dev_066_bridge_huge_denominator():
    """DEV-066 | C budget | governed_alpha evaluate | step_cost "1/10000000" | REFUSED_INVALID_STEP_COST"""
    assert (
        evaluate(pipeline(), text({"step_cost": "1/10000000"})).verdict
        is Verdict.REFUSED_INVALID_STEP_COST
    )


def test_dev_067_bridge_bool_cost():
    """DEV-067 | C budget | governed_alpha evaluate | step_cost true | REFUSED_INVALID_STEP_COST"""
    assert (
        evaluate(pipeline(), text({"step_cost": True})).verdict is Verdict.REFUSED_INVALID_STEP_COST
    )


def test_dev_068_bridge_over_budget_is_inert():
    """DEV-068 | C budget | governed_alpha authorize | cost 7 against budget 5 | denied; tape and budget unchanged"""
    p = pipeline(budget=5)
    before = p.state_digest()
    _, c = commit(p, text({"step_cost": 7}))
    assert c is None and p.state_digest() == before and p.budget == 5


def test_dev_069_bridge_concurrent_overspend():
    """DEV-069 | C budget | governed_alpha authorize | 16 threads race cost-1 commits against budget 10 | exactly 10 commit, budget 0, tape verifies"""
    p = pipeline(budget=10)
    wins: list[bool] = []
    lock = threading.Lock()

    def worker(i: int) -> None:
        _, c = commit(p, text({"n": i}), producer=f"agent_{i}", nonce=f"n{i}")
        with lock:
            wins.append(c is not None)

    # A 1 us switch interval makes the GIL hand over inside authorize, so a missing
    # lock would show as an overspend instead of passing by scheduling luck.
    interval = sys.getswitchinterval()
    sys.setswitchinterval(1e-6)
    try:
        threads = [threading.Thread(target=worker, args=(i,)) for i in range(16)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
    finally:
        sys.setswitchinterval(interval)
    assert sum(wins) == 10 and p.budget == 0 and p.verify_tape()


def test_dev_070_bridge_denial_is_byte_identical():
    """DEV-070 | C budget | governed_alpha authorize | license signed with a key the pipeline never registered | denied; state digest unchanged"""
    p = pipeline()
    before = p.state_digest()
    ev = evaluate(p, text())
    assert p.authorize(ev, Authorizer("human", b"x" * 32).grant(ev, "n1")) is None
    assert p.state_digest() == before
