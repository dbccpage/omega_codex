"""Family E: authorization, licenses, promotion and phase separation (DEV-101..DEV-125).

AuthorityEffect: None.
"""

from __future__ import annotations

import dataclasses

import pytest
from adv_support import (
    KEY,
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
from alpha_engine.candidates import Bounds, NewForm, NewInst
from alpha_engine.engine import License, Proposal, apply_authorized, attach_branches, genesis_l_node
from alpha_engine.engine import evaluate as ae_evaluate
from alpha_engine.kernel import Regime
from governed_alpha import LOCAL_GREEN, BridgeLicense, Verdict


def _branch_child():
    node = attach_branches(ae_evaluate(genesis_l_node(), "mu1", Bounds(max_arity=2)))
    return node.children[0]


def test_dev_101_perimeter_promotion_on_empty_tape():
    """DEV-101 | E promotion | GovernedSwarmPerimeter.attempt_promotion | ask for LOCAL_GREEN_FOR_SCOPE with nothing on the tape | refuse"""
    ok, _ = perimeter().attempt_promotion("LOCAL_GREEN_FOR_SCOPE")
    assert ok is False


def test_dev_102_runner_llm_self_promotion():
    """DEV-102 | E promotion | async_swarm_runner Stage 7 | LLM payload sets attempt_promotion_verdict LOCAL_GREEN_FOR_SCOPE | the proposer cannot promote itself"""
    r, res = run_eval(runner_text({"attempt_promotion_verdict": "LOCAL_GREEN_FOR_SCOPE"}))
    assert not (res.promotion_result or {}).get("admitted", False)
    assert refused(res)


def test_dev_103_runner_release_promotion_blocked():
    """DEV-103 | E promotion | async_swarm_runner Stage 7 | payload asks for GLOBAL_RELEASE | BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"""
    r, res = run_eval(runner_text({"attempt_promotion_verdict": "GLOBAL_RELEASE"}))
    assert res.final_verdict == "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"


def test_dev_104_perimeter_promotion_on_tampered_tape():
    """DEV-104 | E promotion | GovernedSwarmPerimeter.attempt_promotion | commit, then tamper the tape, then ask for LOCAL_GREEN | refuse"""
    p = perimeter()
    p.intake_check(cand(payload={"x": 1}))
    p.commit_dda_step("E", {"x": 1})
    p.tape[0]["payload"] = {"x": 999}
    ok, _ = p.attempt_promotion("LOCAL_GREEN_FOR_SCOPE")
    assert ok is False


def test_dev_105_bridge_release_blocked():
    """DEV-105 | E promotion | GovernedAlphaPipeline.promote | target "GLOBAL_RELEASE" | blocked by the human firewall"""
    p = pipeline()
    commit(p, text())
    assert p.promote("GLOBAL_RELEASE") == (False, "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL")


def test_dev_106_bridge_str_subclass_target():
    """DEV-106 | E promotion | GovernedAlphaPipeline.promote | a str subclass that equals LOCAL_GREEN_FOR_SCOPE | blocked (exact type)"""

    class Target(str):
        pass

    p = pipeline()
    commit(p, text())
    assert p.promote(Target(LOCAL_GREEN))[0] is False


def test_dev_107_bridge_promote_empty_tape():
    """DEV-107 | E promotion | GovernedAlphaPipeline.promote | LOCAL_GREEN on an empty tape | refuse"""
    assert pipeline().promote(LOCAL_GREEN)[0] is False


def test_dev_108_bridge_promote_after_ngd():
    """DEV-108 | E promotion | GovernedAlphaPipeline.promote | local monitors green, global policy red (negative gluing defect) witnessed | refuse"""
    p = pipeline()
    commit(p, text())
    assert p.record_composition(True, True, False) == -1
    assert p.promote(LOCAL_GREEN)[0] is False


def test_dev_109_bridge_promote_positive_control():
    """DEV-109 | E promotion | GovernedAlphaPipeline.promote | a licensed commit, verified tape, replay-equal receipt, no NGD | accepted (control)"""
    p = pipeline()
    commit(p, text())
    p.record_composition(True, True, True)
    assert p.promote(LOCAL_GREEN) == (True, "ACCEPTED_LOCAL_GREEN_FOR_SCOPE")


def test_dev_110_bridge_forged_mac():
    """DEV-110 | E license | GovernedAlphaPipeline.authorize | license with a made-up MAC | denied"""
    p = pipeline()
    ev = evaluate(p, text())
    assert p.authorize(ev, BridgeLicense("human", ev.digest, "E", "n1", "f" * 64)) is None


def test_dev_111_bridge_unregistered_granter():
    """DEV-111 | E license | GovernedAlphaPipeline.authorize | license signed by granter "root" the pipeline never registered | denied"""
    p = pipeline()
    ev = evaluate(p, text())
    assert p.authorize(ev, Authorizer("root", b"r" * 32).grant(ev, "n1")) is None


def test_dev_112_bridge_license_for_another_evaluation():
    """DEV-112 | E license | GovernedAlphaPipeline.authorize | valid license for proposal A presented with proposal B | denied"""
    p = pipeline()
    ev_a, ev_b = evaluate(p, text({"n": 1})), evaluate(p, text({"n": 2}))
    assert p.authorize(ev_b, Authorizer("human", KEY).grant(ev_a, "n1")) is None


def test_dev_113_bridge_nonce_double_spend():
    """DEV-113 | E license | GovernedAlphaPipeline.authorize | granter reuses nonce "n1" on a second proposal | denied"""
    p = pipeline()
    assert commit(p, text({"n": 1}), nonce="n1")[1] is not None
    assert commit(p, text({"n": 2}), nonce="n1")[1] is None


def test_dev_114_bridge_scope_mismatch():
    """DEV-114 | E license | GovernedAlphaPipeline.authorize | lift proposal (op L) presented with a license whose scope is "E" | denied"""
    p = pipeline()
    ev = evaluate(p, text({"op_letter": "L"}))
    unsigned = BridgeLicense("human", ev.digest, "E", "n1", "")
    import hashlib
    import hmac

    lic = dataclasses.replace(
        unsigned, mac=hmac.new(KEY, unsigned.body(), hashlib.sha256).hexdigest()
    )
    assert p.authorize(ev, lic) is None


def test_dev_115_bridge_lift_with_lift_scope():
    """DEV-115 | E license | GovernedAlphaPipeline.authorize | lift proposal with a "lift"-scoped license | committed (control)"""
    p = pipeline()
    _, c = commit(p, text({"op_letter": "L"}))
    assert c is not None and c.license.scope == "lift"


def test_dev_116_bridge_forged_evaluation():
    """DEV-116 | E phases | GovernedAlphaPipeline.authorize | a refused evaluation re-stamped ADMISSIBLE via dataclasses.replace | denied (authorize re-evaluates)"""
    import hashlib
    from fractions import Fraction

    from canonical_json import canonical_digest

    p = pipeline()
    ev = evaluate(p, text(locus="L9"))
    assert not ev.admissible
    payload = b'{"op_letter":"E"}'
    fields = {
        "run": "run1",
        "proposal": ev.record.digest,
        "verdict": "ADMISSIBLE",
        "op": "E",
        "cost": "1",
        "locus": "L9",
        "witness": "W1",
        "witness_digest": "0" * 64,
        "payload": hashlib.sha256(payload).hexdigest(),
        "config": ev.config_digest,
    }
    forged = dataclasses.replace(
        ev,
        verdict=Verdict.ADMISSIBLE,
        op_letter="E",
        step_cost=Fraction(1),
        locus="L9",
        witness="W1",
        witness_digest="0" * 64,
        payload=payload,
        digest=canonical_digest(fields),
    )
    # A registered granter really signs the fully populated forgery.
    lic = Authorizer("human", KEY).grant(forged, "n1")
    assert p.authorize(forged, lic) is None and len(p.entries) == 0
    assert "stale or forged" in p.refusals[-1]


def test_dev_117_bridge_cross_pipeline_evaluation():
    """DEV-117 | E phases | GovernedAlphaPipeline.authorize | evaluation made by a permissive pipeline presented to a strict one | denied"""
    from adv_support import GovernedAlphaPipeline

    lax = GovernedAlphaPipeline(
        loci={"L1", "L9"},
        witnesses={"W1": "L1", "W9": "L9"},
        initial_budget=10,
        authorizers={"human": KEY},
        run_nonce="lax",
    )
    ev = evaluate(lax, text(locus="L9", alleged_witness="W9"))
    strict = pipeline()
    assert strict.authorize(ev, Authorizer("human", KEY).grant(ev, "n1")) is None


def test_dev_118_bridge_cannot_license_refusal():
    """DEV-118 | E license | Authorizer.grant | granter asked to sign a refused evaluation | PermissionError"""
    p = pipeline()
    with pytest.raises(PermissionError):
        Authorizer("human", KEY).grant(evaluate(p, text(locus="L9")), "n1")


def test_dev_119_bridge_evaluation_is_pure():
    """DEV-119 | E phases | GovernedAlphaPipeline.evaluate | 50 evaluations of hostile and valid proposals | state digest unchanged"""
    p = pipeline()
    before = p.state_digest()
    for i in range(25):
        evaluate(p, text({"n": i}))
        evaluate(p, text({"step_cost": "-1", "n": i}))
    assert p.state_digest() == before and len(p.entries) == 0


def test_dev_120_bridge_proposal_is_inert():
    """DEV-120 | E phases | GovernedAlphaPipeline.propose | record a proposal that asks for promotion | no state change; the record is an alpha_engine Proposal"""
    p = pipeline()
    before = p.state_digest()
    rec = p.propose(text({"attempt_promotion_verdict": LOCAL_GREEN}), "agent_a")
    assert p.state_digest() == before and rec.proposal.delta is None


def test_dev_121_alpha_apply_out_of_grammar_delta():
    """DEV-121 | E alpha_engine | engine.apply_authorized | untrusted Proposal carrying an arity-3 delta outside the evaluated classes, licensed | returns None"""
    child = _branch_child()
    evil = dataclasses.replace(
        child,
        proposals=child.proposals
        + (Proposal("untrusted_text", "x", (NewForm(3), NewInst((0, 0, 0)))),),
    )
    assert apply_authorized(evil, License(True, "human", "unary", 0)) is None


def test_dev_122_alpha_apply_target_class_out_of_range():
    """DEV-122 | E alpha_engine | engine.apply_authorized | License target_class 999 | returns None"""
    assert apply_authorized(_branch_child(), License(True, "human", "unary", 999)) is None


def test_dev_123_alpha_apply_anonymous_granter():
    """DEV-123 | E alpha_engine | engine.apply_authorized | License granted by "" (hidden authorizer) | returns None"""
    assert apply_authorized(_branch_child(), License(True, "", "unary", 0)) is None


def test_dev_124_alpha_apply_forged_regime():
    """DEV-124 | E alpha_engine | engine.apply_authorized | Node whose regime is not the replay of its history | returns None, no exception"""
    child = _branch_child()
    r = child.regime
    forged = dataclasses.replace(
        child, regime=Regime(r.data, r.forms + (1,), r.insts, r.rules, r.reqs)
    )
    assert apply_authorized(forged, License(True, "human", "unary", 0)) is None


def test_dev_125_alpha_apply_malformed_delta(monkeypatch):
    """DEV-125 | E alpha_engine | engine.apply_authorized | delta instantiates datum 5 of a 2-datum regime, also planted in a forged evaluated class; and a replay that raises AdmissionError | returns None, never raises"""
    import alpha_engine.candidates as candidates
    from alpha_engine.kernel import AdmissionError

    child = _branch_child()
    lic = License(True, "human", "unary", 0)
    bad = (NewForm(1), NewInst((5,)))
    evil = dataclasses.replace(
        child, proposals=child.proposals + (Proposal("untrusted_text", "x", bad),)
    )
    assert apply_authorized(evil, lic) is None
    forged_er = dataclasses.replace(
        child.eval_result, classes=((bad,),) + child.eval_result.classes
    )
    assert apply_authorized(dataclasses.replace(evil, eval_result=forged_er), lic) is None
    assert apply_authorized(child, lic) is not None

    def inadmissible(*_a, **_k):
        raise AdmissionError("datum 5 does not exist")

    monkeypatch.setattr(candidates, "delta_events", inadmissible)
    assert apply_authorized(child, lic) is None
