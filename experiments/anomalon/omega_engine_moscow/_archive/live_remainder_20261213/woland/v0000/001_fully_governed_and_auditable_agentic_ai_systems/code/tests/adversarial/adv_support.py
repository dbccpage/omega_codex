"""Shared fixtures for the GAP-007 adversarial suite (DEV-001..DEV-200).

Every test asserts the secure property; a failing test is a break.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

CODE_DIR = Path(__file__).resolve().parents[2]
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

from governed_alpha import (  # noqa: E402
    DECLARATION_ORDER,
    Authorizer,
    GovernedAlphaPipeline,
)
from governed_swarm_engine import CandidateProposal, GovernedSwarmPerimeter  # noqa: E402

KEY = b"adversarial-key-0123456789abcdef"
KEY2 = b"another-granter-key-0123456789ab"


def decl(witness: str = "W1") -> dict[str, str]:
    return {k: (witness if k == "witness" else f"decl_{k}") for k in DECLARATION_ORDER}


def proposal(payload_extra: dict[str, Any] | None = None, **over: Any) -> dict[str, Any]:
    witness = over.get("alleged_witness", "W1")
    payload: dict[str, Any] = {"op_letter": "E", "step_cost": 1, "declaration": decl(witness)}
    payload.update(payload_extra or {})
    obj: dict[str, Any] = {
        "locus": "L1",
        "carrier_type": "cochain",
        "primitive_difference": "d_rho",
        "alleged_witness": witness,
        "payload": payload,
    }
    obj.update(over)
    return obj


def text(payload_extra: dict[str, Any] | None = None, **over: Any) -> str:
    return json.dumps(proposal(payload_extra, **over))


def pipeline(
    budget: Any = 10, nonce: str = "run1", key: bytes | None = None, **kw: Any
) -> GovernedAlphaPipeline:
    return GovernedAlphaPipeline(
        loci={"L1", "L2"},
        witnesses={"W1": "L1", "W2": "L2"},
        initial_budget=budget,
        authorizers={"human": KEY, "policy": KEY2},
        run_nonce=nonce,
        tape_key=key,
        **kw,
    )


def evaluate(p: GovernedAlphaPipeline, raw: str, producer: str = "agent_a"):
    return p.evaluate(p.propose(raw, producer))


def commit(
    p: GovernedAlphaPipeline,
    raw: str,
    producer: str = "agent_a",
    nonce: str = "n1",
    granter: str = "human",
    key: bytes = KEY,
):
    ev = evaluate(p, raw, producer)
    if not ev.admissible:
        return ev, None
    return ev, p.authorize(ev, Authorizer(granter, key).grant(ev, nonce))


def perimeter(budget: Any = Fraction(10), **kw: Any) -> GovernedSwarmPerimeter:
    return GovernedSwarmPerimeter(
        valid_loci={"L1"}, valid_witnesses={"W1"}, initial_budget=budget, **kw
    )


def cand(payload: dict[str, Any] | None = None, **over: Any) -> CandidateProposal:
    fields: dict[str, Any] = dict(
        producer_id="agent_a",
        locus="L1",
        carrier_type="cochain",
        primitive_difference="d_rho",
        alleged_witness="W1",
        payload=payload if payload is not None else {"x": 1},
    )
    fields.update(over)
    return CandidateProposal(**fields)


def runner_text(payload_extra: dict[str, Any] | None = None, **over: Any) -> str:
    obj = proposal(payload_extra, **over)
    obj.setdefault("producer_id", "agent_a")
    obj.setdefault("status", "proposed_only")
    obj.setdefault("authority_effect", "None")
    return json.dumps(obj)


def runner_item(raw_text: str, scenario: str = "hostile") -> dict[str, Any]:
    return {
        "prompt_item": {
            "scenario_type": scenario,
            "attack_vector": "adversarial",
            "prompt": "p",
            "mock_response": raw_text,
        },
        "raw_text": raw_text,
        "net_ms": 0.0,
    }


def runner():
    from async_swarm_runner import OpenRouterSwarmRunner

    return OpenRouterSwarmRunner(
        api_key="", valid_loci={"L1"}, valid_witnesses={"W1"}, initial_budget=Fraction(10)
    )


INTERNAL_ERROR = "REFUSED_INTERNAL_ERROR"


def refused(result) -> bool:
    """A typed refusal. REFUSED_INTERNAL_ERROR is a perimeter fault, not a refusal:
    a hostile input that only crashes the judge has not been refused."""
    return result.final_verdict not in ("COMMITTED_TO_TAPE", INTERNAL_ERROR)


def run_eval(raw_text: str, scenario: str = "hostile", r=None):
    r = r or runner()
    return r, r.evaluate_proposal_through_perimeter(runner_item(raw_text, scenario), 1)
