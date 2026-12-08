"""Deterministic demonstration. Writes evidence/alpha_engine_receipt.json."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .candidates import Bounds
from .claim_gate import examples as claim_examples
from .engine import (
    License,
    apply_authorized,
    attach_branches,
    evaluate,
    genesis_f_node,
    genesis_l_node,
    propose_untrusted,
    record_supply,
)
from .kernel import EMPTY, Impose, Supply, certify, replay, step
from .observe import collapsed_pairs, separable


def demonstration() -> dict[str, Any]:
    inertia = step(EMPTY, Supply("<>")) == EMPTY
    node = genesis_l_node()
    collapsed = collapsed_pairs(node.regime)
    ev_mu1 = evaluate(node, "mu1", Bounds(max_arity=2))
    base_unchanged = ev_mu1.regime == node.regime
    branched = attach_branches(ev_mu1)
    n_classes_mu1 = len(branched.children)
    ev_mu2 = evaluate(node, "mu2", Bounds(max_arity=2))
    n_classes_mu2 = len(ev_mu2.eval_result.classes) if ev_mu2.eval_result else 0

    child0 = branched.children[0]
    denied = apply_authorized(
        child0, License(granted=False, granter="demo", scope="unary", target_class=0)
    )
    granted = apply_authorized(
        child0, License(granted=True, granter="demo", scope="unary", target_class=0)
    )
    assert granted is not None
    separated = granted.regime != child0.regime and separable(granted.regime, 0, 1)
    replay_ok = certify(granted.history, granted.regime)
    leftover = collapsed_pairs(granted.regime)

    f_node = genesis_f_node()
    f_collapsed = collapsed_pairs(f_node.regime)
    f_ev_mu1 = evaluate(f_node, "mu1", Bounds(max_arity=2))
    f_base_unchanged = f_ev_mu1.regime == f_node.regime
    f_n_mu1 = len(f_ev_mu1.eval_result.classes) if f_ev_mu1.eval_result else 0
    f_ev_mu2 = evaluate(f_node, "mu2", Bounds(max_arity=2))
    f_n_mu2 = len(f_ev_mu2.eval_result.classes) if f_ev_mu2.eval_result else 0
    f_branched = attach_branches(f_ev_mu2)
    f_child = f_branched.children[0]
    f_denied = apply_authorized(
        f_child, License(granted=False, granter="demo", scope="unary", target_class=0)
    )
    f_granted = apply_authorized(
        f_child, License(granted=True, granter="demo", scope="unary", target_class=0)
    )
    assert f_granted is not None
    f_sep = separable(f_granted.regime, 1, 2)
    f_leftover = collapsed_pairs(f_granted.regime)
    f_impose_count = sum(1 for e in f_granted.history if isinstance(e, Impose))
    f_req = list(f_granted.requirement) if f_granted.requirement is not None else []

    polluted = propose_untrusted(node, "all physical reality follows from the seed")
    proposal_inert = polluted.regime == node.regime

    supplied = record_supply(node, "<fresh>")
    supply_inert = supplied.regime == node.regime and len(supplied.history) == len(node.history) + 1

    claims = claim_examples()
    return {
        "authority_effect": "None",
        "enumerator_grammar": "two_item_NewForm_NewInst",
        "inertia_supply_noop": inertia,
        "reading_L_collapsed_pairs": [list(p) for p in collapsed],
        "evaluation_leaves_base": base_unchanged,
        "mu1_class_count_arity2": n_classes_mu1,
        "mu2_class_count_arity2": n_classes_mu2,
        "reading_L_mu1_class_count_local_grammar": n_classes_mu1,
        "reading_L_mu2_class_count_local_grammar": n_classes_mu2,
        "unauthorized_apply_is_none": denied is None,
        "licensed_unary_separates": separated,
        "licensed_replay_ok": replay_ok,
        "post_separation_collapsed_pairs": [list(p) for p in leftover],
        "reading_F_collapsed_pairs": [list(p) for p in f_collapsed],
        "reading_F_evaluation_leaves_base": f_base_unchanged,
        "reading_F_mu1_class_count_local_grammar": f_n_mu1,
        "reading_F_mu2_class_count_local_grammar": f_n_mu2,
        "reading_F_unauthorized_apply_is_none": f_denied is None,
        "reading_F_licensed_unary_separates_requirement": f_sep,
        "reading_F_licensed_replay_ok": certify(f_granted.history, f_granted.regime),
        "reading_F_post_license_leftover_pairs": [list(p) for p in f_leftover],
        "reading_F_leftover_pairs_need_not_be_empty": len(f_leftover) > 0,
        "reading_F_requirement_after_license": f_req,
        "reading_F_impose_count": f_impose_count,
        "untrusted_proposal_inert": proposal_inert,
        "record_supply_inert": supply_inert,
        "claim_gate": claims,
        "genesis_replay_ok": certify(node.history, node.regime),
        "empty_replay": replay(()) == EMPTY,
    }


def main() -> None:
    payload = demonstration()
    target = Path(__file__).resolve().parents[1] / "evidence" / "alpha_engine_receipt.json"
    target.parent.mkdir(exist_ok=True)
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    target.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
