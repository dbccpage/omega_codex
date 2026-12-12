"""Deterministic demonstration of the reasoning upgrade.

Writes evidence/reasoning_receipt.json — a separate receipt from the v0.1
demonstration, so the Rust-mirrored v0.1 receipt (AE-INDEP-RUST) is untouched.
Every value here is a recorded outcome of running the drivers, including the
refusals; nothing is asserted at a grade above what the records carry.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .branch import Authorization, BranchRecord, ExploreAll, ExploreSubset, explore
from .candidates import Bounds
from .dcnf import DCNFViolation, census_ok, check_kind_and_grade
from .engine import Node, genesis_f_node, genesis_l_node
from .grades import Grade
from .lift import (
    AdmitCell,
    Cell,
    Complex,
    LiftRefusal,
    attach,
    certify_lift,
    d2_zero,
    filled_triangle,
    hollow_triangle,
    is_boundary,
    lift,
    replay_lift,
    triangle_cycle,
    witness_obstruction,
)


class _Fabricating:
    """Injected defect: authorizes a class outside the retained tie set."""

    policy_id = "fabricating_probe"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return (Authorization(len(node.children) + 99, "fabricated branch"),)


class _ForcedWording:
    """Injected defect: describes a choice as forced with no declared scope."""

    policy_id = "forced_wording_probe"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return (Authorization(0, "this branch is forced"),)


def _refusal_text(fn: Any, *args: Any, **kwargs: Any) -> str:
    try:
        fn(*args, **kwargs)
    except (DCNFViolation, LiftRefusal) as exc:
        return str(exc)
    return ""


def reasoning_demonstration() -> dict[str, Any]:
    bounds = Bounds(max_arity=2)

    # --- Driver A on reading L: branch on the mu1 tie, explore all --------------
    res_l = explore(genesis_l_node(), ExploreAll(), "mu1", bounds, node_id="L")
    rec_l = res_l.record
    # --- Driver A on reading F: explore a declared subset; the rest stay open ---
    res_f = explore(genesis_f_node(), ExploreSubset((0,)), "mu1", bounds, node_id="F")
    rec_f = res_f.record

    # --- Driver A refusals (the injection standard, run live) -------------------
    a2 = _refusal_text(explore, genesis_l_node(), _Fabricating(), "mu1", bounds)
    a3_word = _refusal_text(explore, genesis_l_node(), _ForcedWording(), "mu1", bounds)
    inflated = BranchRecord(
        node_id="probe",
        tie_set=rec_l.tie_set,
        selected=rec_l.selected,
        policy_id="probe",
        justification="chosen",
        downstream_score=(),
        grade=Grade.DERIVATION,
    )
    a3_grade = _refusal_text(
        check_kind_and_grade, inflated.kind, inflated.grade, inflated.justification, inflated.scope
    )
    a5 = _refusal_text(census_ok, 1, 0, 0, len(rec_l.tie_set))

    # --- Driver B: cap the hollow triangle ---------------------------------------
    hollow = hollow_triangle()
    omega = triangle_cycle()
    witness = witness_obstruction(hollow, omega, 1)
    lifted = lift(hollow, omega, 1, "abc", "lift_policy", "cap the witnessed 1-cycle", node_id="T")
    after = lifted.after
    # --- Driver B refusals -------------------------------------------------------
    b1 = _refusal_text(lift, filled_triangle(), omega, 1, "abc2", "p", "already exact")
    b1_noncycle = _refusal_text(lift, hollow, frozenset({"ab"}), 1, "x", "p", "not a cycle")
    b3 = _refusal_text(attach, hollow, AdmitCell("bad", 2, frozenset({"ab"})))
    bad_cap = Complex(hollow.cells + (Cell("abc", 2, frozenset({"ab", "bc"})),))
    b2_ok, b2 = certify_lift(hollow, bad_cap, omega, 1, "abc")
    tampered = Complex((Cell("a", 0, frozenset({"b"})),) + after.cells[1:])
    b5_ok, b5 = certify_lift(hollow, tampered, omega, 1, "abc")

    return {
        "authority_effect": "None",
        "invariant": "Declared Choice, Never Forced (DCNF)",
        "demand_source": "supplied: L requires (0,1), F requires (1,2); no demand generated (AE-NOGEN)",
        "L_tie_set_size": len(rec_l.tie_set),
        "L_selected_size": len(rec_l.selected),
        "L_expanded_size": len(res_l.expanded),
        "L_pruned": [[p.dropped, p.reason] for p in res_l.prunes],
        "L_open_size": len(res_l.open_),
        "L_all_expansions_replay_certified": all(n.certified() for _, n in res_l.expanded),
        "L_record_kind": rec_l.kind,
        "L_record_grade": rec_l.grade.name,
        "L_policy_id": rec_l.policy_id,
        "L_downstream_scores": {k: dict(s) for k, s in rec_l.downstream_score},
        "F_tie_set_size": len(rec_f.tie_set),
        "F_selected_size": len(rec_f.selected),
        "F_open_size": len(res_f.open_),
        "F_retained_not_explored_stay_open": len(res_f.open_)
        == len(rec_f.tie_set) - len(rec_f.selected),
        "A2_fabricated_branch_refused": "A2" in a2,
        "A3_forced_wording_refused": "A3" in a3_word,
        "A3_grade_inflation_refused": "A3" in a3_grade,
        "A5_silent_prune_refused": "A5" in a5,
        "B_witness": None
        if witness is None
        else {"omega": list(witness.omega), "dim": witness.dim},
        "B_lift_fired": True,
        "B2_cap_boundary_is_omega": after.cell("abc").boundary == omega,
        "B2_omega_is_boundary_after": is_boundary(after, omega, 1),
        "B2_omega_was_not_boundary_before": not is_boundary(hollow, omega, 1),
        "B3_d2_zero_after": d2_zero(after),
        "B4_after_equals_replay": replay_lift(hollow, [lifted.event]) == after,
        "B5_prior_cells_unchanged": after.cells[: len(hollow.cells)] == hollow.cells,
        "B_record_kind": lifted.record.kind,
        "B_record_grade": lifted.record.grade.name,
        "B1_fire_on_exact_refused": "B1" in b1,
        "B1_fire_on_noncycle_refused": "B1" in b1_noncycle,
        "B3_noncycle_boundary_refused": "B3" in b3,
        "B2_bad_cap_named": (not b2_ok) and "B2" in b2,
        "B5_tampered_prior_named": (not b5_ok) and "B5" in b5,
    }


def main() -> None:
    payload = reasoning_demonstration()
    target = Path(__file__).resolve().parents[1] / "evidence" / "reasoning_receipt.json"
    target.parent.mkdir(exist_ok=True)
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    target.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
