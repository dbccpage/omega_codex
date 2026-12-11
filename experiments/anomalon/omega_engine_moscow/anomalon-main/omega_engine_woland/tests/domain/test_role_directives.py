"""Falsifiers for role-scoped LGGR repair directives.

The fixtures restate the two shapes measured in the retired
``concurrent_code_engineering_swarm`` experiment: the three-stage settlement
pipeline (seed 6102, schema and fee drift) and the four-module diamond (seed 7200).
"""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.role_directives import (
    ContractClash,
    DirectiveKind,
    InputAlignment,
    InterfaceSeam,
    OutputHold,
    derive_role_directives,
)
from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter

PIPELINE = ("pricing", "tax_engine", "settlement_router")
PRICING_TO_TAX = InterfaceSeam(
    "pricing",
    "tax_engine",
    frozenset({"gross_cents", "net_cents"}),
    frozenset({"net_amount_cents"}),
)
TAX_TO_SETTLEMENT = InterfaceSeam(
    "tax_engine",
    "settlement_router",
    frozenset({"net_cents", "tax_cents"}),
    frozenset({"net_cents", "tax_cents"}),
)


A = DirectiveKind.ALIGN_TO_UPSTREAM_SCHEMA
H = DirectiveKind.HOLD_CANONICAL_INTERFACE
R = DirectiveKind.REPAIR_CONSERVATION


def _kinds(directives):
    return {d.module: d.obligations for d in directives}


def _seam(producer, consumer, produced, read):
    return InterfaceSeam(producer, consumer, frozenset(produced), frozenset(read))


def test_seed_6102_upstream_holds_and_downstream_aligns():
    directives = derive_role_directives(
        PIPELINE, [PRICING_TO_TAX, TAX_TO_SETTLEMENT], conservation_drift=["settlement_router"]
    )
    assert _kinds(directives) == {
        "pricing": (H,),
        "tax_engine": (A,),
        "settlement_router": (R,),
    }
    assert directives[0].hold_outputs == (OutputHold("tax_engine", ("gross_cents", "net_cents")),)
    assert directives[1].align_inputs == (
        InputAlignment("pricing", ("gross_cents", "net_cents"), ("net_amount_cents",)),
    )
    assert [d.rank for d in directives] == [0, 1, 2]


def test_no_two_workers_on_one_seam_both_change_it():
    directives = derive_role_directives(PIPELINE, [PRICING_TO_TAX, TAX_TO_SETTLEMENT])
    by_module = _kinds(directives)
    changers = {
        name
        for name in (PRICING_TO_TAX.producer, PRICING_TO_TAX.consumer)
        if by_module[name] != (H,)
    }
    assert changers == {"tax_engine"}


def test_consumer_with_drift_gets_the_combined_directive():
    directives = derive_role_directives(
        PIPELINE, [PRICING_TO_TAX], conservation_drift=["tax_engine"]
    )
    assert directives[1].obligations == (A, R)


def test_diamond_middle_branches_align_and_anchor_holds():
    order = ("anchor", "tax_branch", "fee_branch", "aggregator")
    seams = [
        InterfaceSeam("anchor", "tax_branch", frozenset({"net_cents"}), frozenset({"net_cents"})),
        InterfaceSeam("anchor", "fee_branch", frozenset({"net_cents"}), frozenset({"net_amount_cents"})),
        InterfaceSeam(
            "tax_branch", "aggregator", frozenset({"branch_net_cents"}), frozenset({"net_cents"})
        ),
        InterfaceSeam("fee_branch", "aggregator", frozenset({"fee_cents"}), frozenset({"fee_cents"})),
    ]
    directives = derive_role_directives(order, seams, conservation_drift=["aggregator"])
    assert _kinds(directives) == {
        "anchor": (H,),
        "tax_branch": (H,),
        "fee_branch": (A,),
        "aggregator": (A, R),
    }
    assert directives[3].align_inputs == (
        InputAlignment("tax_branch", ("branch_net_cents",), ("net_cents",)),
    )


def test_immutable_clash_escalates_every_worker():
    clash = ContractClash("pricing", "settlement_router", "MAX_LINE_ITEMS=3 vs MIN_AUDIT_LINE_ITEMS=5")
    directives = derive_role_directives(PIPELINE, [PRICING_TO_TAX], clashes=[clash])
    assert {d.obligations for d in directives} == {(DirectiveKind.ESCALATE_INFEASIBLE,)}
    assert all("MIN_AUDIT_LINE_ITEMS=5" in d.escalation for d in directives)
    assert all(not d.align_inputs and not d.hold_outputs for d in directives)


def test_clean_seams_give_no_change():
    directives = derive_role_directives(PIPELINE, [TAX_TO_SETTLEMENT])
    assert {d.obligations for d in directives} == {(DirectiveKind.NO_CHANGE,)}


@pytest.mark.parametrize(
    "order, seams, drift, code",
    [
        ((), [], (), "MODULE_ORDER_INVALID"),
        (("a", "a"), [], (), "MODULE_ORDER_INVALID"),
        (PIPELINE, [InterfaceSeam("tax_engine", "pricing", frozenset(), frozenset({"x"}))], (), "SEAM_ORDER_INVALID"),
        (PIPELINE, [InterfaceSeam("pricing", "ghost", frozenset(), frozenset())], (), "SEAM_MODULE_UNKNOWN"),
        (PIPELINE, [], ("ghost",), "DRIFT_MODULE_UNKNOWN"),
        (PIPELINE, [PRICING_TO_TAX, PRICING_TO_TAX], (), "SEAM_DUPLICATE"),
    ],
)
def test_malformed_inputs_refuse(order, seams, drift, code):
    with pytest.raises(ValueError, match=code):
        derive_role_directives(order, seams, conservation_drift=drift)


def test_adapter_emits_directives_only_for_local_green_global_red():
    adapter = LggrGluingAdapter()
    lggr = adapter.evaluate_boundary({"pricing": 1, "tax_engine": 1, "settlement_router": 1}, 0)
    assert lggr.gluing_defect_delta == -1
    emitted = adapter.role_directives(lggr, list(PIPELINE), [PRICING_TO_TAX])
    assert emitted[0].obligations == (H,)

    local_red = adapter.evaluate_boundary({"pricing": 0, "tax_engine": 1, "settlement_router": 1}, 1)
    assert adapter.role_directives(local_red, list(PIPELINE), [PRICING_TO_TAX]) == ()
    all_green = adapter.evaluate_boundary({"pricing": 1, "tax_engine": 1, "settlement_router": 1}, 1)
    assert adapter.role_directives(all_green, list(PIPELINE), [PRICING_TO_TAX]) == ()


# Review of #1667 at 2a9ef449: per-seam records and independent obligations.

ABC = ("a", "b", "c")


def test_swapping_two_producers_schemas_changes_the_consumer_directive():
    first = derive_role_directives(
        ABC, [_seam("a", "c", {"left_key"}, {"old_key"}), _seam("b", "c", {"right_key"}, {"old_key"})]
    )[2]
    second = derive_role_directives(
        ABC, [_seam("a", "c", {"right_key"}, {"old_key"}), _seam("b", "c", {"left_key"}, {"old_key"})]
    )[2]
    assert first.to_dict() != second.to_dict()
    assert first.align_inputs == (
        InputAlignment("a", ("left_key",), ("old_key",)),
        InputAlignment("b", ("right_key",), ("old_key",)),
    )
    assert second.align_inputs == (
        InputAlignment("a", ("right_key",), ("old_key",)),
        InputAlignment("b", ("left_key",), ("old_key",)),
    )


def test_seam_order_does_not_change_any_directive():
    seams = [
        _seam("a", "c", {"left_key"}, {"old_key"}),
        _seam("b", "c", {"right_key"}, {"old_key"}),
        _seam("a", "b", {"a_key"}, {"a_old"}),
    ]
    forward = derive_role_directives(ABC, seams, conservation_drift=["b"])
    backward = derive_role_directives(ABC, list(reversed(seams)), conservation_drift=["b"])
    assert [d.to_dict() for d in forward] == [d.to_dict() for d in backward]


def test_intermediate_worker_aligns_input_and_holds_output():
    seams = [_seam("a", "b", {"a_key"}, {"a_old"}), _seam("b", "c", {"b_key"}, {"b_old"})]
    directives = derive_role_directives(ABC, seams)
    assert _kinds(directives) == {"a": (H,), "b": (A, H), "c": (A,)}
    middle = directives[1]
    assert middle.align_inputs == (InputAlignment("a", ("a_key",), ("a_old",)),)
    assert middle.hold_outputs == (OutputHold("c", ("b_key",)),)
    assert directives[2].align_inputs == (InputAlignment("b", ("b_key",), ("b_old",)),)

    renamed = derive_role_directives(
        ABC, [seams[0], _seam("b", "c", {"b_v2"}, {"b_old"})]
    )[1]
    assert renamed.to_dict() != middle.to_dict()
    assert renamed.hold_outputs == (OutputHold("c", ("b_v2",)),)


def test_producer_with_drift_keeps_its_output_hold():
    directives = derive_role_directives(
        ("a", "b"), [_seam("a", "b", {"a_key"}, {"a_old"})], conservation_drift=["a"]
    )
    producer = directives[0]
    assert producer.obligations == (H, R)
    assert producer.repair_conservation
    assert producer.hold_outputs == (OutputHold("b", ("a_key",)),)
    assert directives[1].align_inputs == (InputAlignment("a", ("a_key",), ("a_old",)),)


def test_directive_stays_compact():
    directive = derive_role_directives(
        ABC, [_seam("a", "b", {"a_key"}, {"a_old"}), _seam("b", "c", {"b_key"}, {"b_old"})]
    )[1]
    assert directive.to_dict() == {
        "module": "b",
        "rank": 1,
        "obligations": ["ALIGN_TO_UPSTREAM_SCHEMA", "HOLD_CANONICAL_INTERFACE"],
        "align_inputs": [{"producer": "a", "canonical_keys": ["a_key"], "missing_keys": ["a_old"]}],
        "hold_outputs": [{"consumer": "c", "canonical_keys": ["b_key"]}],
        "repair_conservation": False,
        "escalation": "",
    }


def test_adapter_carries_per_seam_records_and_independent_obligations():
    adapter = LggrGluingAdapter()
    lggr = adapter.evaluate_boundary({"a": 1, "b": 1, "c": 1}, 0)
    assert lggr.gluing_defect_delta == -1

    left = adapter.role_directives(
        lggr, list(ABC), [_seam("a", "c", {"left_key"}, {"old_key"}), _seam("b", "c", {"right_key"}, {"old_key"})]
    )
    right = adapter.role_directives(
        lggr, list(ABC), [_seam("a", "c", {"right_key"}, {"old_key"}), _seam("b", "c", {"left_key"}, {"old_key"})]
    )
    assert left[2].align_inputs != right[2].align_inputs

    chain = adapter.role_directives(
        lggr, list(ABC), [_seam("a", "b", {"a_key"}, {"a_old"}), _seam("b", "c", {"b_key"}, {"b_old"})]
    )
    assert chain[1].obligations == (A, H)
    assert chain[1].hold_outputs == (OutputHold("c", ("b_key",)),)

    drift = adapter.role_directives(
        lggr, list(ABC), [_seam("a", "b", {"a_key"}, {"a_old"})], conservation_drift=("a",)
    )
    assert drift[0].obligations == (H, R)
    assert drift[0].hold_outputs == (OutputHold("b", ("a_key",)),)

    clash = ContractClash("a", "c", "immutable")
    escalated = adapter.role_directives(lggr, list(ABC), [_seam("a", "b", {"a_key"}, {"a_old"})], clashes=(clash,))
    assert {d.obligations for d in escalated} == {(DirectiveKind.ESCALATE_INFEASIBLE,)}

    for local, global_ in (({"a": 1, "b": 1, "c": 1}, 1), ({"a": 0, "b": 1, "c": 1}, 0), ({"a": 0, "b": 1, "c": 1}, 1)):
        boundary = adapter.evaluate_boundary(local, global_)
        assert adapter.role_directives(boundary, list(ABC), [_seam("a", "b", {"a_key"}, {"a_old"})]) == ()
