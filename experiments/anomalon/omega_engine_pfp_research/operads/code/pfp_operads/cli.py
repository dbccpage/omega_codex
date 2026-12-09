"""Runnable CLI and cross-language parity vector generator for pfp_operads.

Usage: py -3.12 -m pfp_operads <subcommand> ...
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Sequence, TypeVar

from .colours import (
    AUTHORITY_EFFECT_NONE,
    CANONICAL_COLOURS,
    SETTLED_SUBCOLOURS,
    Colour,
    Ok,
    Polarity,
    Refusal,
    RefusalCode,
    ResidualEffect,
    Result,
    Terms,
    canonical_json,
    format_fraction,
)
from .inventory import load_inventory_file
from .planar import (
    MAX_OP_COST,
    OperadOp,
    checked_total_cost,
    collect_ops,
    compose_at,
    corolla,
    evaluate_tree,
    identity_op,
    normalise_tree,
    tree_canonical_json,
    tree_digest,
    validate_tree,
)
from .polarized import AntiOpGuard, GraftSite, PolarizedOperad, SomaticWeight
from .receipts import DeliberationReceipt, sha256_canonical
from .resolver import OpResolver
from .slices import AgentSlice, SwarmWing
from .subcolours import (
    FACET_NAMES,
    LifecycleFacets,
    check_exact_subcolour,
    check_facet_names,
    check_port_refines_base,
    check_tree_refines_coarse,
    parse_port,
    parse_subcolour,
)
from .treg_residual import CheckedFalsePositive, ResidualTracker, TregSupervisor

_T = TypeVar("_T")


def _unwrap_ok(res: Result[_T], context: str) -> _T:
    if isinstance(res, Ok):
        return res.value
    raise RuntimeError(f"Unexpected refusal in {context}: {res.code.value}: {res.message}")


def _unwrap_refusal(res: Result[Any], context: str) -> Refusal:
    if isinstance(res, Refusal):
        return res
    raise RuntimeError(f"Expected refusal in {context}, got Ok({res.value!r})")


def build_default_parity_operad() -> PolarizedOperad:
    """Canonical finite operad fixture shared between Python and Rust parity tests."""
    op_lint = OperadOp(
        op_id="lint_code",
        inputs=(Colour.CODE,),
        output=Colour.AUDIT,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.CONTRACTIVE,
        capability_slice=SwarmWing.TECHNE.value,
        terms=Terms(holds_on=("closed_c10", "planar_order")),
        cost=1,
    )
    op_lint_b = OperadOp(
        op_id="lint_code_b",
        inputs=(Colour.CODE,),
        output=Colour.AUDIT,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.UNKNOWN,
        capability_slice=SwarmWing.TECHNE.value,
        terms=Terms(holds_on=("closed_c10",)),
        cost=1,
    )
    op_verify = OperadOp(
        op_id="verify_proof",
        inputs=(Colour.PROOF,),
        output=Colour.AUDIT,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.NEUTRAL,
        capability_slice=SwarmWing.PANEPISTIMION.value,
        terms=Terms(holds_on=("closed_c10", "lean_core")),
        cost=2,
    )
    op_compile = OperadOp(
        op_id="compile_receipt",
        inputs=(Colour.AUDIT, Colour.STATE),
        output=Colour.RECEIPT,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.NEUTRAL,
        capability_slice=SwarmWing.TECHNE.value,
        terms=Terms(holds_on=("closed_c10", "non_authority")),
        cost=1,
    )
    op_publish = OperadOp(
        op_id="draft_post",
        inputs=(Colour.RECEIPT,),
        output=Colour.POST,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.UNKNOWN,
        capability_slice=SwarmWing.OOUTWIRE.value,
        terms=Terms(holds_on=("closed_c10", "claim_hygiene")),
        cost=1,
    )
    anti_hype = AntiOpGuard(
        anti_op_id="anti_hype_lint",
        target_op_id="lint_code",
        slot=0,
        inspects=Colour.CODE,
        refusal_code=RefusalCode.POLARITY_BLOCKED,
        graft_site=GraftSite.VERTEX,
        somatic_weight=SomaticWeight(weight=Fraction(1, 1), decay_num=1, decay_den=2),
        summary="Refuse code payloads carrying forbidden hype tokens",
    )
    return PolarizedOperad(
        constructive_ops=(op_lint, op_lint_b, op_verify, op_compile, op_publish),
        anti_ops=(anti_hype,),
    )


def generate_parity_vectors() -> dict[str, Any]:
    """Generate deterministic cross-language parity vectors consumed by Python and Rust tests."""
    operad = build_default_parity_operad()
    resolver = OpResolver(operad)

    res_id = _unwrap_ok(resolver.resolve([Colour.CODE], Colour.CODE), "identity_code_to_code")
    res_tie = _unwrap_ok(resolver.resolve([Colour.CODE], Colour.AUDIT), "tie_break_code_to_audit")
    res_multi = _unwrap_ok(
        resolver.resolve([Colour.CODE, Colour.STATE], Colour.RECEIPT),
        "multi_step_code_state_to_receipt",
    )
    res_order_fail = _unwrap_refusal(
        resolver.resolve([Colour.STATE, Colour.CODE], Colour.RECEIPT),
        "planar_order_refusal",
    )
    res_blocked = _unwrap_refusal(
        resolver.resolve(
            [Colour.CODE, Colour.STATE],
            Colour.RECEIPT,
            detectors={"anti_hype_lint": lambda _subj: True},
            subject={"payload": "bad"},
        ),
        "polarity_blocked",
    )
    panep_slice = AgentSlice(
        agent_id="panep_reviewer",
        wing=SwarmWing.PANEPISTIMION,
        licensed_operations=frozenset({"verify_proof"}),
        allowed_inputs=frozenset({Colour.PROOF}),
        allowed_outputs=frozenset({Colour.AUDIT}),
    )
    res_slice_fail = _unwrap_refusal(
        resolver.resolve([Colour.CODE], Colour.AUDIT, agent_slice=panep_slice),
        "slice_violation",
    )

    op_compile = operad.get_op("compile_receipt")
    op_lint = operad.get_op("lint_code")
    if op_compile is None or op_lint is None:
        raise RuntimeError("Default parity operad missing compile_receipt or lint_code")
    composed_tree = _unwrap_ok(
        compose_at(corolla(op_compile), 0, corolla(op_lint)),
        "compose_compile_lint",
    )
    left_id = _unwrap_ok(
        compose_at(corolla(identity_op(Colour.RECEIPT)), 0, composed_tree),
        "left_identity_compose",
    )
    left_norm = _unwrap_ok(normalise_tree(left_id), "left_identity_normalise")
    if left_norm != composed_tree:
        raise RuntimeError("Left identity law check failed during parity vector generation")

    def _run_treg_sequence(
        op_name: str, steps: list[tuple[bool, bool, str | None]]
    ) -> dict[str, Any]:
        sup = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        last_decision = None
        step_records: list[dict[str, Any]] = []
        for idx, (suppressed, danger, fp_seed) in enumerate(steps):
            fp = None
            subj_hash: str | None = None
            ev_hash: str | None = None
            if fp_seed is not None:
                subj_hash = sha256_canonical({"idx": idx, "seed": fp_seed})
                ev_hash = sha256_canonical({"evidence": fp_seed, "idx": idx})
                fp = _unwrap_ok(
                    CheckedFalsePositive.create(
                        target_operation=op_name,
                        subject_sha256=subj_hash,
                        checker_id="independent_checker",
                        evidence_sha256=ev_hash,
                    ),
                    f"fp_{op_name}_{idx}",
                )
            step_records.append(
                {
                    "danger_confirmed": danger,
                    "evidence_sha256": ev_hash,
                    "subject_sha256": subj_hash,
                    "suppressed": suppressed,
                }
            )
            last_decision = _unwrap_ok(
                sup.record_step(
                    op_name,
                    suppressed=suppressed,
                    danger_confirmed=danger,
                    false_positive=fp,
                    learned_detector=True,
                ),
                f"treg_{op_name}_{idx}",
            )
        if last_decision is None:
            raise RuntimeError(f"Empty Treg sequence for {op_name}")
        emitted = sup.receipt_for(op_name)
        return {
            "authority_level": last_decision.authority_level.value,
            "downgraded": sup.is_downgraded(op_name),
            "false_positive_count": last_decision.false_positive_count,
            "operation_name": op_name,
            "receipt_hash": emitted.receipt_hash if emitted else None,
            "sample_count": last_decision.sample_count,
            "steps": step_records,
            "toxicity": format_fraction(last_decision.toxicity),
        }

    treg_n2_all_fp = _run_treg_sequence(
        "anti_learned_a",
        [(True, False, "s1"), (True, False, "s2")],
    )
    treg_n3_one_fp = _run_treg_sequence(
        "anti_learned_b",
        [(True, True, None), (True, True, None), (True, False, "s1")],
    )
    treg_n3_two_fp = _run_treg_sequence(
        "anti_learned_e",
        [(True, True, None), (True, False, "s1"), (True, False, "s2")],
    )
    treg_n5_exact_boundary = _run_treg_sequence(
        "anti_learned_c",
        [
            (True, True, None),
            (True, True, None),
            (True, True, None),
            (True, False, "s1"),
            (True, False, "s2"),
        ],
    )
    treg_n5_over_boundary = _run_treg_sequence(
        "anti_learned_d",
        [
            (True, True, None),
            (True, True, None),
            (True, False, "s1"),
            (True, False, "s2"),
            (True, False, "s3"),
        ],
    )

    tracker = ResidualTracker(window_size=3)
    _unwrap_ok(tracker.record("op_prov", Fraction(5, 2), Fraction(2, 1)), "res_prov_1")
    prov_status = _unwrap_ok(tracker.record("op_prov", Fraction(2, 1), Fraction(3, 2)), "res_prov_2")

    _unwrap_ok(tracker.record("op_contractive", Fraction(4, 1), Fraction(3, 1)), "res_cont_1")
    _unwrap_ok(tracker.record("op_contractive", Fraction(3, 1), Fraction(3, 1)), "res_cont_2")
    cont_status = _unwrap_ok(
        tracker.record("op_contractive", Fraction(3, 1), Fraction(5, 2)),
        "res_cont_3",
    )

    _unwrap_ok(tracker.record("op_dilative", Fraction(2, 1), Fraction(1, 1)), "res_dil_1")
    _unwrap_ok(tracker.record("op_dilative", Fraction(1, 1), Fraction(1, 1)), "res_dil_2")
    dil_status = _unwrap_ok(
        tracker.record("op_dilative", Fraction(1, 1), Fraction(3, 2)),
        "res_dil_3",
    )

    sw = SomaticWeight(weight=Fraction(3, 4), decay_num=1, decay_den=2)
    sw_after = _unwrap_ok(sw.decay(steps=3), "somatic_decay")

    input_digest = sha256_canonical({"inputs": ["Code", "State"]})
    inventory_digest = sha256_canonical({"inventory": "pfp_operads_v0_parity"})
    ok_rcpt = _unwrap_ok(
        DeliberationReceipt.create(
            receipt_id="rcpt-parity-001",
            op_ids=["compile_receipt", "lint_code"],
            input_colours=[Colour.CODE, Colour.STATE],
            output_colour=Colour.RECEIPT,
            input_digest=input_digest,
            inventory_digest=inventory_digest,
            tree_digest=tree_digest(composed_tree),
            outcome="OK",
            refusal_code=None,
            terms=Terms(holds_on=("closed_c10", "non_authority", "planar_order")),
            authority_effect=AUTHORITY_EFFECT_NONE,
        ),
        "ok_receipt",
    )
    refused_rcpt = _unwrap_ok(
        DeliberationReceipt.create(
            receipt_id="rcpt-parity-002",
            op_ids=["lint_code"],
            input_colours=[Colour.CODE],
            output_colour=Colour.AUDIT,
            input_digest=input_digest,
            inventory_digest=inventory_digest,
            tree_digest=tree_digest(corolla(op_lint)),
            outcome="REFUSED",
            refusal_code=RefusalCode.POLARITY_BLOCKED,
            terms=Terms(holds_on=("closed_c10", "fail_closed")),
            authority_effect=AUTHORITY_EFFECT_NONE,
        ),
        "refused_receipt",
    )

    def _run_treg_transition_case(
        op_name: str, steps: list[tuple[bool, bool, str | None, bool]]
    ) -> dict[str, Any]:
        sup = TregSupervisor(tau_threshold=Fraction(2, 5), min_suppressions=3)
        step_results: list[dict[str, Any]] = []
        input_steps: list[dict[str, Any]] = []
        for idx, (suppressed, danger, fp_seed, learned) in enumerate(steps):
            fp = None
            subj_hash: str | None = None
            ev_hash: str | None = None
            if fp_seed is not None:
                subj_hash = sha256_canonical({"idx": idx, "seed": fp_seed})
                ev_hash = sha256_canonical({"evidence": fp_seed, "idx": idx})
                fp = _unwrap_ok(
                    CheckedFalsePositive.create(
                        target_operation=op_name,
                        subject_sha256=subj_hash,
                        checker_id="independent_checker",
                        evidence_sha256=ev_hash,
                    ),
                    f"tseq_fp_{op_name}_{idx}",
                )
            input_steps.append(
                {
                    "danger_confirmed": danger,
                    "evidence_sha256": ev_hash,
                    "learned_detector": learned,
                    "subject_sha256": subj_hash,
                    "suppressed": suppressed,
                }
            )
            res = sup.record_step(
                op_name,
                suppressed=suppressed,
                danger_confirmed=danger,
                false_positive=fp,
                learned_detector=learned,
            )
            if isinstance(res, Ok):
                step_results.append(
                    {
                        "authority_level": res.value.authority_level.value,
                        "downgraded_now": res.value.downgraded_now,
                        "false_positive_count": res.value.false_positive_count,
                        "outcome": "OK",
                        "sample_count": res.value.sample_count,
                        "toxicity": format_fraction(res.value.toxicity),
                    }
                )
            else:
                step_results.append(
                    {
                        "outcome": "REFUSED",
                        "refusal_code": res.code.value,
                    }
                )
        emitted = sup.receipt_for(op_name)
        return {
            "final_authority_level": sup.authority_level(op_name).value,
            "final_downgraded": sup.is_downgraded(op_name),
            "operation_name": op_name,
            "receipt_hash": emitted.receipt_hash if emitted else None,
            "step_results": step_results,
            "steps": input_steps,
        }

    treg_transition_consistent = _run_treg_transition_case(
        "anti_seq_ok",
        [
            (True, False, "seq_a", True),
            (True, False, "seq_b", True),
            (True, True, None, True),
        ],
    )
    treg_transition_inconsistent = _run_treg_transition_case(
        "anti_seq_bad",
        [
            (True, False, "inc_a", True),
            (True, False, "inc_b", True),
            (True, True, None, False),
        ],
    )

    json_edge_del_obj = {"text": "\x7f"}
    json_edge_mixed_obj = {"text": "a\x00b\x1fc\x7fd\u00e9"}

    op_max = OperadOp(
        op_id="max_cost_step",
        inputs=(Colour.STATE,),
        output=Colour.CODE,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.NEUTRAL,
        capability_slice=SwarmWing.TECHNE.value,
        terms=Terms(holds_on=("bounded_cost",)),
        cost=MAX_OP_COST,
    )
    op_one = OperadOp(
        op_id="one_cost_step",
        inputs=(Colour.CODE,),
        output=Colour.PROOF,
        polarity=Polarity.PLUS,
        residual_effect=ResidualEffect.NEUTRAL,
        capability_slice=SwarmWing.TECHNE.value,
        terms=Terms(holds_on=("bounded_cost",)),
        cost=1,
    )
    overflow_tree = _unwrap_ok(
        compose_at(corolla(op_one), 0, corolla(op_max)),
        "cost_overflow_tree",
    )
    overflow_cost_ref = _unwrap_refusal(checked_total_cost(overflow_tree), "checked_total_cost_overflow")
    overflow_eval_ref = _unwrap_refusal(
        evaluate_tree(overflow_tree, ["s"], {"max_cost_step": lambda a: a[0], "one_cost_step": lambda a: a[0]}),
        "evaluate_tree_overflow",
    )
    overflow_res_ref = _unwrap_refusal(
        OpResolver(PolarizedOperad(constructive_ops=(op_max, op_one))).resolve([Colour.STATE], Colour.PROOF),
        "resolve_overflow",
    )
    if not (
        overflow_cost_ref.code is RefusalCode.INVALID_RATIONAL
        and overflow_eval_ref.code is RefusalCode.INVALID_RATIONAL
        and overflow_res_ref.code is RefusalCode.INVALID_RATIONAL
    ):
        raise RuntimeError("Cost overflow parity boundary check did not refuse with INVALID_RATIONAL")

    sub_cases: list[dict[str, Any]] = [
        {"case_id": "op18-refine-ok", "kind": "port_base", "expected_base": "Audit", "actual": "Audit.verdict"},
        {"case_id": "op18-refine-ok-code", "kind": "port_base", "expected_base": "Code", "actual": "Code.purged"},
        {"case_id": "op18-port-base-only-ok", "kind": "port_base", "expected_base": "Audit", "actual": "Audit"},
        {"case_id": "op18-swap-falsifier", "kind": "exact_sub", "expected_sub": "Audit.verdict", "actual": "Audit.hype_hits"},
        {"case_id": "op18-wrong-base", "kind": "port_base", "expected_base": "Ledger", "actual": "Audit.verdict"},
        {"case_id": "op18-unlisted-sub", "kind": "port_base", "expected_base": "Audit", "actual": "Audit.unknown"},
        {"case_id": "op18-strict-base-only", "kind": "strict_sub", "actual": "Audit"},
        {"case_id": "op18-malformed", "kind": "port_base", "expected_base": "Audit", "actual": "Audit.verdict.extra"},
        {"case_id": "op18-non-string", "kind": "port_base", "expected_base": "Audit", "actual": 42},
        {
            "case_id": "op18-coarse-to-fine-ok",
            "kind": "tree_refines",
            "fine_leaves": ["Audit.verdict", "Code.purged"],
            "fine_root": "Ledger.source_hashes",
            "coarse_inputs": ["Audit", "Code"],
            "coarse_output": "Ledger",
        },
        {
            "case_id": "op18-coarse-to-fine-leaf-swap",
            "kind": "tree_refines",
            "fine_leaves": ["Code.purged", "Audit.verdict"],
            "fine_root": "Ledger.source_hashes",
            "coarse_inputs": ["Audit", "Code"],
            "coarse_output": "Ledger",
        },
        {"case_id": "op18-facets-complete", "kind": "facet_names", "facets": list(FACET_NAMES)},
        {"case_id": "op18-facets-missing", "kind": "facet_names", "facets": ["Declaration", "Terms"]},
        {
            "case_id": "op18-facets-duplicate",
            "kind": "facet_names",
            "facets": ["Declaration", "Declaration", "Terms", "Validation", "SchemaBinding", "ExecutorBinding"],
        },
        {
            "case_id": "op18-facets-unknown",
            "kind": "facet_names",
            "facets": ["Declaration", "SchemaBinding", "ExecutorBinding", "Validation", "LegacyAdmission"],
        },
        {
            "case_id": "op18-lifecycle-executable",
            "kind": "lifecycle",
            "mapping": {
                "Declaration": "Declared",
                "SchemaBinding": "Bound",
                "ExecutorBinding": "Bound",
                "Validation": "Validated",
                "Terms": "Held",
            },
        },
        {
            "case_id": "op18-lifecycle-unheld",
            "kind": "lifecycle",
            "mapping": {
                "Declaration": "Declared",
                "SchemaBinding": "Bound",
                "ExecutorBinding": "Bound",
                "Validation": "Validated",
                "Terms": "Unheld",
            },
        },
    ]
    for entry in sub_cases:
        kind = entry["kind"]
        if kind == "port_base":
            r = check_port_refines_base(entry["expected_base"], entry["actual"])
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
            entry["erased_base"] = r.value.erase().value if isinstance(r, Ok) else None
        elif kind == "strict_sub":
            r = parse_subcolour(entry["actual"])
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
        elif kind == "exact_sub":
            r = check_exact_subcolour(entry["expected_sub"], entry["actual"])
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
        elif kind == "tree_refines":
            r = check_tree_refines_coarse(
                entry["fine_leaves"], entry["fine_root"], entry["coarse_inputs"], entry["coarse_output"]
            )
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
        elif kind == "facet_names":
            r = check_facet_names(entry["facets"])
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
        elif kind == "lifecycle":
            r = LifecycleFacets.parse(entry["mapping"])
            entry["expected_outcome"] = "OK" if isinstance(r, Ok) else "REFUSED"
            entry["expected_refusal"] = None if isinstance(r, Ok) else r.code.value
            entry["expected_executable"] = r.value.is_executable if isinstance(r, Ok) else False

    return {
        "anti_ops": [
            {
                "anti_op_id": g.anti_op_id,
                "graft_site": g.graft_site.value,
                "inspects": g.inspects.value,
                "refusal_code": g.refusal_code.value,
                "slot": g.slot,
                "target_op_id": g.target_op_id,
            }
            for g in operad.anti_ops
        ],
        "authority_effect": AUTHORITY_EFFECT_NONE,
        "canonical_colours": list(CANONICAL_COLOURS),
        "canonical_json_edge_cases": {
            "control_and_unicode": {
                "canonical_json": canonical_json(json_edge_mixed_obj),
                "sha256": sha256_canonical(json_edge_mixed_obj),
            },
            "del_u007f": {
                "canonical_json": canonical_json(json_edge_del_obj),
                "sha256": sha256_canonical(json_edge_del_obj),
            },
        },
        "cost_overflow_boundary": {
            "expected_refusal": RefusalCode.INVALID_RATIONAL.value,
            "first_cost": MAX_OP_COST,
            "goal": Colour.PROOF.value,
            "inputs": [Colour.STATE.value],
            "max_op_cost": MAX_OP_COST,
            "ops": [op_max.to_dict(), op_one.to_dict()],
            "second_cost": 1,
        },
        "composition": {
            "composed_tree_canonical": tree_canonical_json(composed_tree),
            "composed_tree_sha256": tree_digest(composed_tree),
            "leaf_colours": [c.value for c in composed_tree.leaf_colours],
            "output": composed_tree.output.value,
            "total_cost": composed_tree.total_cost,
        },
        "ops": [op.to_dict() for op in operad.constructive_ops],
        "receipts": {
            "ok_receipt": {
                "canonical_payload": ok_rcpt.canonical_payload,
                "digest_sha256": ok_rcpt.digest_sha256,
                "fields": ok_rcpt.to_dict(),
            },
            "refused_receipt": {
                "canonical_payload": refused_rcpt.canonical_payload,
                "digest_sha256": refused_rcpt.digest_sha256,
                "fields": refused_rcpt.to_dict(),
            },
        },
        "residual_cases": [
            {
                "expected_status": prov_status.value,
                "observations": [
                    {"after": [2, 1], "before": [5, 2]},
                    {"after": [3, 2], "before": [2, 1]},
                ],
                "op_id": "op_prov",
            },
            {
                "expected_status": cont_status.value,
                "observations": [
                    {"after": [3, 1], "before": [4, 1]},
                    {"after": [3, 1], "before": [3, 1]},
                    {"after": [5, 2], "before": [3, 1]},
                ],
                "op_id": "op_contractive",
            },
            {
                "expected_status": dil_status.value,
                "observations": [
                    {"after": [1, 1], "before": [2, 1]},
                    {"after": [1, 1], "before": [1, 1]},
                    {"after": [3, 2], "before": [1, 1]},
                ],
                "op_id": "op_dilative",
            },
        ],
        "resolver_cases": [
            {
                "case_id": "identity_code_to_code",
                "expected_outcome": "OK",
                "expected_tree_canonical": res_id.tree_canonical,
                "expected_tree_sha256": res_id.tree_sha256,
                "goal": "Code",
                "inputs": ["Code"],
                "max_ops": 4,
            },
            {
                "case_id": "tie_break_code_to_audit",
                "expected_outcome": "OK",
                "expected_tree_canonical": res_tie.tree_canonical,
                "expected_tree_sha256": res_tie.tree_sha256,
                "goal": "Audit",
                "inputs": ["Code"],
                "max_ops": 4,
            },
            {
                "case_id": "multi_step_code_state_to_receipt",
                "expected_outcome": "OK",
                "expected_tree_canonical": res_multi.tree_canonical,
                "expected_tree_sha256": res_multi.tree_sha256,
                "goal": "Receipt",
                "inputs": ["Code", "State"],
                "max_ops": 4,
            },
            {
                "case_id": "planar_order_refusal_state_code_to_receipt",
                "expected_outcome": "REFUSED",
                "expected_refusal": res_order_fail.code.value,
                "goal": "Receipt",
                "inputs": ["State", "Code"],
                "max_ops": 4,
            },
            {
                "case_id": "polarity_blocked_anti_hype",
                "expected_outcome": "REFUSED",
                "expected_refusal": res_blocked.code.value,
                "fire_anti_ops": ["anti_hype_lint"],
                "goal": "Receipt",
                "inputs": ["Code", "State"],
                "max_ops": 4,
            },
            {
                "case_id": "slice_violation_panep_code_to_audit",
                "expected_outcome": "REFUSED",
                "expected_refusal": res_slice_fail.code.value,
                "goal": "Audit",
                "inputs": ["Code"],
                "max_ops": 4,
                "slice": {
                    "agent_id": "panep_reviewer",
                    "allowed_inputs": ["Proof"],
                    "allowed_outputs": ["Audit"],
                    "licensed_operations": ["verify_proof"],
                    "wing": "PANEPISTIMION",
                },
            },
        ],
        "schema_version": "pfp.operads.parity_vectors.v0",
        "somatic_decay": {
            "decay_den": 2,
            "decay_num": 1,
            "expected_weight": format_fraction(sw_after.weight),
            "initial_weight": "3/4",
            "steps": 3,
        },
        "subcolours_op18": {
            "authority_effect": AUTHORITY_EFFECT_NONE,
            "cases": sub_cases,
            "facet_names": list(FACET_NAMES),
            "settled_subcolours": list(SETTLED_SUBCOLOURS),
        },
        "treg_cases": {
            "n2_all_fp": treg_n2_all_fp,
            "n3_one_fp": treg_n3_one_fp,
            "n3_two_fp": treg_n3_two_fp,
            "n5_exact_boundary": treg_n5_exact_boundary,
            "n5_over_boundary": treg_n5_over_boundary,
        },
        "treg_transition_sequences": {
            "consistent_downgrade_2_of_3": treg_transition_consistent,
            "inconsistent_learned_flag_refused": treg_transition_inconsistent,
        },
    }


def _parse_colour_list(csv: str) -> list[Colour]:
    items = [s.strip() for s in csv.split(",") if s.strip()]
    out: list[Colour] = []
    for item in items:
        res = Colour.parse(item)
        if res.is_refusal:
            raise ValueError(f"{res.code.value}: {res.message}")
        out.append(res.value)
    return out


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="pfp_operads",
        description="PFP Operads v0.0 zero-float planar polarized operad CLI (AuthorityEffect: None).",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_resolve = sub.add_parser("resolve", help="Resolve shortest planar tree from inputs to goal.")
    p_resolve.add_argument("--inputs", required=True, help="Comma-separated C_10 colours, e.g. Code,State")
    p_resolve.add_argument("--goal", required=True, help="Target C_10 colour, e.g. Receipt")
    p_resolve.add_argument("--max-ops", type=int, default=4)
    p_resolve.add_argument("--inventory", default=None, help="Optional JSON/YAML inventory path")

    p_verify = sub.add_parser("verify-tree", help="Validate a single-op corolla or default composed tree.")
    p_verify.add_argument("--op-id", default="compile_receipt")

    p_treg = sub.add_parser("check-treg", help="Evaluate exact rational Treg threshold for (fp, total).")
    p_treg.add_argument("--op-id", default="anti_learned")
    p_treg.add_argument("--false-positives", type=int, required=True)
    p_treg.add_argument("--total-suppressions", type=int, required=True)

    p_rcpt = sub.add_parser("emit-receipt", help="Emit a canonical SHA-256 DeliberationReceipt.")
    p_rcpt.add_argument("--receipt-id", default="rcpt-cli-001")
    p_rcpt.add_argument("--inputs", default="Code,State")
    p_rcpt.add_argument("--goal", default="Receipt")
    p_rcpt.add_argument("--inventory", default=None, help="Optional JSON/YAML inventory path")

    p_parity = sub.add_parser("parity-dump", help="Dump canonical JSON parity vectors for Rust.")
    p_parity.add_argument("--out", default=None, help="Optional output file path")

    args = parser.parse_args(argv)

    if args.command == "parity-dump":
        vectors = generate_parity_vectors()
        rendered = json.dumps(vectors, sort_keys=True, indent=2, ensure_ascii=True) + "\n"
        if args.out:
            Path(args.out).write_text(rendered, encoding="utf-8")
        else:
            sys.stdout.write(rendered)
        return 0

    if args.command == "resolve":
        if args.inventory:
            inv_res = load_inventory_file(args.inventory)
            if inv_res.is_refusal:
                sys.stdout.write(canonical_json(inv_res.to_dict()) + "\n")
                return 2
            operad = inv_res.value.operad
        else:
            operad = build_default_parity_operad()
        try:
            in_cols = _parse_colour_list(args.inputs)
            goal_res = Colour.parse(args.goal)
            if goal_res.is_refusal:
                sys.stdout.write(canonical_json(goal_res.to_dict()) + "\n")
                return 2
        except ValueError as exc:
            sys.stdout.write(canonical_json({"error": str(exc)}) + "\n")
            return 2

        res = OpResolver(operad).resolve(in_cols, goal_res.value, max_ops=args.max_ops)
        if res.is_refusal:
            sys.stdout.write(canonical_json(res.to_dict()) + "\n")
            return 1
        sys.stdout.write(
            canonical_json(
                {
                    "authority_effect": AUTHORITY_EFFECT_NONE,
                    "non_identity_ops": res.value.non_identity_ops,
                    "total_cost": res.value.total_cost,
                    "tree": res.value.tree.to_dict(),
                    "tree_sha256": res.value.tree_sha256,
                }
            )
            + "\n"
        )
        return 0

    if args.command == "verify-tree":
        operad = build_default_parity_operad()
        op = operad.get_op(args.op_id)
        if op is None:
            sys.stdout.write(canonical_json({"error": f"Unknown op_id {args.op_id!r}"}) + "\n")
            return 2
        tree = corolla(op)
        checked = validate_tree(tree)
        if checked.is_refusal:
            sys.stdout.write(canonical_json(checked.to_dict()) + "\n")
            return 1
        sys.stdout.write(
            canonical_json(
                {
                    "authority_effect": AUTHORITY_EFFECT_NONE,
                    "status": "VALID",
                    "tree_sha256": tree_digest(tree),
                }
            )
            + "\n"
        )
        return 0

    if args.command == "check-treg":
        fp_n = args.false_positives
        tot_n = args.total_suppressions
        if fp_n < 0 or tot_n < fp_n:
            sys.stdout.write(
                canonical_json({"error": "Requires 0 <= false_positives <= total_suppressions"}) + "\n"
            )
            return 2
        sup = TregSupervisor()
        last = None
        for _ in range(tot_n - fp_n):
            r = sup.record_step(args.op_id, True, True, learned_detector=True)
            if r.is_refusal:
                sys.stdout.write(canonical_json(r.to_dict()) + "\n")
                return 1
            last = r.value
        for idx in range(fp_n):
            fp_res = CheckedFalsePositive.create(
                target_operation=args.op_id,
                subject_sha256=sha256_canonical({"cli_fp": idx}),
                checker_id="cli_independent_checker",
                evidence_sha256=sha256_canonical({"cli_ev": idx}),
            )
            if fp_res.is_refusal:
                sys.stdout.write(canonical_json(fp_res.to_dict()) + "\n")
                return 1
            r = sup.record_step(
                args.op_id,
                True,
                False,
                false_positive=fp_res.value,
                learned_detector=True,
            )
            if r.is_refusal:
                sys.stdout.write(canonical_json(r.to_dict()) + "\n")
                return 1
            last = r.value
        emitted_rcpt = sup.receipt_for(args.op_id)
        sys.stdout.write(
            canonical_json(
                {
                    "authority_effect": AUTHORITY_EFFECT_NONE,
                    "authority_level": sup.authority_level(args.op_id).value,
                    "downgraded": sup.is_downgraded(args.op_id),
                    "false_positive_count": fp_n,
                    "receipt_hash": emitted_rcpt.receipt_hash if emitted_rcpt else None,
                    "sample_count": tot_n,
                    "toxicity": format_fraction(Fraction(fp_n, tot_n)) if tot_n > 0 else "0/1",
                }
            )
            + "\n"
        )
        return 0

    if args.command == "emit-receipt":
        if args.inventory:
            inv_res = load_inventory_file(args.inventory)
            if inv_res.is_refusal:
                sys.stdout.write(canonical_json(inv_res.to_dict()) + "\n")
                return 2
            operad = inv_res.value.operad
        else:
            operad = build_default_parity_operad()
        in_cols = _parse_colour_list(args.inputs)
        goal_res = Colour.parse(args.goal)
        if goal_res.is_refusal:
            sys.stdout.write(canonical_json(goal_res.to_dict()) + "\n")
            return 2
        inv_digest = operad.inventory_digest()
        res = OpResolver(operad).resolve(in_cols, goal_res.value)
        if res.is_refusal:
            rcpt_res = DeliberationReceipt.create(
                receipt_id=args.receipt_id,
                op_ids=[],
                input_colours=in_cols,
                output_colour=goal_res.value,
                input_digest=sha256_canonical([c.value for c in in_cols]),
                inventory_digest=inv_digest,
                tree_digest=sha256_canonical({"empty": True}),
                outcome="REFUSED",
                refusal_code=res.code,
                terms=Terms(holds_on=("closed_c10", "fail_closed")),
            )
        else:
            rcpt_res = DeliberationReceipt.create(
                receipt_id=args.receipt_id,
                op_ids=[op.op_id for op in collect_ops(res.value.tree)],
                input_colours=in_cols,
                output_colour=goal_res.value,
                input_digest=sha256_canonical([c.value for c in in_cols]),
                inventory_digest=inv_digest,
                tree_digest=res.value.tree_sha256,
                outcome="OK",
                refusal_code=None,
                terms=Terms(holds_on=("closed_c10", "planar_order")),
            )
        if rcpt_res.is_refusal:
            sys.stdout.write(canonical_json(rcpt_res.to_dict()) + "\n")
            return 1
        sys.stdout.write(canonical_json(rcpt_res.value.to_dict()) + "\n")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
