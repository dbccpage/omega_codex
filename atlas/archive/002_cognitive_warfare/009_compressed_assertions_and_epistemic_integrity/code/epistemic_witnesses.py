"""Exhaustive finite epistemic witnesses over small carriers and witnessed_decisions links.

Checks:
1. All binary report-target pairs on carriers of size n = 1..4:
   - 340 pairs, 620 occupied fibers, 1360 sound acceptor comparisons, 1360 transform triples.
2. Eight finite structural witness groups spanning warrant, postprocessing,
   empty compatible families, deceptive non-identifiability, bullshit indifference,
   true-premise manipulation, situated feedback loops, and institutional ancestry.
3. Cross-check against `witnessed_decisions.core.query_sufficient` and `sufficient`.

Standard library + local `witnessed_decisions` only.
"""
from __future__ import annotations

import itertools
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from witnessed_decisions.core import query_sufficient, sufficient


def binary_maps(n: int) -> list[tuple[int, ...]]:
    return list(itertools.product((0, 1), repeat=n))


def status(values: list[int]) -> str:
    if not values:
        return "inconsistent_or_out_of_model"
    vals = set(values)
    return "supported" if vals == {1} else "refuted" if vals == {0} else "unresolved"


def _generic_factors(rep_seq: tuple[object, ...] | list[object], tgt_seq: tuple[object, ...] | list[object]) -> bool:
    seen: dict[object, object] = {}
    for rv, tv in zip(rep_seq, tgt_seq):
        if rv in seen and seen[rv] != tv:
            return False
        seen[rv] = tv
    return True


def fiber_warrant_holds(r: tuple[int, ...], q: tuple[int, ...], K: tuple[int, ...]) -> bool:
    seen: dict[int, int] = {}
    for h in K:
        val_r = r[h]
        val_q = q[h]
        if val_r in seen and seen[val_r] != val_q:
            return False
        seen[val_r] = val_q
    return True


def greatest_sound_acceptor(
    r: tuple[int, ...], q: tuple[int, ...], K: tuple[int, ...]
) -> dict[int, tuple[bool, bool]]:
    """Return {output_symbol: (supports_true, supports_false)} over occupied fibers."""
    out: dict[int, tuple[bool, bool]] = {}
    for sym in sorted({r[h] for h in K}):
        vals = {q[h] for h in K if r[h] == sym}
        out[sym] = (vals == {1}, vals == {0})
    return out


def exhaustive_carrier_checks() -> dict[str, int]:
    """Run exhaustive finite checks matching `finite_epistemic_witnesses.py`."""
    counts = {
        "binary_report_target_pairs": 0,
        "occupied_fiber_verdicts": 0,
        "sound_acceptor_comparisons": 0,
        "report_target_transform_triples": 0,
    }
    for n in range(1, 5):
        K = tuple(range(n))
        maps = binary_maps(n)
        for r in maps:
            r_dict = {str(i): r[i] for i in K}
            for q in maps:
                q_dict = {str(i): q[i] for i in K}
                counts["binary_report_target_pairs"] += 1
                warrant = fiber_warrant_holds(r, q, K)
                assert warrant == query_sufficient(r_dict, q_dict)

                # Existence of a Bool->Bool decoder matches fiber warrant on occupied fibers
                decoders = [
                    g for g in binary_maps(2) if all(g[r[h]] == q[h] for h in K)
                ]
                assert bool(decoders) == warrant

                # Occupied fiber verdict checks
                acc = greatest_sound_acceptor(r, q, K)
                for sym, (st, sf) in acc.items():
                    counts["occupied_fiber_verdicts"] += 1
                    assert not (st and sf)
                    fib = [q[h] for h in K if r[h] == sym]
                    assert (status(fib) == "supported") == st
                    assert (status(fib) == "refuted") == sf
                    assert st == all(v == 1 for v in fib)
                    assert sf == all(v == 0 for v in fib)

                # Every sound Bool->Bool acceptor cannot exceed greatest_sound_acceptor
                for accept_map in binary_maps(2):
                    counts["sound_acceptor_comparisons"] += 1
                    sound_for_true = all(
                        (q[h] == 1) for h in K if accept_map[r[h]] == 1
                    )
                    if sound_for_true:
                        for h in K:
                            if accept_map[r[h]] == 1:
                                assert acc[r[h]][0] is True

                # Repeating the same report does not refine its equality kernel
                assert _generic_factors(tuple((val, val, val) for val in r), q) == warrant

                # Postprocessing transforms k: {0,1} -> {0,1}
                for k_map in binary_maps(2):
                    counts["report_target_transform_triples"] += 1
                    kr = tuple(k_map[r[h]] for h in K)
                    if fiber_warrant_holds(kr, q, K):
                        assert warrant
    return counts


def finite_witness_suite() -> dict[str, dict[str, object]]:
    """Construct the 8 explicit structural witness groups."""
    # 1. Warrant & split fiber
    actions = {"h0": ["allow"], "h1": ["block"]}
    assert not sufficient({"h0": "same", "h1": "same"}, actions)

    # 2. Postprocessing impossibility (t = k o r cannot mend a split fiber)
    w_post = {
        "r": [0, 0, 1],
        "q": [0, 1, 1],
        "k": [0, 1],
        "kr": [0, 0, 1],
        "split_pair": [0, 1],
        "warrant_r": fiber_warrant_holds((0, 0, 1), (0, 1, 1), (0, 1, 2)),
        "warrant_kr": fiber_warrant_holds((0, 0, 1), (0, 1, 1), (0, 1, 2)),
    }
    assert w_post["warrant_r"] is False and w_post["warrant_kr"] is False

    # 3. Greatest sound acceptor vs pointwise truth + 4-valued status & empty compatible family K = ()
    status_table = {
        "empty": status([]),
        "mixed": status([0, 1]),
        "all_true": status([1, 1]),
        "all_false": status([0, 0]),
    }
    assert status_table == {
        "empty": "inconsistent_or_out_of_model",
        "mixed": "unresolved",
        "all_true": "supported",
        "all_false": "refuted",
    }
    w_acc = {
        "r": [0, 0, 1],
        "q": [1, 0, 1],
        "pointwise_true_state": 0,
        "sound_accept_symbol_0": greatest_sound_acceptor((0, 0, 1), (1, 0, 1), (0, 1, 2))[0],
        "empty_family_supported": False,
        "status_table": status_table,
    }
    assert w_acc["sound_accept_symbol_0"] == (False, False)

    # 4. Deceptive 6-history non-identifiability (strategic_flip vs encoding_fault & acceptance blindness)
    histories6 = [
        {"reference": 1, "accepted": 1, "emission": 1, "mechanism": "faithful"},
        {"reference": 0, "accepted": 1, "emission": 1, "mechanism": "source_error"},
        {"reference": 0, "accepted": 0, "emission": 1, "mechanism": "strategic_flip"},
        {"reference": 0, "accepted": None, "emission": 1, "mechanism": "unchecked_constant"},
        {"reference": 1, "accepted": None, "emission": 1, "mechanism": "unchecked_constant"},
        {"reference": 0, "accepted": 0, "emission": 1, "mechanism": "encoding_fault"},
    ]
    public6 = tuple(h["emission"] for h in histories6)
    deceptive6 = tuple(int(h["mechanism"] == "strategic_flip") for h in histories6)
    with_acceptance6 = tuple((h["emission"], h["accepted"]) for h in histories6)
    with_mechanism6 = tuple((h["emission"], h["accepted"], h["mechanism"]) for h in histories6)
    assert not _generic_factors(public6, deceptive6)
    assert not _generic_factors(with_acceptance6, deceptive6)
    assert _generic_factors(with_mechanism6, deceptive6)

    target6 = (1, 0, 1, 0, 1, 0)
    priv6 = target6
    rep6_strategic = tuple(1 - b for b in target6)
    rep6_fault = tuple(1 - b for b in target6)
    assert rep6_strategic == rep6_fault
    w_dec = {
        "histories": 6,
        "identical_reports": rep6_strategic == rep6_fault,
        "identical_private_records": priv6 == target6,
        "distinguishable_without_process": False,
        "distinguishable_with_process_witness": True,
        "acceptance_separates_strategy_from_fault": _generic_factors(with_acceptance6, deceptive6),
        "six_history_table": histories6,
    }

    # 5. Bullshit indifferent constant matching pointwise at h0 yet unwarranted globally
    rep_const = (1, 1)
    q_pair = (1, 0)
    w_bs = {
        "pointwise_match_at_h0": rep_const[0] == q_pair[0],
        "global_warrant": fiber_warrant_holds(rep_const, q_pair, (0, 1)),
    }
    assert w_bs["pointwise_match_at_h0"] is True and w_bs["global_warrant"] is False

    # 6. Manipulation via true local statements, task/question change, and partial vs suite checks
    state = {"metric_a": 8, "metric_b": 3}
    source_grid = list(itertools.product((0, 1), repeat=2))
    grid_report = tuple(x for x, _y in source_grid)
    task_change_x_warranted = fiber_warrant_holds(grid_report, tuple(x for x, _y in source_grid), (0, 1, 2, 3))
    task_change_xor_warranted = fiber_warrant_holds(grid_report, tuple(x ^ y for x, y in source_grid), (0, 1, 2, 3))
    partial_check_warrants_suite = fiber_warrant_holds((1, 1), (1, 0), (0, 1))
    assert task_change_x_warranted and not task_change_xor_warranted
    assert not partial_check_warrants_suite
    w_manip = {
        "local_stmt_a_true": state["metric_a"] >= 8,
        "local_stmt_b_true": state["metric_b"] >= 3,
        "cutoff_low_pass": state["metric_a"] >= 8,
        "cutoff_joint_pass": state["metric_a"] >= 8 and state["metric_b"] >= 5,
        "task_change_x_warranted": task_change_x_warranted,
        "task_change_xor_warranted": task_change_xor_warranted,
        "partial_check_true": True,
        "partial_check_warrants_suite": partial_check_warrants_suite,
    }
    assert w_manip["local_stmt_a_true"] and not w_manip["cutoff_joint_pass"]

    # 7. Situated transition, swap future-readout separation, and proxy pursuit trap
    pair_a, pair_b = (0, 0), (0, 1)
    observe_first = lambda s: s[0]
    swap_pair = lambda s: (s[1], s[0])
    assert observe_first(pair_a) == observe_first(pair_b)
    assert observe_first(swap_pair(pair_a)) != observe_first(swap_pair(pair_b))
    w_sit = {
        "proxy_steps": [2, 4, 6],
        "objective_net": [-1, -2, -3],
        "current_readout_collapses_ab": observe_first(pair_a) == observe_first(pair_b),
        "post_swap_separates_ab": observe_first(swap_pair(pair_a)) != observe_first(swap_pair(pair_b)),
    }
    assert w_sit["proxy_steps"][-1] > 0 and w_sit["objective_net"][-1] < 0

    # 8. Institutional shared ancestry & coordinated false agreement
    rep_single = (0, 1, 0)
    rep_dup3 = tuple((v, v, v) for v in rep_single)
    local_records = [(0, 0, 0), (0, 0, 0)]
    independent_references = [0, 1]
    assert all(len(set(row)) == 1 for row in local_records)
    assert not _generic_factors(local_records, independent_references)
    w_inst = {
        "single_kernel_pair_equal": rep_single[0] == rep_single[2],
        "dup3_kernel_pair_equal": rep_dup3[0] == rep_dup3[2],
        "coordinated_disagreements": 0,
        "coordinated_all_wrong": True,
        "local_records": [list(row) for row in local_records],
        "independent_references": independent_references,
        "locally_unanimous": True,
        "reference_warranted": _generic_factors(local_records, independent_references),
    }
    assert w_inst["single_kernel_pair_equal"] == w_inst["dup3_kernel_pair_equal"]

    return {
        "warrant_and_split_fiber": {"sufficient": False, "witness": ["h0", "h1"]},
        "postprocessing_impossibility": w_post,
        "acceptor_boundary_and_empty_family": w_acc,
        "deceptive_emission_nonidentifiability": w_dec,
        "bullshit_process_indifference": w_bs,
        "manipulation_with_true_statements": w_manip,
        "situated_transition_and_proxy_trap": w_sit,
        "institutional_ancestry_agreement_and_burden": w_inst,
    }


def run_all_witnesses() -> dict[str, object]:
    counts = exhaustive_carrier_checks()
    witnesses = finite_witness_suite()
    return {
        "schema": "epistemic-witnesses/1",
        "counts": counts,
        "witness_count": len(witnesses),
        "witnesses": witnesses,
        "limits": [
            "Exhaustive enumeration covers binary maps on carriers of size 1..4 only.",
            "Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run_all_witnesses(), indent=2, sort_keys=True))
