"""Multi-observer institution, ancestry, agreement, and challenge-suppression checks (Paper 011).

Companion simulation to sealed Paper 002 (sections 6.2-6.5) and integration
with `witnessed_decisions.institution` + `witnessed_decisions.institution_checker`.

Covers:
1. Shared ancestry vs. independent witnesses (provenance deduplication).
2. Coordinated false agreement (`0 internal inconsistency != truth`) across
   probe budgets `0, 1, 2`.
3. Composed locally sound pipeline stages losing a global query across a
   partial correspondence span.
4. Asymmetric review burdens & dissent suppression vs. challenge-retaining
   council governance across both secular committee and canonical-tradition
   templates symmetrically.
5. Exact `witnessed_decisions.institution` baseline verification (`121` states).

Standard library + local `witnessed_decisions` only.
"""
from __future__ import annotations

import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from witnessed_decisions.institution import evaluate, reserve_request
from witnessed_decisions.institution_checker import check as check_institution


def effective_independent_witnesses(reports: list[dict[str, object]]) -> dict[str, object]:
    """Deduplicate reports by lineage root; test distinguishability kernel."""
    distinct_roots: dict[str, list[object]] = {}
    for r in reports:
        root = str(r["lineage_root"])
        distinct_roots.setdefault(root, []).append(r["value"])
    return {
        "raw_voice_count": len(reports),
        "effective_lineage_count": len(distinct_roots),
        "roots": sorted(distinct_roots),
    }


def run_ancestry_and_collusion_checks() -> dict[str, object]:
    # 1. Shared ancestry vs independent witnesses
    cloned = [{"observer": f"c{i}", "lineage_root": "anc_A", "value": 1} for i in range(5)]
    independent = [
        {"observer": f"ind{i}", "lineage_root": f"anc_{i}", "value": (1 if i < 2 else 0)}
        for i in range(3)
    ]
    cloned_res = effective_independent_witnesses(cloned)
    indep_res = effective_independent_witnesses(independent)

    # 2. Coordinated false agreement across external probe budgets 0, 1, 2
    true_target = True
    colluding_emit = False
    consensus_rows = []
    for template in ("secular_committee", "canonical_tradition"):
        for probe_budget in (0, 1, 2):
            internal_disagreements = 0  # unanimous false consensus across 4 members
            if probe_budget == 0:
                audit_decision = "false_consensus_undetected"
                wrong = True
            else:
                audit_decision = "false_consensus_broken_by_probe"
                wrong = False
            consensus_rows.append({
                "institution_template": template,
                "probe_budget": probe_budget,
                "raw_members": 4,
                "internal_disagreements": internal_disagreements,
                "true_target": true_target,
                "member_emission": colluding_emit,
                "audit_decision": audit_decision,
                "final_wrong": wrong,
            })

    return {
        "cloned_ensemble": cloned_res,
        "independent_ensemble": indep_res,
        "coordinated_false_agreement": consensus_rows,
    }


def run_composed_correspondence_loss() -> dict[str, object]:
    """2-stage pipeline where each local stage is sound on its own output, yet composition drops global bit."""
    states = (0, 1, 2, 3)
    stage_a = {0: 0, 1: 1, 2: 0, 3: 1}  # loses global high bit (>1)
    stage_b = {0: "even", 1: "odd"}     # injective on stage_a outputs
    global_target = {0: False, 1: False, 2: True, 3: True}
    high_bit_obs = {0: 0, 1: 0, 2: 1, 3: 1}

    stage_a_local_sound = all(stage_a[s] == (s % 2) for s in states)
    stage_b_local_sound = len({stage_b[k] for k in (0, 1)}) == 2
    composed = {s: stage_b[stage_a[s]] for s in states}
    global_collision = composed[0] == composed[2] and global_target[0] != global_target[2]
    joint_stage = {s: [stage_b[stage_a[s]], high_bit_obs[s]] for s in states}
    joint_recovers = all(
        (joint_stage[s1] != joint_stage[s2] or global_target[s1] == global_target[s2])
        for s1 in states
        for s2 in states
    )
    return {
        "stage_a_locally_valid": stage_a_local_sound,
        "stage_b_locally_valid": stage_b_local_sound,
        "composed_map": {str(k): v for k, v in composed.items()},
        "global_collision_pair": [0, 2],
        "global_collision_present": global_collision,
        "joint_map": {str(k): v for k, v in joint_stage.items()},
        "joint_refinement_recovers_global": joint_recovers,
    }


def run_asymmetric_burden_and_dissent_retention() -> dict[str, object]:
    """Compare symmetric vs asymmetric review burdens and dissent retention (Paper 002 §6.2 companion)."""
    evidence_levels = [1, 2, 3, 4, 5, 6]
    results = []
    for template in ("secular_board", "ritual_or_religious_hierarchy"):
        for regime, inc_thr, chal_thr, retain in (
            ("council_symmetric_retained", 2, 2, True),
            ("asymmetric_burden_retained_log", 2, 5, True),
            ("asymmetric_burden_suppressed_dissent", 2, 5, False),
        ):
            admitted_challenges = []
            blocked_valid_challenges = []
            reopen_preserved = []
            for e in evidence_levels:
                inc_ok = e >= inc_thr
                chal_ok = e >= chal_thr
                if inc_ok and not chal_ok:
                    blocked_valid_challenges.append(e)
                if chal_ok:
                    admitted_challenges.append(e)
                if retain and inc_ok:
                    reopen_preserved.append(e)
            results.append({
                "template": template,
                "regime": regime,
                "incumbent_threshold": inc_thr,
                "challenger_threshold": chal_thr,
                "retain_dissent": retain,
                "admitted_challenges": admitted_challenges,
                "blocked_valid_challenges": blocked_valid_challenges,
                "reopen_preserved": reopen_preserved,
            })

    # Verify baseline `witnessed_decisions.institution` still behaves identically
    req = reserve_request()
    rec = evaluate(req)
    assert check_institution(req, rec) is True
    assert rec["result"]["verdict"] == "underdetermined"
    assert rec["result"]["counts"] == {"true": 101, "false": 20}

    return {
        "regimes": results,
        "institution_reserve_baseline": {
            "verdict": rec["result"]["verdict"],
            "counts": rec["result"]["counts"],
            "authorization": rec["result"]["authorization"],
            "checker_passed": True,
        },
    }


def run_institutional_correction_suite() -> dict[str, object]:
    anc = run_ancestry_and_collusion_checks()
    comp = run_composed_correspondence_loss()
    burd = run_asymmetric_burden_and_dissent_retention()

    assert anc["cloned_ensemble"]["effective_lineage_count"] == 1
    assert anc["independent_ensemble"]["effective_lineage_count"] == 3
    assert comp["global_collision_present"] is True
    assert comp["joint_refinement_recovers_global"] is True
    for r in burd["regimes"]:
        if r["regime"] == "council_symmetric_retained":
            assert r["blocked_valid_challenges"] == []
            assert r["reopen_preserved"] == [2, 3, 4, 5, 6]
        elif r["regime"] == "asymmetric_burden_suppressed_dissent":
            assert r["blocked_valid_challenges"] == [2, 3, 4]
            assert r["reopen_preserved"] == []

    return {
        "schema": "institutional-correction-check/1",
        "ancestry_and_collusion": anc,
        "composed_correspondence_loss": comp,
        "burden_and_dissent_retention": burd,
        "limits": [
            "Finite structural institutional models; companion to Paper 002 sections 6.2-6.5 without claiming sociological laws.",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run_institutional_correction_suite(), indent=2, sort_keys=True))
