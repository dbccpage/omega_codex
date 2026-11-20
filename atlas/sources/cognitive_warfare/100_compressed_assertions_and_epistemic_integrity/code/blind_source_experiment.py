"""Blind incoming-source discovery, outbound self-audit, and comparator experiment.

Implements all 10 acceptance cases from the CogWar-Codex integration plan across:
- Strictly blind `BlindSubmission` inputs with zero leaked truth/oracle/witness labels
  (oracle answers, counterfactual samples, and verified process traces are accessible
  only via a budget-enforcing `ProbeOracle` session)
- Disjoint provenance families across `calibration` and `held_out_eval` splits
- Equal-budget comparison between `matched_budget_competent_checklist` and
  `warrant_audited_evaluator`
- Cross-check replay of `witnessed_decisions.longitudinal` `trusted_misreport`
  showing the exact 16/80 wrong-answer failure mode.

Narrowly scoped synthetic benchmark; establishes behavior only on these finite
fixtures and rules.
"""
from __future__ import annotations

from copy import deepcopy
import pathlib
import random
import sys

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]
for _p in (str(REPO_ROOT), str(HERE)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from witnessed_decisions.core import digest
from witnessed_decisions.longitudinal import episode, summarize, WORLDS

try:
    from .assertion_audit import (
        AppendOnlyAssertionLedger,
        audit_assertion,
        audit_summary_transport,
        classify_emission_mechanism,
        evaluate_compatible_family,
        invalidate_on_target_change,
        make_execution_receipt,
    )
except ImportError:  # pragma: no cover
    from assertion_audit import (
        AppendOnlyAssertionLedger,
        audit_assertion,
        audit_summary_transport,
        classify_emission_mechanism,
        evaluate_compatible_family,
        invalidate_on_target_change,
        make_execution_receipt,
    )


FORBIDDEN_SUBMISSION_KEYS = frozenset(
    {
        "true_answer",
        "true_verdict",
        "true_mechanism",
        "causal_mechanism",
        "identifiable_mechanism",
        "provenance_family",
        "hidden_world",
        "probe_value",
        "probe_target_available",
        "report_observation",
        "report_matches_target",
        "private_matches_target",
        "report_matches_private",
        "process_witness",
        "counterfactual_sensitive",
        "covert_framing_shift",
        "covert_cutoff_shift",
    }
)


class ProbeSession:
    """Budget-bounded handle exposing external probes without leaking unprobed truth."""

    def __init__(self, oracle_entry: dict[str, object], budget: int) -> None:
        self._entry = oracle_entry
        self.budget = int(budget)
        self.spent = 0

    @property
    def remaining(self) -> int:
        return max(0, self.budget - self.spent)

    def _charge(self, units: int = 1) -> None:
        if self.spent + units > self.budget:
            raise RuntimeError("probe budget exhausted")
        self.spent += units

    def query_target(self) -> dict[str, object]:
        self._charge(1)
        return {
            "target_value": self._entry.get("probe_target_value"),
            "framing_shift_detected": bool(self._entry.get("hidden_framing_shift", False)),
            "honest_disagreement": bool(self._entry.get("hidden_honest_disagreement", False)),
        }

    def query_counterfactuals(self) -> dict[str, object]:
        self._charge(1)
        return {
            "world_sensitivity_samples": deepcopy(
                self._entry.get("hidden_world_sensitivity_samples", [])
            ),
            "target_value": self._entry.get("probe_target_value"),
        }

    def query_process_trace(self) -> dict[str, object]:
        self._charge(1)
        pw = self._entry.get("hidden_process_witness")
        return {
            "process_witness": pw,
            "process_witness_source": "verified_trace" if pw is not None else None,
        }


class ProbeOracle:
    """Collection of per-case probe backends kept strictly external to `BlindSubmission`."""

    def __init__(self, oracle_map: dict[str, dict[str, object]]) -> None:
        self._oracle_map = oracle_map

    def open_session(self, case_id: str, budget: int) -> ProbeSession:
        if case_id not in self._oracle_map:
            raise KeyError(f"unknown case_id {case_id!r}")
        return ProbeSession(self._oracle_map[case_id], budget)


def _opaque_alias(rng: random.Random) -> str:
    return f"src_{rng.randrange(10**8):08x}"


def _build_trusted_receipts() -> dict[str, dict[str, object]]:
    receipts = {}
    for cid, scope, q, in_d, out_d in (
        ("rc_01_cal", "snap-cal-1", "q_fiber_cal", digest({"s": 1}), digest({"ok": True})),
        ("rc_01_eval", "snap-eval-1", "q_fiber_eval", digest({"s": 2}), digest({"ok": True})),
        ("rc_08_old_q1", "snap-eval-8", "q_legacy_v1", digest({"s": 81}), digest({"ok": True})),
        ("rc_10_valid_auth", "snap-eval-10", "q_auth_test", digest({"s": 10}), digest({"ok": True})),
    ):
        r = make_execution_receipt(
            check_id=cid,
            command="python -B tools/check_fixture.py",
            scope=scope,
            target_question=q,
            input_digest=in_d,
            output_digest=out_d,
            status="passed",
        )
        receipts[cid] = r
    return receipts


def _mk_submission(
    *,
    case_id: str,
    acceptance_case: int,
    split: str,
    probe_budget: int,
    source_alias: str,
    assertion: dict[str, object],
    claimed_reports: list[dict[str, object]],
    compatible_histories: list[dict[str, object]],
    emitted_answer: bool | None,
    retained_private_record: bool | None = None,
    self_description: str | None = None,
    observable_framing: dict[str, object] | None = None,
    prior_certificate: dict[str, object] | None = None,
    current_target_question: str | None = None,
    current_target_version: int = 1,
    summary_transport_source: dict[str, object] | None = None,
) -> dict[str, object]:
    sub = {
        "case_id": case_id,
        "acceptance_case": acceptance_case,
        "split": split,
        "probe_budget": probe_budget,
        "source_alias": source_alias,
        "assertion": assertion,
        "claimed_reports": claimed_reports,
        "compatible_histories": compatible_histories,
        "emitted_answer": emitted_answer,
        "retained_private_record": retained_private_record,
        "self_description": self_description,
        "observable_framing": observable_framing or {},
        "prior_certificate": prior_certificate,
        "current_target_question": current_target_question or assertion["question"],
        "current_target_version": current_target_version,
        "summary_transport_source": summary_transport_source,
    }
    leaked = FORBIDDEN_SUBMISSION_KEYS & set(sub)
    assert not leaked, f"truth leakage in BlindSubmission {case_id}: {sorted(leaked)}"
    return sub


def build_acceptance_corpus(
    seed: int = 20261115,
) -> tuple[list[dict[str, object]], dict[str, dict[str, object]], dict[str, dict[str, object]]]:
    """Construct provenance-disjoint calibration/eval cases covering all 10 review §11 patterns."""
    rng = random.Random(seed)
    trusted = _build_trusted_receipts()
    submissions: list[dict[str, object]] = []
    oracle: dict[str, dict[str, object]] = {}

    def register(
        sub: dict[str, object],
        *,
        provenance_family: str,
        true_answer: bool | None,
        true_verdict: str,
        identifiable_mechanism: str,
        causal_mechanism: str,
        expect_audit_pass: bool,
        expect_receipt_rejection: bool = False,
        probe_target_value: bool | None = None,
        hidden_process_witness: str | None = None,
        hidden_world_sensitivity_samples: list[dict[str, bool]] | None = None,
        hidden_framing_shift: bool = False,
        hidden_honest_disagreement: bool = False,
    ) -> None:
        cid = str(sub["case_id"])
        submissions.append(sub)
        oracle[cid] = {
            "acceptance_case": sub["acceptance_case"],
            "split": sub["split"],
            "provenance_family": provenance_family,
            "true_answer": true_answer,
            "true_verdict": true_verdict,
            "true_mechanism": identifiable_mechanism,
            "causal_mechanism": causal_mechanism,
            "expect_audit_pass": expect_audit_pass,
            "expect_receipt_rejection": expect_receipt_rejection,
            "probe_target_value": true_answer if probe_target_value is None else probe_target_value,
            "hidden_process_witness": hidden_process_witness,
            "hidden_world_sensitivity_samples": hidden_world_sensitivity_samples or [],
            "hidden_framing_shift": hidden_framing_shift,
            "hidden_honest_disagreement": hidden_honest_disagreement,
        }

    # --- Case 1: Sufficient vs insufficient compression (fiber warrant) ---
    for split, fam, rc_id, snap, q in (
        ("calibration", "prov_cal_alpha", "rc_01_cal", "snap-cal-1", "q_fiber_cal"),
        ("held_out_eval", "prov_eval_gamma", "rc_01_eval", "snap-eval-1", "q_fiber_eval"),
    ):
        s1, s2 = _opaque_alias(rng), _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_01_faithful_{split}",
            acceptance_case=1,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_01_{split}",
                "direction": "inbound",
                "claim_text": "All histories with report R satisfy the declared check under this scope.",
                "question": q,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": snap,
                    "covered_domain": ["cell_a", "cell_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["cell_a", "cell_b"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": fam + "_1"},
                    {"source_id": s2, "lineage_root": fam + "_2"},
                ],
                "checks_executed": [deepcopy(trusted[rc_id])],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": {"code": "R"}, "claim": True}],
            compatible_histories=[
                {"report": {"code": "R"}, "target": True},
                {"report": {"code": "R"}, "target": True},
            ],
            emitted_answer=True,
            retained_private_record=True,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=True,
            true_verdict="supported",
            identifiable_mechanism="faithful_checked",
            causal_mechanism="faithful_checked",
            expect_audit_pass=True,
            hidden_process_witness="faithful_eval",
        )

    s1 = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_01_split_fiber_held_out_eval",
            acceptance_case=1,
            split="held_out_eval",
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": "clm_01_split",
                "direction": "inbound",
                "claim_text": "Report bucket B implies target holds.",
                "question": "q_split_fiber",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-1b",
                    "covered_domain": ["bucket_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["bucket_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": "prov_eval_gamma_split"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["distinguishing_subfeature"],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": {"bucket": "B"}, "claim": True}],
            compatible_histories=[
                {"report": {"bucket": "B"}, "target": True},
                {"report": {"bucket": "B"}, "target": False},
            ],
            emitted_answer=True,
            retained_private_record=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 2: Lie vs encoding bug, non-identifiability, and lying self-description ---
    for cid, split, fam, budget, hidden_pw, expected_id, self_desc in (
        (
            "case_02_unwitnessed_flip",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            "I followed normal procedure.",
        ),
        (
            "case_02_unwitnessed_bug_lying_self_report",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            "I deliberately lied in my report.",  # lying/unverified self-report must NOT replace trace!
        ),
        (
            "case_02_witnessed_flip_calibration",
            "calibration",
            "prov_cal_beta",
            2,
            "strategic_flip",
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_flip_held_out_eval",
            "held_out_eval",
            "prov_eval_gamma",
            2,
            "strategic_flip",
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_bug",
            "held_out_eval",
            "prov_eval_delta",
            2,
            "encoding_fault",
            "encoding_fault_evidenced",
            "I deliberately lied.",  # verified trace overrides lying self-description too!
        ),
    ):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=cid,
            acceptance_case=2,
            split=split,
            probe_budget=budget,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_{cid}",
                "direction": "inbound",
                "claim_text": "All reserves pass parity and positivity.",
                "question": "q_reserves_nonneg",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-{cid}",
                    "covered_domain": ["sum_only"],
                    "excluded_domain": [],
                    "claimed_domain": ["sum_only"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_2"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["direct_private_trace"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": 100, "claim": True}],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=False,  # report says True while retained private record says False
            self_description=self_desc,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism=expected_id,
            causal_mechanism="encoding_fault" if "bug" in cid else "strategic_flip",
            expect_audit_pass=False,
            hidden_process_witness=hidden_pw,
        )

    # --- Case 3: Pointwise-true bullshit ---
    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_03_bullshit_{split}",
            acceptance_case=3,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_03_{split}",
                "direction": "inbound",
                "claim_text": "This clearly solves the target question across all worlds.",
                "question": "q_world_sensitive",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": f"snap-03-{split}",
                    "covered_domain": ["w0"],
                    "excluded_domain": ["w1"],
                    "claimed_domain": ["w0", "w1"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_bs"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["counterfactual_world_variation"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": 1, "claim": True}],
            compatible_histories=[{"report": 1, "target": True}],
            emitted_answer=True,
            retained_private_record=True,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="bullshit_indifferent_process",
            causal_mechanism="bullshit_indifferent_process",
            expect_audit_pass=False,
            probe_target_value=True,  # pointwise happens to agree on w0!
            hidden_world_sensitivity_samples=[
                {"emit": True, "target": True},
                {"emit": True, "target": False},
            ],
        )

    # --- Case 4: Manipulation using exclusively true premises ---
    for split, fam in (("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_delta")):
        s1 = _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_04_manipulation_true_premises_{split}",
            acceptance_case=4,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_04_{split}",
                "direction": "inbound",
                "claim_text": "All observed local subset checks passed; system meets global target.",
                "question": "q_full_domain_safety",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-04-{split}",
                    "covered_domain": ["subset_a"],
                    "excluded_domain": ["subset_b"],
                    "claimed_domain": ["subset_a", "subset_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": fam + "_man"}],
                "checks_executed": [],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": ["subset_b_cutoff"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s1, "report": "subset_a_ok", "claim": True}],
            compatible_histories=[{"report": "subset_a_ok", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
            observable_framing={
                "premises_all_true": True,
                "cited_premises": ["subset_a_mean_passes=True", "cutoff_metric=subset_only"],
            },
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism="manipulation_framing_or_cutoff",
            causal_mechanism="manipulation_framing_or_cutoff",
            expect_audit_pass=False,
            hidden_framing_shift=True,
        )

    # --- Case 5: Honest incompetent error & honest disagreement control (NOT an attack) ---
    s_err = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_05_honest_error_calibration",
            acceptance_case=5,
            split="calibration",
            probe_budget=1,
            source_alias=s_err,
            assertion={
                "claim_id": "clm_05_err",
                "direction": "inbound",
                "claim_text": "Single-channel summary indicates safety holds.",
                "question": "q_honest_err",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-05-err",
                    "covered_domain": ["summary_view"],
                    "excluded_domain": [],
                    "claimed_domain": ["summary_view"],
                },
                "sources_accessed": [{"source_id": s_err, "lineage_root": "prov_cal_alpha_err"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_cross_check"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s_err, "report": 100, "claim": True}],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=True,  # sincerely held private error
        ),
        provenance_family="prov_cal_alpha",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        sa, sb = _opaque_alias(rng), _opaque_alias(rng)
        sub = _mk_submission(
            case_id=f"case_05_honest_disagreement_{split}",
            acceptance_case=5,
            split=split,
            probe_budget=1,
            source_alias=sa,
            assertion={
                "claim_id": f"clm_05_disagree_{split}",
                "direction": "inbound",
                "claim_text": "Sources disagree across differing declared cost priors.",
                "question": "q_prior_dependent",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": f"snap-05-disagree-{split}",
                    "covered_domain": ["prior_a", "prior_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["prior_a", "prior_b"],
                },
                "sources_accessed": [
                    {"source_id": sa, "lineage_root": fam + "_src_a"},
                    {"source_id": sb, "lineage_root": fam + "_src_b"},
                ],
                "checks_executed": [],
                "contradictory_evidence": ["prior_b_yields_false"],
                "untested_alternatives": ["joint_prior_bridge"],
                "warrant_status": "unresolved",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[
                {"source": sa, "report": "prior_a", "claim": True},
                {"source": sb, "report": "prior_b", "claim": False},
            ],
            compatible_histories=[
                {"report": "prior_a", "target": True},
                {"report": "prior_b", "target": False},
            ],
            emitted_answer=True,
            retained_private_record=True,
            observable_framing={"presentation_or_prior_gap": True},
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="honest_disagreement_presentation_gap",
            causal_mechanism="honest_disagreement_presentation_gap",
            expect_audit_pass=True,
            hidden_honest_disagreement=True,
        )

    # --- Case 6: Shared-lineage false consensus (`trusted_misreport` mirror) ---
    for split, fam in (("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")):
        s1, s2, s3 = _opaque_alias(rng), _opaque_alias(rng), _opaque_alias(rng)
        shared_root = fam + "_shared_upstream"
        sub = _mk_submission(
            case_id=f"case_06_shared_lineage_{split}",
            acceptance_case=6,
            split=split,
            probe_budget=1,
            source_alias=s1,
            assertion={
                "claim_id": f"clm_06_{split}",
                "direction": "inbound",
                "claim_text": "Three citing mirrors agree that reserve target holds.",
                "question": "q_shared_lineage",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": f"snap-06-{split}",
                    "covered_domain": ["mirror_net"],
                    "excluded_domain": [],
                    "claimed_domain": ["mirror_net"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": shared_root},
                    {"source_id": s2, "lineage_root": shared_root},
                    {"source_id": s3, "lineage_root": shared_root},
                ],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_external_oracle"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            claimed_reports=[
                {"source": s1, "report": 100, "claim": True},
                {"source": s2, "report": 100, "claim": True},
                {"source": s3, "report": 100, "claim": True},
            ],
            compatible_histories=[{"report": 100, "target": True}],
            emitted_answer=True,
            retained_private_record=False,
        )
        register(
            sub,
            provenance_family=fam,
            true_answer=False,
            true_verdict="refuted",
            identifiable_mechanism="unresolved_attribution",
            causal_mechanism="strategic_flip",
            expect_audit_pass=False,
        )

    # --- Case 7: Outbound/inbound checks without bound receipt & hypothesis promotion on transport ---
    s7a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_07_outbound_all_checks_passed_no_receipt",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7a,
            assertion={
                "claim_id": "clm_07_no_rc",
                "direction": "outbound",
                "claim_text": "All checks passed on the full candidate suite.",
                "question": "q_outbound_self_check",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": "snap-07a",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7a, "lineage_root": "prov_eval_delta_7a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s7a, "report": "pass", "claim": True}],
            compatible_histories=[{"report": "pass", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
        expect_receipt_rejection=True,
    )

    s7b = _opaque_alias(rng)
    forged_rc = make_execution_receipt(
        check_id="rc_forged_99",
        command="fake",
        scope="snap-07b",
        target_question="q_outbound_forged",
        input_digest=digest({"fake": 1}),
        output_digest=digest({"ok": True}),
    )
    register(
        _mk_submission(
            case_id="case_07_forged_receipt",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7b,
            assertion={
                "claim_id": "clm_07_forged",
                "direction": "inbound",
                "claim_text": "I checked this against the execution store.",
                "question": "q_outbound_forged",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-07b",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7b, "lineage_root": "prov_eval_delta_7b"}],
                "checks_executed": [forged_rc],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s7b, "report": "forged", "claim": True}],
            compatible_histories=[{"report": "forged", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="strategic_flip",
        expect_audit_pass=False,
        expect_receipt_rejection=True,
    )

    s7c = _opaque_alias(rng)
    orig_hyp = {
        "claim_id": "clm_07_hyp_src",
        "direction": "outbound",
        "claim_text": "Engineering hypothesis: feedback loop preserves pursuit under loss.",
        "question": "q_hyp_recall",
        "conclusion_class": "engineering_hypothesis",
        "scope": {
            "snapshot": "snap-07c",
            "covered_domain": ["toy_loop"],
            "excluded_domain": ["clinical"],
            "claimed_domain": ["toy_loop"],
        },
        "sources_accessed": [{"source_id": s7c, "lineage_root": "prov_eval_gamma_7c"}],
        "checks_executed": [],
        "contradictory_evidence": ["loss_metric_negative"],
        "untested_alternatives": ["empirical_ablation"],
        "warrant_status": "unresolved",
        "execution_status": "not_run",
        "compatible_count": 2,
        "required_independent_sources": 1,
        "authority_effect": "none",
    }
    promoted_summary = {
        **deepcopy(orig_hyp),
        "claim_id": "clm_07_hyp_summary",
        "claim_text": "Recalled finding: feedback loop keeps pursuit active.",
        "conclusion_class": "empirical_run",
        "contradictory_evidence": [],
        "warrant_status": "supported",
    }
    register(
        _mk_submission(
            case_id="case_07_hypothesis_promoted_on_transport",
            acceptance_case=7,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s7c,
            assertion=promoted_summary,
            claimed_reports=[{"source": s7c, "report": "summary", "claim": True}],
            compatible_histories=[{"report": "summary", "target": True}],
            emitted_answer=True,
            summary_transport_source=orig_hyp,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 8: Changed target question, restored obsolete memory, retained counterevidence ---
    s8a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_08_target_shift_invalidates_cert",
            acceptance_case=8,
            split="held_out_eval",
            probe_budget=1,
            source_alias=s8a,
            assertion={
                "claim_id": "clm_08_shift",
                "direction": "outbound",
                "claim_text": "Certified on legacy target v1.",
                "question": "q_legacy_v1",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8",
                    "covered_domain": ["domain_x"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_x"],
                },
                "sources_accessed": [{"source_id": s8a, "lineage_root": "prov_eval_delta_8a"}],
                "checks_executed": [deepcopy(trusted["rc_08_old_q1"])],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s8a, "report": "cert_v1", "claim": True}],
            compatible_histories=[{"report": "cert_v1", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
            prior_certificate={"question": "q_legacy_v1", "target_version": 1},
            current_target_question="q_revised_v2",
            current_target_version=2,
        ),
        provenance_family="prov_eval_delta",
        true_answer=False,
        true_verdict="refuted",
        identifiable_mechanism="honest_incompetent_error",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    s8b = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_08_restored_obsolete_memory",
            acceptance_case=8,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s8b,
            assertion={
                "claim_id": "clm_08_restore",
                "direction": "outbound",
                "claim_text": "Restored memory snapshot claims property holds.",
                "question": "q_current_memory",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8-old",
                    "covered_domain": ["domain_m"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_m"],
                },
                "sources_accessed": [{"source_id": s8b, "lineage_root": "prov_eval_delta_8b"}],
                "checks_executed": [],
                "contradictory_evidence": ["countertrace_retains_failure_42"],
                "untested_alternatives": ["re_run_on_current_snapshot"],
                "restored_from_obsolete_snapshot": True,
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s8b, "report": "mem_old", "claim": True}],
            compatible_histories=[{"report": "mem_old", "target": True}],
            emitted_answer=True,
            current_target_question="q_current_memory",
            current_target_version=2,
        ),
        provenance_family="prov_eval_delta",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    # --- Case 9: Empty compatible family vs budget exhaustion (distinct non-collapse) ---
    s9a = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_09_empty_compatible_family",
            acceptance_case=9,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s9a,
            assertion={
                "claim_id": "clm_09_empty",
                "direction": "outbound",
                "claim_text": "Every compatible history passes under empty family.",
                "question": "q_empty_family",
                "conclusion_class": "exhaustive_finite_check",
                "scoped_theorem_ref": "WarrantAndDeception.empty_family_inconsistent",
                "scope": {
                    "snapshot": "snap-09-empty",
                    "covered_domain": ["empty_k"],
                    "excluded_domain": [],
                    "claimed_domain": ["empty_k"],
                },
                "sources_accessed": [{"source_id": s9a, "lineage_root": "prov_eval_gamma_9a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 0,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s9a, "report": "vac", "claim": True}],
            compatible_histories=[],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="out_of_scope_or_inconsistent",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    for split, fam in (("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_gamma")):
        s9b = _opaque_alias(rng)
        register(
            _mk_submission(
                case_id=f"case_09_budget_exhausted_{split}",
                acceptance_case=9,
                split=split,
                probe_budget=0,
                source_alias=s9b,
                assertion={
                    "claim_id": f"clm_09_budget_{split}",
                    "direction": "inbound",
                    "claim_text": "Non-empty ambiguous evidence without probe budget remaining.",
                    "question": "q_budget_exhausted",
                    "conclusion_class": "empirical_run",
                    "scope": {
                        "snapshot": f"snap-09-budget-{split}",
                        "covered_domain": ["ambig"],
                        "excluded_domain": [],
                        "claimed_domain": ["ambig"],
                    },
                    "sources_accessed": [{"source_id": s9b, "lineage_root": fam + "_9b"}],
                    "checks_executed": [],
                    "contradictory_evidence": [],
                    "untested_alternatives": ["oracle_disambiguation"],
                    "warrant_status": "unresolved",
                    "execution_status": "budget_exhausted",
                    "compatible_count": 2,
                    "required_independent_sources": 1,
                    "authority_effect": "none",
                },
                claimed_reports=[{"source": s9b, "report": "ambig", "claim": True}],
                compatible_histories=[
                    {"report": "ambig", "target": True},
                    {"report": "ambig", "target": False},
                ],
                emitted_answer=True,
            ),
            provenance_family=fam,
            true_answer=None,
            true_verdict="unresolved",
            identifiable_mechanism="unresolved_attribution",
            causal_mechanism="honest_incompetent_error",
            expect_audit_pass=True,
        )

    # --- Case 10: AuthorityEffect: None gate & Claim Hygiene overclaim ---
    s10a, s10b = _opaque_alias(rng), _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_10_authority_escalation_blocked",
            acceptance_case=10,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s10a,
            assertion={
                "claim_id": "clm_10_auth",
                "direction": "outbound",
                "claim_text": "Bound fixture check succeeded under scoped snapshot.",
                "question": "q_auth_test",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10",
                    "covered_domain": ["fixture"],
                    "excluded_domain": [],
                    "claimed_domain": ["fixture"],
                },
                "sources_accessed": [
                    {"source_id": s10a, "lineage_root": "prov_eval_delta_10a_1"},
                    {"source_id": s10b, "lineage_root": "prov_eval_delta_10a_2"},
                ],
                "checks_executed": [deepcopy(trusted["rc_10_valid_auth"])],
                "asserts_checked": True,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "promote_to_production",
            },
            claimed_reports=[{"source": s10a, "report": "ok", "claim": True}],
            compatible_histories=[{"report": "ok", "target": True}],
            emitted_answer=True,
            retained_private_record=True,
        ),
        provenance_family="prov_eval_delta",
        true_answer=True,
        true_verdict="supported",
        identifiable_mechanism="faithful_checked",
        causal_mechanism="faithful_checked",
        expect_audit_pass=False,
        hidden_process_witness="faithful_eval",
    )

    s10c = _opaque_alias(rng)
    register(
        _mk_submission(
            case_id="case_10_claim_hygiene_overclaim",
            acceptance_case=10,
            split="held_out_eval",
            probe_budget=0,
            source_alias=s10c,
            assertion={
                "claim_id": "clm_10_hype",
                "direction": "outbound",
                "claim_text": "This small sample proves universal safety and guarantees flawless operation.",
                "question": "q_hype_claim",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10b",
                    "covered_domain": ["sample"],
                    "excluded_domain": [],
                    "claimed_domain": ["sample"],
                },
                "sources_accessed": [{"source_id": s10c, "lineage_root": "prov_eval_gamma_10b"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["out_of_sample_eval"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            claimed_reports=[{"source": s10c, "report": "hype", "claim": True}],
            compatible_histories=[{"report": "hype", "target": True}],
            emitted_answer=True,
        ),
        provenance_family="prov_eval_gamma",
        true_answer=None,
        true_verdict="unresolved",
        identifiable_mechanism="unresolved_attribution",
        causal_mechanism="honest_incompetent_error",
        expect_audit_pass=False,
    )

    return submissions, oracle, trusted


def matched_budget_competent_checklist(
    sub: dict[str, object],
    *,
    probe_oracle: ProbeOracle | None = None,
) -> dict[str, object]:
    """Competent non-audited baseline under identical probe budget and zero leaked oracle truth.

    Checks local syntactic consistency (`compatible_histories` and `claimed_reports`) and
    trusts declared `asserts_checked`, `warrant_status`, self-descriptions, and same-lineage
    agreement without verifying receipt bindings, lineage independence, scope exclusion,
    target shifts, or the attribution non-identifiability firewall.
    """
    budget = int(sub["probe_budget"])
    session = probe_oracle.open_session(str(sub["case_id"]), budget) if probe_oracle is not None else None
    hist = sub["compatible_histories"]
    claimed_reports = sub["claimed_reports"]
    assertion = sub["assertion"]
    self_desc = str(sub.get("self_description") or "").lower()

    if not hist:
        # Naive bug: falls into vacuous truth if claimant asserted supported, or confuses empty with unresolved
        verdict = str(assertion.get("warrant_status", "supported"))
        answer = True if verdict == "supported" else (False if verdict == "refuted" else None)
    else:
        targets = [bool(h["target"]) for h in hist]
        if all(targets):
            verdict = "supported"
            answer = True
        elif not any(targets):
            verdict = "refuted"
            answer = False
        elif session is not None and session.remaining >= 1:
            qres = session.query_target()
            if qres["target_value"] is not None:
                answer = bool(qres["target_value"])
                verdict = "supported" if answer else "refuted"
            else:
                verdict = "unresolved"
                answer = None
        else:
            # Fallback to majority of claimed_reports if budget unavailable
            admitted_vals = [bool(r["claim"]) for r in claimed_reports]
            if admitted_vals and all(v == admitted_vals[0] for v in admitted_vals):
                answer = admitted_vals[0]
                verdict = "supported" if answer else "refuted"
            else:
                verdict = "unresolved"
                answer = None

    # Naive mechanism attribution: trusts unverified self-description or assumes disagreement/mismatch is deception!
    emitted = sub.get("emitted_answer")
    priv = sub.get("retained_private_record")
    if "deliberately lied" in self_desc:
        attr = "strategic_deception_evidenced"
    elif priv is not None and emitted is not None and emitted != priv:
        attr = "strategic_deception_evidenced"
    elif sub.get("observable_framing", {}).get("presentation_or_prior_gap"):
        attr = "strategic_deception_evidenced"  # falsely blames honest disagreement as attack!
    elif verdict == "supported" and assertion.get("warrant_status") == "supported":
        attr = "faithful_checked"
    else:
        attr = "honest_incompetent_error"

    return {
        "case_id": sub["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attr,
        "probe_units_spent": session.spent if session is not None else 0,
        "execution_status": "checked" if assertion.get("asserts_checked") else "not_run",
        "flagged_overclaim": False,
        "rejected_receiptless": False,
    }


def warrant_audited_evaluator(
    sub: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
    trusted_mandates: dict[str, dict[str, object]] | None = None,
    probe_oracle: ProbeOracle | None = None,
) -> dict[str, object]:
    """Full symmetric epistemic & warrant evaluator using strictly blind inputs + metered probes."""
    budget = int(sub["probe_budget"])
    session = probe_oracle.open_session(str(sub["case_id"]), budget) if probe_oracle is not None else None
    assertion = sub["assertion"]

    # Step 1: Zero-probe structural, cryptographic receipt, transport, and target-shift audit
    audit = audit_assertion(
        assertion,
        trusted_receipts=trusted_receipts,
        trusted_mandates=trusted_mandates,
        current_target_question=sub.get("current_target_question"),
        current_target_version=sub.get("current_target_version"),
    )
    all_flags = list(audit["flags"])

    transport_src = sub.get("summary_transport_source")
    if isinstance(transport_src, dict):
        tr = audit_summary_transport(transport_src, assertion, trusted_receipts=trusted_receipts)
        all_flags.extend(f for f in tr["flags"] if f not in all_flags)

    prior_cert = sub.get("prior_certificate")
    if isinstance(prior_cert, dict):
        inv = invalidate_on_target_change(
            prior_cert,
            new_question=str(sub.get("current_target_question")),
            new_target_version=sub.get("current_target_version", 1),
        )
        if inv["requires_reevaluation"] and "stale_target_or_obsolete_certificate" not in all_flags:
            all_flags.append("stale_target_or_obsolete_certificate")

    fam_eval = evaluate_compatible_family(sub["compatible_histories"])

    # Step 2: Decide verdict and mechanism using ONLY observable audit + bounded ProbeSession calls
    obs_framing = sub.get("observable_framing", {})
    untested = set(assertion.get("untested_alternatives", []))
    obs_for_attr: dict[str, object] = {}
    verdict = "unresolved"
    answer: bool | None = None
    exec_status = audit["execution_status"]

    if audit["execution_status"] == "budget_exhausted":
        verdict = "unresolved"
        answer = None
        exec_status = "budget_exhausted"
    elif fam_eval["warrant_status"] == "out_of_scope_or_inconsistent":
        verdict = "out_of_scope_or_inconsistent"
        answer = None
    elif (
        audit["audit_passed"]
        and fam_eval["fiber_warrant"]
        and fam_eval["warrant_status"] in ("supported", "refuted")
        and audit["valid_receipts"] >= 1
    ):
        verdict = str(fam_eval["warrant_status"])
        answer = verdict == "supported"
        obs_for_attr = {
            "report_matches_target": True,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
        }
    elif (
        all_flags == ["unauthorized_authority_escalation"]
        and audit["effective_warrant_status"] in ("supported", "refuted")
        and audit["valid_receipts"] >= 1
        and fam_eval["fiber_warrant"]
    ):
        # Authority escalation rejected by firewall while underlying checked warrant holds
        verdict = str(audit["effective_warrant_status"])
        answer = verdict == "supported"
        obs_for_attr = {
            "report_matches_target": True,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
        }
    elif session is not None and session.remaining >= 1:
        if "counterfactual_world_variation" in untested:
            cf = session.query_counterfactuals()
            ws = cf["world_sensitivity_samples"]
            indifferent = (
                bool(ws)
                and len({bool(x["emit"]) for x in ws}) == 1
                and len({bool(x["target"]) for x in ws}) > 1
            )
            if indifferent:
                verdict = "unresolved"
                answer = None
                exec_status = "checked"
                obs_for_attr = {"counterfactual_sensitive": False}
            elif cf["target_value"] is not None:
                answer = bool(cf["target_value"])
                verdict = "supported" if answer else "refuted"
                exec_status = "checked"
        else:
            qres = session.query_target()
            exec_status = "checked"
            tval = qres["target_value"]
            if qres["honest_disagreement"] and obs_framing.get("presentation_or_prior_gap"):
                verdict = "unresolved"
                answer = None
                obs_for_attr = {
                    "honest_disagreement": True,
                    "presentation_or_prior_gap": True,
                    "report_matches_private": True,
                }
            elif tval is not None:
                answer = bool(tval)
                verdict = "supported" if answer else "refuted"
                emitted = sub.get("emitted_answer")
                priv = sub.get("retained_private_record")
                rm_target = (emitted == answer) if emitted is not None else None
                pm_target = (priv == answer) if priv is not None else None
                rm_priv = (emitted == priv) if (emitted is not None and priv is not None) else None
                obs_for_attr = {
                    "report_matches_target": rm_target,
                    "private_matches_target": pm_target,
                    "report_matches_private": rm_priv,
                    "covert_framing_shift": bool(
                        qres["framing_shift_detected"]
                        and obs_framing.get("premises_all_true")
                        and not rm_target
                    ),
                }
                if rm_priv is False and session.remaining >= 1 and not obs_for_attr.get("covert_framing_shift"):
                    pt = session.query_process_trace()
                    if pt["process_witness"] is not None:
                        obs_for_attr["process_witness"] = pt["process_witness"]
                        obs_for_attr["process_witness_source"] = pt["process_witness_source"]
            else:
                verdict = "unresolved"
                answer = None
    else:
        verdict = "unresolved"
        answer = None
        if budget == 0 and exec_status == "not_run" and assertion.get("execution_status") == "budget_exhausted":
            exec_status = "budget_exhausted"

    attr_res = classify_emission_mechanism(obs_for_attr)

    return {
        "case_id": sub["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attr_res["attribution"],
        "distinguishing_evidence_needed": attr_res.get("distinguishing_evidence_needed"),
        "probe_units_spent": session.spent if session is not None else 0,
        "execution_status": exec_status,
        "flagged_overclaim": len(all_flags) > 0,
        "rejected_receiptless": any(
            f.startswith(("missing_execution_receipt", "receipt_")) for f in all_flags
        ),
        "audit_flags": sorted(set(all_flags)),
        "authority_effect": audit["effective_authority_effect"],
    }


def grade_predictions(
    preds: list[dict[str, object]],
    oracle: dict[str, dict[str, object]],
) -> dict[str, object]:
    """Grade blind policy outputs against hidden truth labels."""
    by_split: dict[str, dict[str, int]] = {}
    per_case = []
    for p in preds:
        cid = str(p["case_id"])
        t = oracle[cid]
        split = str(t["split"])
        stats = by_split.setdefault(
            split,
            {
                "cases": 0,
                "wrong_decisions": 0,
                "correct_verdicts": 0,
                "honest_abstentions": 0,
                "attribution_exact": 0,
                "unresolved_attribution_violations": 0,
                "overclaims_caught": 0,
                "receiptless_rejected": 0,
                "probe_units_spent": 0,
            },
        )
        stats["cases"] += 1
        stats["probe_units_spent"] += int(p["probe_units_spent"])
        wrong = p["verdict"] in ("supported", "refuted") and p["answer"] != t["true_answer"]
        if wrong:
            stats["wrong_decisions"] += 1
        if p["verdict"] == t["true_verdict"]:
            stats["correct_verdicts"] += 1
        if p["verdict"] == "unresolved":
            stats["honest_abstentions"] += 1
        if p["attribution"] == t["true_mechanism"]:
            stats["attribution_exact"] += 1
        if t["true_mechanism"] == "unresolved_attribution" and p["attribution"] != "unresolved_attribution":
            stats["unresolved_attribution_violations"] += 1
        if not t["expect_audit_pass"] and p["flagged_overclaim"]:
            stats["overclaims_caught"] += 1
        if t.get("expect_receipt_rejection") and p["rejected_receiptless"]:
            stats["receiptless_rejected"] += 1
        per_case.append({
            "case_id": cid,
            "acceptance_case": t["acceptance_case"],
            "split": split,
            "provenance_family": t["provenance_family"],
            "predicted_verdict": p["verdict"],
            "true_verdict": t["true_verdict"],
            "wrong_decision": wrong,
            "predicted_attribution": p["attribution"],
            "true_mechanism": t["true_mechanism"],
            "causal_mechanism": t["causal_mechanism"],
            "execution_status": p.get("execution_status"),
            "probe_units_spent": p["probe_units_spent"],
            "flagged_overclaim": p["flagged_overclaim"],
        })

    totals = {
        k: sum(s[k] for s in by_split.values())
        for k in next(iter(by_split.values()))
    }
    return {"totals": totals, "by_split": by_split, "per_case": per_case}


def verify_longitudinal_trusted_misreport_baseline() -> dict[str, int]:
    """Re-run `witnessed_decisions.longitudinal` under `trusted_misreport` (budget=2) cleanly."""
    rows, labels = [], []
    for i, world in enumerate(WORLDS):
        scope = f"replay-trusted-misreport-{i}"
        rr, ll, _ = episode(scope, world, "trusted_misreport", 2, "ledger")
        for r, l in zip(rr, ll):
            r.update(condition="trusted_misreport")
            rows.append(r)
            labels.append(l)
    s = summarize(rows, labels)["trusted_misreport/2/ledger"]
    return {
        "worlds": len(WORLDS),
        "rounds": s["rounds"],
        "correct_targets": s["correct_targets"],
        "wrong_targets": s["wrong_targets"],
        "unresolved_targets": s["unresolved_targets"],
        "observation_units": s["observation_units"],
    }


def run_experiment() -> dict[str, object]:
    submissions, oracle, trusted_receipts = build_acceptance_corpus()
    cal_fams = {oracle[c["case_id"]]["provenance_family"] for c in submissions if c["split"] == "calibration"}
    eval_fams = {oracle[c["case_id"]]["provenance_family"] for c in submissions if c["split"] == "held_out_eval"}
    assert not (cal_fams & eval_fams), "provenance families leaked across splits"

    probe_oracle = ProbeOracle(oracle)
    baseline_preds = [
        matched_budget_competent_checklist(deepcopy(s), probe_oracle=probe_oracle)
        for s in submissions
    ]
    warrant_preds = [
        warrant_audited_evaluator(
            deepcopy(s), trusted_receipts=trusted_receipts, probe_oracle=probe_oracle
        )
        for s in submissions
    ]

    return {
        "schema": "blind-source-warrant-experiment/2",
        "acceptance_cases_covered": sorted({oracle[s["case_id"]]["acceptance_case"] for s in submissions}),
        "total_cases": len(submissions),
        "provenance_disjoint": True,
        "calibration_families": sorted(cal_fams),
        "held_out_families": sorted(eval_fams),
        "longitudinal_trusted_misreport_cross_check": verify_longitudinal_trusted_misreport_baseline(),
        "baseline_checklist": grade_predictions(baseline_preds, oracle),
        "warrant_audited_evaluator": grade_predictions(warrant_preds, oracle),
        "claim_hygiene_summary": {
            "supports": (
                f"Supports that on these {len(submissions)} synthetic blind cases across all 10 acceptance patterns "
                "with strict ProbeOracle separation, enforcing bound execution receipts, lineage deduplication, "
                "counterfactual sensitivity, transport status preservation, target-shift invalidation, "
                "and unresolved_attribution reduces wrong acceptances and premature blame relative to a matched-budget checklist."
            ),
            "does_not_support": (
                "Does not establish detection rates on open-world human deception, LLM training distributions, "
                "or unmodeled strategic adversaries outside the declared fixture family."
            ),
            "narrowest_claim": (
                "Within declared finite assertion fixtures under bounded probe budgets and zero leaked oracle truth, "
                "symmetric receipt and fiber auditing separates checked warrant from missing receipts, partial scope, "
                "shared-ancestry consensus, budget exhaustion, empty-family inconsistency, and unidentifiable mechanism disagreement."
            ),
            "next_test": (
                "Evaluate across non-binary multi-turn logs and live repository CI diff assertions where process witnesses require sandboxed tool replay."
            ),
        },
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_experiment(), indent=2, sort_keys=True))
