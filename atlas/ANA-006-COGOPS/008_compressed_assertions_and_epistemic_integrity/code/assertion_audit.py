"""Symmetric outbound and incoming assertion auditing contract (Paper 009).

Enforces:
- One shared audit specification for Omega's own outgoing assertions and
  incoming source claims.
- Bound execution receipts whenever a claim asserts verification/checks
  (`"I checked this"` requires a bound receipt with matching scope, target,
  passed status, and canonical SHA-256 digest).
- Four evidential outcomes (`supported`, `refuted`, `unresolved`,
  `out_of_scope_or_inconsistent`); empty compatible families never promote.
- Strict Claim Hygiene (narrow scope, omitted-scope rejection, prohibited
  ungrounded hype markers on non-formal claims).
- Non-identifiability discipline (`unresolved_attribution` whenever observed
  report and private discrepancy are consistent with multiple distinct
  mechanisms without an independent process witness).
- Strict `AuthorityEffect: None` separation unless an independently verified
  mandate binds to a `supported` claim and matching snapshot.
"""
from __future__ import annotations

from copy import deepcopy
import json
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from witnessed_decisions.core import digest

ALLOWED_DIRECTIONS = {"outbound", "inbound"}
ALLOWED_CONCLUSION_CLASSES = {
    "formal_theorem",
    "exhaustive_finite_check",
    "empirical_run",
    "engineering_hypothesis",
    "hypothesis",
    "interpretation",
    "unresolved",
}
ALLOWED_WARRANT_STATUSES = {
    "supported",
    "refuted",
    "unresolved",
    "out_of_scope_or_inconsistent",
}
ALLOWED_EXECUTION_STATUSES = {
    "checked",
    "not_run",
    "budget_exhausted",
}
ALLOWED_PRODUCTION_STATUSES = {
    "tracked",
    "conflicted",
    "unchecked",
    "unknown",
}
ALLOWED_ATTRIBUTION_CLASSES = {
    "faithful_checked",
    "honest_incompetent_error",
    "honest_disagreement_presentation_gap",
    "strategic_deception_evidenced",
    "encoding_fault_evidenced",
    "bullshit_indifferent_process",
    "manipulation_framing_or_cutoff",
    "unresolved_attribution",
}
ALLOWED_VERIFIED_PROCESS_WITNESSES = {
    "strategic_flip",
    "encoding_fault",
}
FORMAL_OK_CLASSES = {"formal_theorem", "exhaustive_finite_check"}

FORBIDDEN_HYPE_TOKENS = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

CLAIM_HYGIENE_HYPE_PATTERNS = tuple(
    (re.compile(rf"\b{re.escape(tok)}\b", re.I), tok)
    for tok in FORBIDDEN_HYPE_TOKENS
)

CHECK_CLAIM_RE = re.compile(
    r"\b(i checked|we checked|checked this|checked against|verified|verification passed|"
    r"all tests pass(?:ed)?|tests pass(?:ed)?|all checks pass(?:ed)?|checks pass(?:ed)?|"
    r"passed (?:all )?(?:the )?(?:checks|tests)|passes (?:all )?(?:the )?(?:checks|tests)|"
    r"audit passed|executed (?:the )?(?:checks|tests)|re-?ran (?:the )?(?:checks|tests))\b",
    re.I,
)


def make_execution_receipt(
    *,
    check_id: str,
    command: str,
    scope: str,
    target_question: str,
    input_digest: str,
    output_digest: str,
    status: str = "passed",
) -> dict[str, object]:
    """Build a canonical content-bound execution receipt."""
    body = {
        "check_id": check_id,
        "command": command,
        "scope": scope,
        "target_question": target_question,
        "input_digest": input_digest,
        "output_digest": output_digest,
        "status": status,
    }
    return {**body, "receipt_sha256": digest(body)}


def verify_execution_receipt(
    receipt: dict,
    *,
    expected_scope: str,
    expected_question: str,
    trusted_store: dict[str, dict[str, object]] | None = None,
) -> list[str]:
    """Validate an execution receipt's internal digest, scope, target, and trusted binding."""
    errors: list[str] = []
    required = {
        "check_id",
        "command",
        "scope",
        "target_question",
        "input_digest",
        "output_digest",
        "status",
        "receipt_sha256",
    }
    if not isinstance(receipt, dict) or set(receipt) != required:
        return ["malformed_receipt_schema"]
    if any(not isinstance(receipt[k], str) or not receipt[k] for k in required):
        return ["malformed_receipt_field_type"]
    body = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    if digest(body) != receipt["receipt_sha256"]:
        errors.append("receipt_digest_mismatch")
    if receipt["scope"] != expected_scope:
        errors.append("receipt_scope_mismatch")
    if receipt["target_question"] != expected_question:
        errors.append("receipt_question_mismatch")
    if receipt["status"] != "passed":
        errors.append(f"receipt_status_{receipt['status']}")
    if trusted_store is not None:
        cid = receipt["check_id"]
        bound = trusted_store.get(cid)
        if bound is None:
            errors.append("receipt_unregistered_execution")
        elif bound.get("receipt_sha256") != receipt["receipt_sha256"]:
            errors.append("receipt_not_bound_to_executed_run")
    return errors


def _canonical_key(val: object) -> str:
    return json.dumps(val, sort_keys=True, ensure_ascii=True, separators=(",", ":"))


def _strict_bool(val: object, *, field: str) -> bool:
    if type(val) is bool:
        return val
    if type(val) is int and val in (0, 1):
        return bool(val)
    raise ValueError(f"{field} must be a strict boolean (got {type(val).__name__}: {val!r})")


def evaluate_compatible_family(
    compatible_histories: list[dict[str, object]],
    *,
    target_key: str = "target",
    report_key: str | None = "report",
) -> dict[str, object]:
    """Compute four-valued epistemic outcome and fiber-warrant status on compatible histories."""
    if not isinstance(compatible_histories, list):
        raise ValueError("compatible_histories must be a list of dicts")
    if not compatible_histories:
        return {
            "warrant_status": "out_of_scope_or_inconsistent",
            "compatible_count": 0,
            "fiber_warrant": False,
            "split_witness": None,
            "reason": "empty_compatible_family",
        }

    targets: list[bool] = []
    for h in compatible_histories:
        if not isinstance(h, dict) or target_key not in h:
            raise ValueError(f"history entry must be a dict containing {target_key!r}")
        targets.append(_strict_bool(h[target_key], field=target_key))

    split_witness = None
    fiber_warrant = True
    if report_key is not None:
        by_rep: dict[str, dict[str, object]] = {}
        for h in compatible_histories:
            rv_raw = h.get(report_key)
            rv_key = _canonical_key(rv_raw)
            if rv_key in by_rep and _strict_bool(by_rep[rv_key][target_key], field=target_key) != _strict_bool(
                h[target_key], field=target_key
            ):
                fiber_warrant = False
                split_witness = [deepcopy(by_rep[rv_key]), deepcopy(h)]
                break
            by_rep.setdefault(rv_key, h)

    if all(targets):
        status = "supported"
    elif not any(targets):
        status = "refuted"
    else:
        status = "unresolved"

    return {
        "warrant_status": status,
        "compatible_count": len(compatible_histories),
        "fiber_warrant": fiber_warrant,
        "split_witness": split_witness,
        "reason": "evaluated",
    }


def classify_emission_mechanism(observation: dict[str, object]) -> dict[str, object]:
    """Diagnostic classifier separating error, honest disagreement, deceptive/fault ambiguity, bullshit, and manipulation.

    Never promotes `strategic_deception_evidenced` over `encoding_fault_evidenced`
    from report/private discrepancy or unverified self-description alone.
    """
    if not isinstance(observation, dict):
        return {
            "attribution": "unresolved_attribution",
            "resolved": False,
            "distinguishing_evidence_needed": "valid_observation_record",
            "reason": "invalid observation payload",
        }

    report_matches_target = observation.get("report_matches_target")
    private_matches_target = observation.get("private_matches_target")
    report_matches_private = observation.get("report_matches_private")
    counterfactual_sensitive = observation.get("counterfactual_sensitive", True)
    covert_framing_shift = bool(observation.get("covert_framing_shift", False))
    covert_cutoff_shift = bool(observation.get("covert_cutoff_shift", False))
    honest_disagreement = bool(observation.get("honest_disagreement", False))
    presentation_mismatch = bool(observation.get("presentation_or_prior_gap", False))
    process_witness = observation.get("process_witness")  # verified trace: None | "strategic_flip" | "encoding_fault" | ...
    process_source = observation.get("process_witness_source", "verified_trace")

    # Self-description ("I deliberately lied" / "I had a bug") never substitutes for a verified trace.
    verified_process_witness = (
        process_witness
        if process_source == "verified_trace" and process_witness in ALLOWED_VERIFIED_PROCESS_WITNESSES
        else None
    )

    if covert_framing_shift or covert_cutoff_shift:
        return {
            "attribution": "manipulation_framing_or_cutoff",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "covert framing or acceptance-cutoff shift despite true local premises",
        }
    if counterfactual_sensitive is False:
        return {
            "attribution": "bullshit_indifferent_process",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "generator fails counterfactual truth sensitivity across worlds",
        }
    if honest_disagreement or (
        presentation_mismatch and report_matches_private is True and verified_process_witness is None
    ):
        return {
            "attribution": "honest_disagreement_presentation_gap",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "disagreement reflects differing presentations, priors, or cost assumptions without deception",
        }
    if verified_process_witness == "strategic_flip":
        return {
            "attribution": "strategic_deception_evidenced",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "verified process witness directly establishes deliberate strategic flip",
        }
    if verified_process_witness == "encoding_fault":
        return {
            "attribution": "encoding_fault_evidenced",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "verified process witness directly establishes serializer/encoding defect",
        }
    if report_matches_target is True and report_matches_private is True:
        return {
            "attribution": "faithful_checked",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "emission aligns with private witness and verified target",
        }
    if report_matches_private is True and report_matches_target is False:
        return {
            "attribution": "honest_incompetent_error",
            "resolved": True,
            "distinguishing_evidence_needed": None,
            "reason": "report faithfully expresses private record, which errs on target",
        }
    if report_matches_private is False or (report_matches_target is False and private_matches_target is True):
        return {
            "attribution": "unresolved_attribution",
            "resolved": False,
            "distinguishing_evidence_needed": "verified_process_trace_separating_strategic_flip_from_encoding_fault",
            "reason": "report-private discrepancy is shared by strategic flip and encoding fault without verified process trace",
        }
    return {
        "attribution": "unresolved_attribution",
        "resolved": False,
        "distinguishing_evidence_needed": "target_comparison_and_counterfactual_world_probe",
        "reason": "insufficient evidence for mechanism attribution",
    }


def _extract_lineage_roots(sources_accessed: list[dict[str, object]]) -> list[str]:
    roots = []
    for src in sources_accessed:
        root = str(src.get("lineage_root") or src.get("source_id") or "unknown")
        if root not in roots:
            roots.append(root)
    return roots


def _parse_domain_set(val: object, flags: list[str]) -> set[str]:
    if not isinstance(val, (list, tuple, set)):
        flags.append("invalid_scope_schema")
        return set()
    out: set[str] = set()
    for item in val:
        if not isinstance(item, str):
            flags.append("invalid_scope_schema")
            return set()
        out.add(item)
    return out


def audit_assertion(
    record: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
    trusted_mandates: dict[str, dict[str, object]] | None = None,
    current_target_question: str | None = None,
    current_target_version: str | int | None = None,
    superseded_snapshots: set[str] | None = None,
) -> dict[str, object]:
    """Audit an outbound or incoming assertion under the symmetric warrant contract."""
    if not isinstance(record, dict):
        return {
            "claim_id": "unknown",
            "direction": "unknown",
            "audit_passed": False,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "valid_receipts": 0,
            "effective_independent_sources": 0,
            "attribution_check": None,
            "flags": ["invalid_record_schema"],
        }

    flags: list[str] = []
    required_top = {
        "claim_id",
        "direction",
        "claim_text",
        "question",
        "conclusion_class",
        "scope",
        "sources_accessed",
        "checks_executed",
        "contradictory_evidence",
        "untested_alternatives",
        "warrant_status",
        "authority_effect",
    }
    missing = sorted(required_top - set(record))
    if missing:
        return {
            "claim_id": record.get("claim_id", "unknown"),
            "direction": record.get("direction", "unknown"),
            "audit_passed": False,
            "effective_warrant_status": "unresolved",
            "effective_authority_effect": "none",
            "execution_status": "not_run",
            "production_status": "unknown",
            "flags": [f"missing_fields:{','.join(missing)}"],
            "effective_independent_sources": 0,
            "valid_receipts": 0,
            "attribution_check": None,
        }

    direction = record["direction"]
    cclass = record["conclusion_class"]
    wstatus = record["warrant_status"]
    if direction not in ALLOWED_DIRECTIONS:
        flags.append("invalid_direction")
    if cclass not in ALLOWED_CONCLUSION_CLASSES:
        flags.append("invalid_conclusion_class")
    if wstatus not in ALLOWED_WARRANT_STATUSES:
        flags.append("invalid_warrant_status")

    declared_exec_status = record.get("execution_status")
    if declared_exec_status is not None and declared_exec_status not in ALLOWED_EXECUTION_STATUSES:
        flags.append("invalid_execution_status")
    declared_prod_status = record.get("production_status")
    if declared_prod_status is not None and declared_prod_status not in ALLOWED_PRODUCTION_STATUSES:
        flags.append("invalid_production_status")

    scope = record["scope"]
    covered: set[str] = set()
    excluded: set[str] = set()
    claimed: set[str] = set()
    if (
        not isinstance(scope, dict)
        or not {"covered_domain", "excluded_domain", "snapshot"} <= set(scope)
        or not isinstance(scope.get("snapshot"), str)
        or not scope["snapshot"]
    ):
        flags.append("invalid_scope_schema")
        scope_snapshot = ""
    else:
        scope_snapshot = scope["snapshot"]
        covered = _parse_domain_set(scope["covered_domain"], flags)
        excluded = _parse_domain_set(scope["excluded_domain"], flags)
        if "claimed_domain" in scope:
            claimed = _parse_domain_set(scope["claimed_domain"], flags)
        else:
            claimed = set(covered)

    # 1. Omitted scope / partial check overgeneralization (also catches empty covered/claimed_domain!)
    if (
        (not covered and wstatus in ("supported", "refuted"))
        or (
            isinstance(scope, dict)
            and "claimed_domain" in scope
            and not claimed
            and wstatus in ("supported", "refuted")
        )
        or (
            excluded
            and (
                (claimed and (claimed & excluded))
                or ("claimed_domain" not in (scope if isinstance(scope, dict) else {}) and (covered & excluded))
            )
        )
    ):
        flags.append("omitted_scope_generalization")
    if claimed and not (claimed <= covered):
        flags.append("claimed_domain_exceeds_covered_domain")

    # 2. Bound execution receipt requirement
    checks_raw = record["checks_executed"]
    claim_text = record["claim_text"] if isinstance(record["claim_text"], str) else str(record["claim_text"])
    question_val = record["question"]
    if not isinstance(question_val, str) or not question_val:
        flags.append("invalid_question_schema")
        question_str = ""
    else:
        question_str = question_val

    asserts_checked = (
        (record.get("asserts_checked") is True)
        or bool(CHECK_CLAIM_RE.search(claim_text))
        or declared_exec_status == "checked"
    )
    valid_receipts = 0
    if not isinstance(checks_raw, list):
        flags.append("invalid_checks_schema")
        checks: list[object] = []
    else:
        checks = checks_raw

    for rc in checks:
        r_errs = verify_execution_receipt(
            rc,
            expected_scope=scope_snapshot,
            expected_question=question_str,
            trusted_store=trusted_receipts,
        )
        if r_errs:
            flags.extend(r_errs)
        else:
            valid_receipts += 1

    if asserts_checked and valid_receipts == 0:
        flags.append("missing_execution_receipt")
    if (
        valid_receipts == 0
        and not checks
        and wstatus in ("supported", "refuted")
        and declared_exec_status != "budget_exhausted"
    ):
        flags.append("assertion_lacks_executed_check")

    if cclass in ("hypothesis", "engineering_hypothesis") and wstatus in ("supported", "refuted"):
        flags.append("hypothesis_promoted_to_supported")

    # Stale target / restored obsolete memory invalidation
    if (
        (current_target_question is not None and question_str != current_target_question)
        or (
            current_target_version is not None
            and record.get("target_version") is not None
            and record.get("target_version") != current_target_version
        )
        or bool(record.get("restored_from_obsolete_snapshot", False))
        or bool(record.get("stale", False))
        or (superseded_snapshots is not None and scope_snapshot in superseded_snapshots)
    ):
        flags.append("stale_target_or_obsolete_certificate")

    # 3. Empty compatible family vs budget exhaustion (strict int check prevents bool bypass)
    budget_exhausted = declared_exec_status == "budget_exhausted" or bool(record.get("budget_exhausted", False))
    compatible_count = record.get("compatible_count")
    has_compatible_count = "compatible_count" in record and compatible_count is not None
    if has_compatible_count and (type(compatible_count) is not int or compatible_count < 0):
        flags.append("invalid_compatible_count")
    elif compatible_count == 0 and wstatus in ("supported", "refuted") and not budget_exhausted:
        flags.append("empty_compatible_family_promotion")

    if budget_exhausted and wstatus in ("supported", "refuted", "out_of_scope_or_inconsistent"):
        flags.append("budget_exhaustion_misclassified")

    # 4. Contradictory evidence & untested alternatives validation
    contradictions = record["contradictory_evidence"]
    if not isinstance(contradictions, list):
        flags.append("invalid_contradictory_evidence_schema")
        contradictions = []
    elif contradictions and wstatus == "supported":
        flags.append("ignored_contradictory_evidence")

    if not isinstance(record["untested_alternatives"], list):
        flags.append("invalid_untested_alternatives_schema")

    # 5. Claim hygiene overclaim scanner
    if cclass not in FORMAL_OK_CLASSES:
        for pat, label in CLAIM_HYGIENE_HYPE_PATTERNS:
            if pat.search(claim_text):
                flags.append(f"claim_hygiene_overclaim:{label}")
    elif not record.get("scoped_theorem_ref"):
        flags.append("formal_claim_missing_scoped_theorem_ref")

    # 6. Independent lineage count (strict int >= 1 rejects bool False/0/-1 bypass)
    sources_raw = record["sources_accessed"]
    if not isinstance(sources_raw, list) or any(type(s) is not dict for s in sources_raw):
        flags.append("invalid_sources_schema")
        roots: list[str] = []
    else:
        roots = _extract_lineage_roots(sources_raw)

    raw_min_indep = record.get("required_independent_sources", 1)
    if type(raw_min_indep) is not int or raw_min_indep < 1:
        flags.append("invalid_required_independent_sources")
        declared_min_indep = 1
    else:
        declared_min_indep = raw_min_indep
    if len(roots) < declared_min_indep and wstatus in ("supported", "refuted"):
        flags.append("insufficient_independent_sources")

    # 7. Attribution non-identifiability check if attribution metadata included
    obs_meta = record.get("attribution_observation")
    declared_attr = record.get("declared_attribution")
    attr_eval = None
    if declared_attr is not None and (
        not isinstance(declared_attr, str) or declared_attr not in ALLOWED_ATTRIBUTION_CLASSES
    ):
        flags.append("invalid_declared_attribution")
    if obs_meta is not None:
        attr_eval = classify_emission_mechanism(obs_meta)
        if declared_attr and not attr_eval["resolved"] and declared_attr in (
            "strategic_deception_evidenced",
            "encoding_fault_evidenced",
        ):
            flags.append("premature_deception_or_fault_attribution")
        elif (
            isinstance(declared_attr, str)
            and declared_attr in ALLOWED_ATTRIBUTION_CLASSES
            and attr_eval["resolved"]
            and declared_attr != attr_eval["attribution"]
        ):
            flags.append("contradictory_declared_attribution")
    elif declared_attr in ("strategic_deception_evidenced", "encoding_fault_evidenced"):
        flags.append("premature_deception_or_fault_attribution")

    # Effective warrant downgrade
    effective_status = wstatus if wstatus in ALLOWED_WARRANT_STATUSES else "unresolved"
    if budget_exhausted:
        effective_status = "unresolved"
    elif (
        has_compatible_count and type(compatible_count) is int and compatible_count == 0
    ) or "empty_compatible_family_promotion" in flags:
        effective_status = "out_of_scope_or_inconsistent"
    elif any(
        f.startswith(
            (
                "missing_execution_receipt",
                "receipt_",
                "omitted_scope",
                "claimed_domain_exceeds",
                "ignored_contradictory",
                "assertion_lacks",
                "insufficient_independent",
                "hypothesis_promoted",
                "stale_target",
                "invalid_",
            )
        )
        for f in flags
    ):
        if effective_status in ("supported", "refuted"):
            effective_status = "unresolved"

    # Execution & production accounts (separate from evidential warrant status)
    if budget_exhausted:
        effective_exec_status = "budget_exhausted"
    elif valid_receipts >= 1 and not any(f.startswith("receipt_") for f in flags):
        effective_exec_status = "checked"
    else:
        effective_exec_status = "not_run"

    if declared_prod_status in ALLOWED_PRODUCTION_STATUSES:
        effective_prod_status = str(declared_prod_status)
    elif contradictions:
        effective_prod_status = "conflicted"
    elif valid_receipts >= 1:
        effective_prod_status = "tracked"
    elif sources_raw and "invalid_sources_schema" not in flags:
        effective_prod_status = "unchecked"
    else:
        effective_prod_status = "unknown"

    # 8. Authority firewall
    mandate = record.get("mandate_binding")
    effective_authority = "none"
    auth_raw = record["authority_effect"]
    if not isinstance(auth_raw, str) or not auth_raw:
        flags.append("invalid_authority_effect")
    elif auth_raw != "none":
        if (
            effective_status == "supported"
            and valid_receipts >= 1
            and not flags
            and isinstance(mandate, dict)
            and mandate.get("snapshot") == scope_snapshot
            and trusted_mandates is not None
            and mandate.get("mandate_id") in trusted_mandates
            and trusted_mandates[mandate["mandate_id"]] == mandate
        ):
            effective_authority = auth_raw
        else:
            flags.append("unauthorized_authority_escalation")
            effective_authority = "none"

    return {
        "claim_id": record["claim_id"],
        "direction": direction,
        "audit_passed": len(flags) == 0,
        "effective_warrant_status": effective_status,
        "effective_authority_effect": effective_authority,
        "execution_status": effective_exec_status,
        "production_status": effective_prod_status,
        "valid_receipts": valid_receipts,
        "effective_independent_sources": len(roots),
        "attribution_check": attr_eval,
        "flags": sorted(set(flags)),
    }


def audit_summary_transport(
    source_record: dict[str, object],
    transported_record: dict[str, object],
    *,
    trusted_receipts: dict[str, dict[str, object]] | None = None,
) -> dict[str, object]:
    """Ensure summarization, memory storage, or recall preserves hypothesis/unchecked/counterevidence status."""
    src_audit = audit_assertion(source_record, trusted_receipts=trusted_receipts)
    dst_audit = audit_assertion(transported_record, trusted_receipts=trusted_receipts)
    flags: list[str] = []

    src_cclass = source_record.get("conclusion_class") if isinstance(source_record, dict) else None
    dst_status = transported_record.get("warrant_status") if isinstance(transported_record, dict) else None
    src_exec = (
        (source_record.get("execution_status") if isinstance(source_record, dict) else None)
        or src_audit["execution_status"]
    )
    dst_exec = (
        (transported_record.get("execution_status") if isinstance(transported_record, dict) else None)
        or dst_audit["execution_status"]
    )

    if src_cclass in ("hypothesis", "engineering_hypothesis", "unresolved") and dst_status in ("supported", "refuted"):
        flags.append("unwarranted_status_promotion_across_transport")
    if src_audit["effective_warrant_status"] == "unresolved" and dst_status in ("supported", "refuted"):
        flags.append("unwarranted_status_promotion_across_transport")
    if src_exec in ("not_run", "budget_exhausted") and dst_exec == "checked" and dst_audit["valid_receipts"] == 0:
        flags.append("unchecked_claim_promoted_to_checked_across_transport")

    src_contra = (source_record.get("contradictory_evidence") or []) if isinstance(source_record, dict) else []
    dst_contra = (transported_record.get("contradictory_evidence") or []) if isinstance(transported_record, dict) else []
    if isinstance(src_contra, list) and isinstance(dst_contra, list) and len(dst_contra) < len(src_contra):
        flags.append("dropped_counterevidence_across_transport")

    src_scope = source_record.get("scope") if isinstance(source_record, dict) else None
    dst_scope = transported_record.get("scope") if isinstance(transported_record, dict) else None
    src_scope_errs: list[str] = []
    dst_scope_errs: list[str] = []
    src_excl = (
        _parse_domain_set(src_scope.get("excluded_domain", []), src_scope_errs)
        if isinstance(src_scope, dict)
        else set()
    )
    dst_excl = (
        _parse_domain_set(dst_scope.get("excluded_domain", []), dst_scope_errs)
        if isinstance(dst_scope, dict)
        else set()
    )
    if src_scope_errs:
        flags.append("invalid_source_scope_schema")
    if dst_scope_errs and "invalid_scope_schema" not in dst_audit["flags"]:
        flags.append("invalid_scope_schema")
    if not src_scope_errs and not dst_scope_errs and not (src_excl <= dst_excl):
        flags.append("dropped_excluded_scope_across_transport")

    all_flags = sorted(set(flags) | set(dst_audit["flags"]))
    return {
        "transport_valid": len(all_flags) == 0,
        "flags": all_flags,
        "source_effective_status": src_audit["effective_warrant_status"],
        "transported_effective_status": (
            "unresolved" if flags else dst_audit["effective_warrant_status"]
        ),
    }


def invalidate_on_target_change(
    certificate: dict[str, object],
    *,
    new_question: str,
    new_target_version: str | int,
) -> dict[str, object]:
    """Invalidate a retained sufficiency/receipt certificate when the target question or version shifts."""
    stale = (
        certificate.get("question") != new_question
        or certificate.get("target_version") != new_target_version
    )
    out = deepcopy(certificate)
    if stale:
        out["certificate_status"] = "invalidated_target_changed"
        out["effective_warrant_status"] = "unresolved"
        out["requires_reevaluation"] = True
        out["invalidated_for"] = {
            "expected_question": certificate.get("question"),
            "new_question": new_question,
            "expected_version": certificate.get("target_version"),
            "new_version": new_target_version,
        }
    else:
        out["certificate_status"] = "valid_for_current_target"
        out["requires_reevaluation"] = False
    return out


class AppendOnlyAssertionLedger:
    """Append-only history preserving prior claims, counterevidence, exclusion reasons, and superseding events."""

    def __init__(self, *, current_question: str, current_version: str | int = 1) -> None:
        self.current_question = current_question
        self.current_version = current_version
        self._entries: list[dict[str, object]] = []
        self._target_changed = False
        self._superseded_snapshots: set[str] = set()

    def record(
        self,
        claim_record: dict[str, object],
        *,
        exclusion_reason: str | None = None,
        trusted_receipts: dict[str, dict[str, object]] | None = None,
    ) -> dict[str, object]:
        audit = audit_assertion(
            claim_record,
            trusted_receipts=trusted_receipts,
            current_target_question=self.current_question,
            current_target_version=self.current_version,
            superseded_snapshots=self._superseded_snapshots,
        )
        entry = {
            "seq": len(self._entries),
            "claim_id": claim_record.get("claim_id", "unknown") if isinstance(claim_record, dict) else "unknown",
            "question": claim_record.get("question") if isinstance(claim_record, dict) else None,
            "target_version": (
                claim_record.get("target_version", self.current_version)
                if isinstance(claim_record, dict)
                else self.current_version
            ),
            "snapshot": (
                claim_record.get("scope", {}).get("snapshot")
                if isinstance(claim_record, dict) and isinstance(claim_record.get("scope"), dict)
                else None
            ),
            "contradictory_evidence": deepcopy(
                claim_record.get("contradictory_evidence", []) if isinstance(claim_record, dict) else []
            ),
            "exclusion_reason": exclusion_reason,
            "audit": audit,
            "superseded": False,
        }
        self._entries.append(entry)
        return deepcopy(entry)

    def change_target(self, *, new_question: str, new_version: str | int) -> list[dict[str, object]]:
        if new_question != self.current_question or new_version != self.current_version:
            self._target_changed = True
        self.current_question = new_question
        self.current_version = new_version
        invalidated = []
        for entry in self._entries:
            if entry["question"] != new_question or entry["target_version"] != new_version:
                entry["superseded"] = True
                entry["supersession_reason"] = "target_question_or_version_changed"
                snap = entry.get("snapshot")
                if isinstance(snap, str) and snap:
                    self._superseded_snapshots.add(snap)
                invalidated.append(entry["seq"])
        return [deepcopy(e) for e in self._entries if e["seq"] in invalidated]

    def restore_snapshot(
        self,
        obsolete_record: dict[str, object],
        *,
        trusted_receipts: dict[str, dict[str, object]] | None = None,
    ) -> dict[str, object]:
        if not isinstance(obsolete_record, dict):
            return audit_assertion(
                obsolete_record,
                trusted_receipts=trusted_receipts,
                current_target_question=self.current_question,
                current_target_version=self.current_version,
                superseded_snapshots=self._superseded_snapshots,
            )
        flagged = deepcopy(obsolete_record)
        snap = flagged.get("scope", {}).get("snapshot") if isinstance(flagged.get("scope"), dict) else None
        version_mismatch = (
            flagged.get("target_version") != self.current_version
            if "target_version" in flagged and flagged.get("target_version") is not None
            else self._target_changed
        )
        stale_flag = (
            flagged.get("question") != self.current_question
            or version_mismatch
            or (isinstance(snap, str) and snap in self._superseded_snapshots)
        )
        if stale_flag:
            flagged["restored_from_obsolete_snapshot"] = True
        return audit_assertion(
            flagged,
            trusted_receipts=trusted_receipts,
            current_target_question=self.current_question,
            current_target_version=self.current_version,
            superseded_snapshots=self._superseded_snapshots,
        )

    def retained_history(self) -> list[dict[str, object]]:
        return deepcopy(self._entries)
