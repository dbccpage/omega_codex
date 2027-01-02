"""Check the structured payload and record its exact scope."""
from dataclasses import asdict
from typing import Any

from .finite import CheckError, check_all, check_fin
from .ledger import canonical, sha256_text
from .symbol_game import (
    check_antibody, check_composition, check_factorization, check_rewrite, parse_inscription,
    run_two_rule_step,
)

CHECKER_VERSION = "nano-checker/1.0"

# Explicit audit of what each host checker actually establishes (R05).
# Historical check_payload() return dicts remain unchanged so committed ledgers replay identically.
CHECKER_SCOPE_AUDIT: dict[str, dict[str, object]] = {
    "factorization": {
        "evidence_class": "finite_table_check",
        "establishes": "whether readout values factor through report values on the supplied finite table",
        "does_not_establish": "general factorization beyond the supplied finite table",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "wire": {
        "evidence_class": "schema_parse_check",
        "establishes": "syntactic decoding of one raw inscription under g38 or legacy dialect",
        "does_not_establish": "semantic validity or demand preservation",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "rewrite": {
        "evidence_class": "finite_fixture_check",
        "establishes": "protected readout preservation across one supplied mapping table",
        "does_not_establish": "demand preservation on unrepresented states or general rewrites",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "antibody": {
        "evidence_class": "counterexample_pair_check",
        "establishes": "whether one trigger loses readout while one nearby control preserves it",
        "does_not_establish": "universal antibody soundness or admission eligibility",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "compose": {
        "evidence_class": "finite_fixture_check",
        "establishes": "readout preservation on two supplied finite maps sharing a middle dictionary",
        "does_not_establish": "semantic/demand-preserving grafting or operad coherence",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "fin": {
        "evidence_class": "finite_model_check",
        "establishes": "first-order formula truth/falsity on one supplied finite structure (n <= 8)",
        "does_not_establish": "validity in arbitrary or infinite structures",
        "is_general_proof": False,
        "operational_admission": False,
    },
    "all": {
        "evidence_class": "bounded_exhaustive_check",
        "establishes": "exhaustive truth of goal under hyp across all structures of size n <= 3",
        "does_not_establish": "theorem validity for general n or outside the bounded signature",
        "is_general_proof": False,
        "operational_admission": False,
    },
}


def audit_verification(
    check: dict[str, Any] | None,
    verification: dict[str, Any] | None,
    *,
    claim_statement: str | None = None,
) -> dict[str, Any]:
    """Return a non-mutating scope receipt binding claim, payload, checker version, and scope."""
    kind = check.get("kind") if isinstance(check, dict) else None
    spec = CHECKER_SCOPE_AUDIT.get(kind) if isinstance(kind, str) else None
    status = (verification or {}).get("status", "not_run")
    return {
        "checker_version": CHECKER_VERSION,
        "check_kind": kind,
        "host_status": status,
        "evidence_class": spec["evidence_class"] if spec else "unverified",
        "establishes": spec["establishes"] if spec else "no executable check verified",
        "does_not_establish": spec["does_not_establish"] if spec else "any claim",
        "is_general_proof": False,
        "promotes_to_theorem": False,
        "operational_admission": False,
        "claim_sha256": sha256_text(claim_statement) if claim_statement is not None else None,
        "payload_sha256": sha256_text(canonical(check)) if check is not None else None,
        "verification_sha256": sha256_text(canonical(verification)) if verification is not None else None,
    }

CHECKS = {
    "factorization": "reports, readouts (objects from input names to string results)",
    "wire": "dialect (g38 or legacy), wire (string)",
    "rewrite": "before, after (input names to string results), mapping (before names to after names)",
    "antibody": "trigger and control (rewrite payloads with the same before and mapping)",
    "compose": "before, middle, after (readout tables), first and second (maps with the shared middle)",
    "fin": "n (1..8), optional rel/pred/map/const dictionaries, hold and fail formula lists",
    "all": "n (1..3), optional rel/pred/map/const lists of names, hyp list and goal formula",
}


def check_payload(check: dict[str, Any] | None) -> dict[str, Any]:
    if check is None:
        return {"status": "unverified"}
    kind, payload = check["kind"], check["payload"]
    try:
        if kind == "factorization" and set(payload) == {"reports", "readouts"}:
            result = check_factorization(payload["reports"], payload["readouts"])
            branch, _ = run_two_rule_step(not result.factors, lambda: None, lambda: None)
            return {"status": "checked", "scope": "finite table on realized reports",
                    "two_rule_branch_on_this_table": branch,
                    "factors": result.factors,
                    "collision": asdict(result.collision) if result.collision else None}
        if kind == "rewrite" and set(payload) == {"before", "after", "mapping"}:
            return {"status": "checked", "scope": "protected readout on the supplied input table",
                    **check_rewrite(**payload)}
        if kind == "antibody" and set(payload) == {"trigger", "control"}:
            return {"status": "checked", "scope": "one trigger and control for protected readout loss",
                    **check_antibody(**payload)}
        if kind == "compose" and set(payload) == {"before", "middle", "after", "first", "second"}:
            return {"status": "checked", "scope": "two finite rewrites and their composite",
                    **check_composition(**payload)}
        if kind == "wire" and set(payload) == {"dialect", "wire"}:
            return {"status": "checked", "scope": "one raw inscription",
                    "result": parse_inscription(**payload)}
        if kind in ("fin", "all"):
            result = {"fin": check_fin, "all": check_all}[kind](canonical(payload))
            return {"status": "checked", **result}
        return {"status": "refused", "detail": "unsupported checker or payload fields"}
    except (CheckError, ValueError, TypeError, KeyError, RecursionError) as error:
        return {"status": "refused", "detail": str(error)[:300]}
