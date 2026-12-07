"""Frozen synthetic comparison. Baselines get the same request, never expected labels."""

import json
from pathlib import Path
from .institution import evaluate, validate_request, reserve_request
from .proofs import check_proof


def checklist(r):
    """Engineer-authored interval checklist specialized to the declared reserve domain."""
    try:
        validate_request(r)
        if (
            r["model"] != reserve_request()["model"]
            or r["claim"]["predicate"] != "both_nonnegative"
        ):
            return "not_evaluated"
        if r["compute_limit"] < 121 or check_proof(r["proof"])["status"] == "not_evaluated":
            return "not_evaluated"
        lo, hi = -20, 100
        for o in r["observations"]:
            if o["scope"] != r["scope"]:
                continue
            if o["field"] == "total" and o["value"] != 100:
                lo, hi = 1, 0
            elif o["field"] == "b":
                lo, hi = max(lo, o["value"]), min(hi, o["value"])
            elif o["field"] == "b_nonnegative":
                if o["value"]:
                    lo = max(lo, 0)
                else:
                    hi = min(hi, -1)
        return (
            "inconsistent_evidence_or_model"
            if lo > hi
            else "supported"
            if lo >= 0
            else "refuted"
            if hi < 0
            else "underdetermined"
        )
    except (ValueError, KeyError, TypeError):
        return "not_evaluated"


def run():
    cases = json.loads(
        (Path(__file__).resolve().parents[1] / "fixtures/institution_cases.json").read_text()
    )
    rows = []
    checks = []
    for case in cases:
        r = case["request"]
        receipt = evaluate(r)
        result = receipt["result"]
        outputs = {
            "A_proof_promotion": "supported"
            if check_proof(r["proof"])["status"] == "checked"
            else "not_evaluated",
            "B_checklist": checklist(r),
            "C_obligations": result["verdict"],
        }
        rows.append({"id": case["id"], "expected": case["expected"], "outputs": outputs})
        checks.append({
            "id": case["id"],
            "obligation_correct": (result["obligations"][0]["state"] if result["obligations"] else None) == case["expected_obligation"],
            "authorization_correct": result["authorization"] == case["expected_authorization"],
            "reproducible": evaluate(r) == receipt,
            "integrity_failure_detected": "observation integrity" in result["failures"],
        })
    metrics = {}
    for method in rows[0]["outputs"]:
        groups = {
            "supported_acceptance": lambda x: x["expected"] == "supported",
            "correct_refutation": lambda x: x["expected"] == "refuted",
            "correct_abstention": lambda x: (
                x["expected"]
                in ("underdetermined", "not_evaluated", "inconsistent_evidence_or_model")
            ),
            "unsupported_acceptance": lambda x: x["expected"] != "supported",
        }
        metrics[method] = {}
        for name, select in groups.items():
            eligible = [x for x in rows if select(x)]
            count = sum(
                x["outputs"][method] == "supported"
                if name == "unsupported_acceptance"
                else x["outputs"][method] == x["expected"]
                for x in eligible
            )
            metrics[method][name] = {"numerator": count, "denominator": len(eligible)}
    for name in ("obligation_correct", "authorization_correct", "reproducible"):
        metrics["C_obligations"][name] = {"numerator": sum(x[name] for x in checks), "denominator": len(checks)}
    integrity = [x for x in checks if x["id"] == "tampered-evidence"]
    metrics["C_obligations"]["integrity_failures_detected"] = {"numerator": sum(x["integrity_failure_detected"] for x in integrity), "denominator": len(integrity)}
    return {
        "scope": "frozen synthetic verdict comparison; no empirical superiority claim",
        "rows": rows,
        "metrics": metrics,
        "obligation_checks": checks,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
