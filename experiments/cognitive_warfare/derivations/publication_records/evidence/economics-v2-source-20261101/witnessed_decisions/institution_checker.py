"""Independent finite receipt replay. Does not call the receipt producer.

Shares schema validation and the registered Lean checker, not enumeration or verdict
code. The trusted request must arrive separately. Model truth remains an assumption.
"""

from .core import digest
from .institution import validate_request, CHECKER, SCHEMA
from .proofs import check_proof


def check(request, receipt):
    try:
        if type(receipt) is not dict:
            return False
        if set(receipt) != {"schema", "request_sha256", "checker", "result", "sha256"}:
            return False
        if receipt["sha256"] != digest({k: v for k, v in receipt.items() if k != "sha256"}):
            return False
        if (
            receipt["schema"] != SCHEMA
            or receipt["checker"] != CHECKER
            or receipt["request_sha256"] != digest(request)
        ):
            return False
        v = receipt["result"]
        if type(v) is not dict:
            return False
        if set(v) != {
            "verdict",
            "compatible",
            "counts",
            "witnesses",
            "failures",
            "rejected_observations",
            "proof",
            "authorization",
            "obligations",
        }:
            return False
        if (
            type(v["counts"]) is not dict
            or type(v["witnesses"]) is not dict
            or type(v["proof"]) is not dict
            or any(
                type(v[k]) is not list
                for k in ("compatible", "failures", "rejected_observations", "obligations")
            )
        ):
            return False
        for state in v["compatible"] + list(v["witnesses"].values()):
            if type(state) is not list or len(state) != 2 or any(type(n) is not int for n in state):
                return False
        # An unevaluated/error receipt is diagnostic, never an accepted certificate.
        validate_request(request)
        if (
            v["failures"]
            or v["verdict"] == "not_evaluated"
            or len(request["model"]["states"]) > request["compute_limit"]
        ):
            return False
        states = [tuple(s) for s in request["model"]["states"]]
        rejected = []
        for o in request["observations"]:
            if o["scope"] != request["scope"]:
                rejected.append(o["id"])
                continue
            if o["field"] == "total":
                states = [(a, b) for a, b in states if a + b == o["value"]]
            elif o["field"] == "b":
                states = [(a, b) for a, b in states if b == o["value"]]
            else:
                states = [(a, b) for a, b in states if (b >= 0) == o["value"]]
        positive = [
            (a, b)
            for a, b in states
            if (
                min(a, b) >= 0
                if request["claim"]["predicate"] == "both_nonnegative"
                else a + b >= 100
            )
        ]
        positive_set = set(positive)
        negative = [s for s in states if s not in positive_set]
        expected = (
            "inconsistent_evidence_or_model"
            if not states
            else "underdetermined"
            if positive and negative
            else "supported"
            if positive
            else "refuted"
        )
        if v["verdict"] != expected or v["compatible"] != [list(s) for s in states]:
            return False
        if any(type(n) is not int for n in v["counts"].values()) or v["counts"] != {
            "true": len(positive),
            "false": len(negative),
        }:
            return False
        witnesses = {k: list(xs[0]) for k, xs in (("true", positive), ("false", negative)) if xs}
        if v["witnesses"] != witnesses or v["rejected_observations"] != rejected:
            return False
        proof = check_proof(request["proof"])
        if proof["status"] == "not_evaluated" or v["proof"] != proof:
            return False
        p = request["policy"]
        auth = (
            expected == "supported"
            and not rejected
            and p["enabled"]
            and p["roles"].get(p["actor"]) == p["required_role"]
            and p["action"] == "simulate_release"
        )
        if v["authorization"] != ("authorized_simulation" if auth else "denied"):
            return False
        state = (
            "discharged"
            if expected == "supported"
            else "failed"
            if expected in ("refuted", "inconsistent_evidence_or_model")
            else "waived"
            if request["waivers"]
            else "open"
        )
        obligations = [
            {
                "id": "evidence",
                "claim": request["claim"]["id"],
                "state": state,
                "reason": "establish target within admitted model",
                "evidence_needed": "matching discriminating observation",
                "checker": CHECKER,
                "role": p["required_role"],
                "scope": request["scope"],
            }
        ]
        if rejected:
            obligations.append(
                {"id": "scope", "state": "open", "reason": "rejected observation scope"}
            )
        return v["obligations"] == obligations
    except (KeyError, TypeError, ValueError, IndexError):
        return False
