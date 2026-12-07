"""Controlled synthetic computational accounting, not measured institutional economics."""

import json
import platform
import time
from .institution import reserve_request, observation, evaluate
from .institution_checker import check
from .comparison import checklist
from .proofs import check_proof


def run():
    start = time.perf_counter()
    proof = check_proof({"theorem": "total_threshold", "premises": []})
    if proof["status"] != "checked":
        raise RuntimeError("proof preparation unavailable")
    preparation = time.perf_counter() - start
    rows = []
    for a in range(121):
        # Only the harness knows the state; evaluators see the declared observations.
        b = 100 - a
        expected = "supported" if b >= 0 else "refuted"
        for method in ("full_information", "compressed_with_repair", "executable_obligations"):
            r = reserve_request()
            r["observations"] = [observation(r, "total", "total", 100)]
            t = time.perf_counter()
            if method == "executable_obligations":
                initial = evaluate(r)
                if initial["result"]["verdict"] != "underdetermined":
                    raise AssertionError("initial condition")
            elif method == "compressed_with_repair":
                if checklist(r) != "underdetermined":
                    raise AssertionError("initial condition")
            r["observations"].append(
                observation(
                    r,
                    "repair",
                    "b" if method == "full_information" else "b_nonnegative",
                    b if method == "full_information" else b >= 0,
                )
            )
            if method == "executable_obligations":
                output = evaluate(r)
                verdict = output["result"]["verdict"]
            else:
                verdict = checklist(r)
                output = {"verdict": verdict}
            compute = time.perf_counter() - t
            t = time.perf_counter()
            verified = check(r, output) if method == "executable_obligations" else None
            verification = time.perf_counter() - t if verified is not None else None
            if verdict != expected or verified is False:
                raise AssertionError((a, method))
            rows.append(
                {
                    "state_index": a,
                    "method": method,
                    "expected": expected,
                    "verdict": verdict,
                    "acquisition_units_stipulated": 2,
                    "compute_seconds": compute,
                    "verification_seconds": verification,
                    "retained_json_bytes": len(
                        json.dumps({"input": r, "output": output}, sort_keys=True).encode()
                    ),
                }
            )
    summaries = {}
    for method in sorted({x["method"] for x in rows}):
        group = [x for x in rows if x["method"] == method]
        summaries[method] = {
            "correct": sum(x["verdict"] == x["expected"] for x in group),
            "cases": len(group),
            "acquisition_units_stipulated": sum(x["acquisition_units_stipulated"] for x in group),
            "compute_seconds": sum(x["compute_seconds"] for x in group),
            "verification_seconds": sum(x["verification_seconds"] or 0 for x in group),
            "retained_json_bytes": sum(x["retained_json_bytes"] for x in group),
        }
    return {
        "scope": "synthetic exhaustive domain; no physical acquisition, monetary price, incentive or welfare estimate",
        "platform": platform.platform(),
        "processor": platform.processor(),
        "python": platform.python_version(),
        "shared_lean_preparation_seconds": preparation,
        "payer_allocation_stipulated": {
            "acquisition": "collector",
            "compute": "operator",
            "verification": "reviewer",
            "storage": "institution",
        },
        "interpretation": "All methods get identical public model and total; full information buys invertible total+B, both repair methods buy the same Boolean. Receipt storage/verification adds work; no accuracy superiority observed.",
        "summary": summaries,
        "rows": rows,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
