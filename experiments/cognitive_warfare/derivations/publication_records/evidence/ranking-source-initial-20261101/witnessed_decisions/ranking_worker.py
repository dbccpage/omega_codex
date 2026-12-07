"""Stateless numeric ranker. Run via python -I; no oracle or task-table API."""

import json
import sys
import time


def rank(payload):
    if set(payload) != {"method", "weights", "candidates"}:
        raise ValueError("rank request schema")
    method, weights, candidates = (
        payload["method"],
        payload["weights"],
        payload["candidates"],
    )
    if method not in ("fixed", "cheapest", "learned") or len(weights) != 6:
        raise ValueError("rank method/weights")
    if not 1 <= len(candidates) <= 5 or len({c["id"] for c in candidates}) != len(
        candidates
    ):
        raise ValueError("candidate cap/identity")
    for candidate in candidates:
        if set(candidate) != {"id", "features"} or len(candidate["features"]) != 6:
            raise ValueError("candidate schema")
        if any(
            type(x) not in (float, int) or not 0 <= x <= 1
            for x in candidate["features"]
        ):
            raise ValueError("public feature range")
    if any(type(w) not in (float, int) or not -100 < w < 100 for w in weights):
        raise ValueError("weight range")

    def score(c):
        if method == "learned":
            return sum(w * x for w, x in zip(weights, c["features"])), c["id"]
        return (c["features"][1] if method == "cheapest" else 0), c["id"]

    return [c["id"] for c in sorted(candidates, key=score)]


if __name__ == "__main__":
    print('{"ready":true}', flush=True)
    for line in sys.stdin:
        started = time.process_time_ns()
        try:
            order = rank(json.loads(line))
            reply = {"order": order, "worker_cpu_ns": time.process_time_ns() - started}
        except (ValueError, TypeError, KeyError) as error:
            reply = {"error": str(error)}
        print(json.dumps(reply, allow_nan=False, separators=(",", ":")), flush=True)
