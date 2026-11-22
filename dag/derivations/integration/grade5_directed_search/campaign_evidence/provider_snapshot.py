"""Print shareable accounting from a campaign journal. Keep raw replies private."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sqlite3


MODELS = {"sol": "gpt-6.2-sol", "astra": "gpt-6.2-astra", "fugu": "fugu-ultra-v2.0"}
PILOT_STAGES = {"pilot-R-baseline", "pilot-R-guard", "pilot-S-baseline", "pilot-S-guard"}
STAGES = {"propose", "challenge", "repair", "consult"} | PILOT_STAGES
STATES = {"SENT", "AMBIGUOUS", "CANDIDATE", "NEEDS_INSPECTION", "THROTTLED",
          "RATE_LIMIT_EXHAUSTED", "REJECTED", "PILOT_ACQUIRED"}
PROVIDER_STATUSES = {"completed", "failed", "incomplete", "cancelled", "in_progress", "queued"}
STOP_REASONS = {"max_output_tokens", "content_filter"}
TOKEN_KEYS = ("input_tokens", "output_tokens", "total_tokens")
INPUT_KEYS = ("cached_tokens", "cache_write_tokens", "orchestration_input_tokens",
              "orchestration_input_cached_tokens")
OUTPUT_KEYS = ("reasoning_tokens", "orchestration_output_tokens")


def object_value(value):
    return value if isinstance(value, dict) else {}


def json_object(raw):
    try:
        return object_value(json.loads(raw))
    except (TypeError, ValueError):
        return {}


def public_code(value, allowed):
    return value if isinstance(value, str) and value in allowed else None


def public_digest(value):
    return value if isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) else None


def nonnegative(value):
    return type(value) is int and value >= 0


def token_counts(usage, keys):
    return {key: usage[key] for key in keys if nonnegative(usage.get(key))}


def returned_model(value, requested, route):
    if requested and isinstance(value, str):
        if value == requested:
            return value
        if route in {"astra", "sol"} and re.fullmatch(re.escape(requested) + r"-\d{4}-\d{2}-\d{2}", value, re.ASCII):
            return value
    return None


def public_score(n, raw, by_attempt):
    source = json_object(raw)
    attempt = by_attempt.get(n)
    if (attempt is None or type(source.get("attempt")) is not int or source["attempt"] != n
            or attempt["job"] != "PFP-F/05-C" or attempt["state"] != "PILOT_ACQUIRED"
            or attempt["stage"] not in PILOT_STAGES or source.get("stage") != attempt["stage"]
            or source.get("guard") is not attempt["stage"].endswith("-guard")
            or source.get("case_sha256") != attempt["contract_sha256"]):
        raise ValueError("invalid pilot score binding")
    verdict = public_code(source.get("verdict"), {"FINITE_CHECKED", "REJECTED", "INVALID_PACKET"})
    input_digest = public_digest(source.get("input_sha256"))
    answer_digest = public_digest(source.get("answer_sha256"))
    if verdict is None or input_digest is None or (verdict != "INVALID_PACKET" and answer_digest is None):
        raise ValueError("invalid pilot score receipt")
    return {"attempt": n, "stage": attempt["stage"], "guard": source["guard"],
            "case_sha256": attempt["contract_sha256"], "verdict": verdict,
            "provider_input_verified": source.get("provider_input_verified") is True,
            "input_sha256": input_digest, "answer_sha256": answer_digest}


def snapshot(path):
    with sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True) as db:
        db.row_factory = sqlite3.Row
        db.execute("BEGIN")
        rows = list(db.execute("SELECT * FROM attempts ORDER BY n"))
        graph = db.execute("SELECT v FROM meta WHERE k='graph'").fetchone()
        has_scores = db.execute("SELECT 1 FROM sqlite_master WHERE name='coverage_pilot_scores'").fetchone()
        scores = list(db.execute("SELECT attempt, result FROM coverage_pilot_scores ORDER BY attempt")) if has_scores else []

    if graph is None or public_digest(graph[0]) is None:
        raise ValueError("invalid graph binding in campaign journal")
    graph_file = Path(__file__).resolve().parents[1] / "jobs.json"
    jobs = {job["id"] for job in json.loads(graph_file.read_bytes())["jobs"]} | {"PFP-F/05-C"}
    attempts = {}
    settled = pending = 0
    for row in rows:
        n = row["n"]
        if (not nonnegative(n) or row["job"] not in jobs or row["route"] not in MODELS
                or row["stage"] not in STAGES or row["state"] not in STATES
                or public_digest(row["contract_sha"]) is None):
            raise ValueError("invalid campaign attempt metadata")
        request = json_object(row["request"])
        if hashlib.sha256(row["request"]).hexdigest() != row["prompt_sha"]:
            raise ValueError(f"request binding failed on attempt {n}")
        raw = row["raw"]
        if raw is None:
            if row["raw_sha"] is not None:
                raise ValueError(f"missing response on attempt {n}")
        elif hashlib.sha256(raw).hexdigest() != row["raw_sha"]:
            raise ValueError(f"response binding failed on attempt {n}")
        response = json_object(raw)
        route = row["route"]
        requested = public_code(request.get("model"), {MODELS[route]})
        effort = public_code(object_value(request.get("reasoning")).get("effort"), {"xhigh", "max"})
        status = public_code(response.get("status"), PROVIDER_STATUSES)
        details = object_value(response.get("incomplete_details"))
        usage = object_value(response.get("usage"))
        http = row["http"]
        result = {
            "attempt": n, "job": row["job"], "stage": row["stage"], "route": route,
            "model_requested": requested, "model_returned": returned_model(response.get("model"), requested, route),
            "effort": effort, "state": row["state"],
            "http_status": http if type(http) is int and 100 <= http <= 599 else None,
            "provider_status": status, "stop_reason": public_code(details.get("reason"), STOP_REASONS) if status == "incomplete" else None,
            "request_sha256": row["prompt_sha"], "contract_sha256": row["contract_sha"],
            "response_sha256": row["raw_sha"], "usage": token_counts(usage, TOKEN_KEYS),
            "input_token_details": token_counts(object_value(usage.get("input_tokens_details")), INPUT_KEYS),
            "output_token_details": token_counts(object_value(usage.get("output_tokens_details")), OUTPUT_KEYS),
        }
        if route in {"sol", "astra"}:
            if row["charge"] is None:
                if not nonnegative(row["reserve"]):
                    raise ValueError(f"invalid reserve on attempt {n}")
                pending += row["reserve"]
                result["held_micro_usd"] = row["reserve"]
            else:
                if not nonnegative(row["charge"]):
                    raise ValueError(f"invalid charge on attempt {n}")
                settled += row["charge"]
                result["metered_micro_usd"] = row["charge"]
        if row["stage"] == "challenge" and row["state"] == "CANDIDATE":
            verdict = public_code(json_object(row["answer"]).get("verdict"), {"pass", "repair", "residual"})
            if verdict:
                result["candidate_verdict"] = verdict
        attempts[n] = result
    return {"as_of_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "job_graph_sha256": graph[0],
            "openai_limit_micro_usd": 50_000_000, "openai_metered_micro_usd": settled,
            "openai_unsettled_hold_micro_usd": pending, "attempts": list(attempts.values()),
            "held_out_pilot": [public_score(n, raw, attempts) for n, raw in scores]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("journal", type=Path)
    args = parser.parse_args()
    print(json.dumps(snapshot(args.journal), indent=2, ensure_ascii=False))
