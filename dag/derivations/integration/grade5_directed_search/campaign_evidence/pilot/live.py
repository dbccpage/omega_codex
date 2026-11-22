"""Four once-only Sol requests. Acquisition and host-side semantic scoring are separate."""

import argparse
import json
import sys
import time
from urllib.parse import quote
from contextlib import closing
from pathlib import Path

if __package__:
    from .pilot import HERE, binding, canonical, case_rows, object_without_duplicates, prompt, verdict
else:
    from pilot import HERE, binding, canonical, case_rows, object_without_duplicates, prompt, verdict

ROOT = HERE.parents[5]
sys.path.insert(0, str(ROOT))
from grade5_campaign import providers
from grade5_campaign.packet import digest, get_graph
from grade5_campaign.state import authoritative_db, begin, exclusive, open_db, provider_reset, record, require_authority, used

JOB = "PFP-F/05-C"
ROUTE = providers.ROUTES["sol"]
OUTPUT_CAP = 2048
BUDGET = 50_000_000  # micro-USD, cumulative over both paid providers in this journal
ARMS = (("R", False), ("R", True), ("S", True), ("S", False))


def request(db, case, guarded):
    rows = case_rows(case)
    trial = "guard" if guarded else "baseline"
    stage = f"pilot-{case}-{trial}"
    contract = binding(rows)
    text = prompt(rows, guarded) + "\n"
    campaign = db.execute("SELECT v FROM meta WHERE k='campaign_id'").fetchone()[0]
    wire = canonical({
        "model": ROUTE.model, "reasoning": {"effort": "xhigh"}, "service_tier": "default",
        "max_output_tokens": OUTPUT_CAP, "input": text, "store": True,
        "metadata": {"campaign_id": campaign, "stage": stage,
                     "contract_sha256": contract, "input_sha256": digest(text.encode())},
    })
    return stage, contract, wire


def known_attempt(db, stage, contract, wire):
    rows = list(db.execute("SELECT * FROM attempts WHERE job=? AND stage=?", (JOB, stage)))
    if len(rows) > 1 or (rows and (
        rows[0]["request"] != wire or rows[0]["contract_sha"] != contract
        or rows[0]["prompt_sha"] != digest(wire) or rows[0]["route"] != ROUTE.name
    )):
        raise ValueError(f"attempt changed or duplicated: {stage}")
    return rows[0] if rows else None


def verify_pins():
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split(None, 1)
        if digest((HERE / name.strip()).read_bytes()) != expected:
            raise ValueError(f"fixture or checker changed: {name}")


def collect_input_items(db, key, send):
    # This read-only provider retrieval never resends a model request.
    db.execute("CREATE TABLE IF NOT EXISTS coverage_pilot_loads (attempt INTEGER PRIMARY KEY, raw BLOB NOT NULL)")
    for row in db.execute("SELECT * FROM attempts WHERE job=? AND state='PILOT_ACQUIRED'", (JOB,)).fetchall():
        if not row["provider_id"] or db.execute("SELECT 1 FROM coverage_pilot_loads WHERE attempt=?", (row["n"],)).fetchone():
            continue
        path = "/v1/responses/" + quote(row["provider_id"], safe="") + "/input_items"
        try:
            status, headers, raw = send(ROUTE, key, "GET", path)
        except (OSError, TimeoutError):
            continue
        if status == 429:
            reset = providers.retry_after(headers, raw)
            db.execute("UPDATE attempts SET retry_at=MAX(COALESCE(retry_at,0),?) WHERE n=?", (reset, row["n"]))
            return
        if status == 200:
            db.execute("INSERT OR IGNORE INTO coverage_pilot_loads VALUES (?,?)", (row["n"], raw))


def echoed_input_sha(raw):
    if raw is None:
        return None
    try:
        result = json.loads(raw)
        if result.get("has_more") is not False or len(result["data"]) != 1:
            return None
        item = result["data"][0]
        if item.get("role") != "user" or item.get("type") != "message" or len(item["content"]) != 1:
            return None
        part = item["content"][0]
        return digest(part["text"].encode()) if part.get("type") == "input_text" else None
    except (TypeError, ValueError, AttributeError, KeyError):
        return None


def openai_ready(db):
    reset = provider_reset(db, ROUTE.name)
    if reset and reset > time.time():
        print("OpenAI Retry-After active until", reset)
        return False
    return True


def mark_interrupted(db):
    # The caller holds the sole dispatch lock. A prior process may have died
    # after POST and before saving its response. Retain that reservation.
    db.execute("UPDATE attempts SET state='AMBIGUOUS',reason='interrupted pilot send' "
               "WHERE job=? AND state='SENT'", (JOB,))


def acquire(db, key, send=providers.transport):
    if send is providers.transport:
        require_authority(db)
    mark_interrupted(db)
    if not openai_ready(db):
        return
    for case, guarded in ARMS:
        stage, contract, wire = request(db, case, guarded)
        prior = known_attempt(db, stage, contract, wire)
        if prior:
            print(stage, prior["state"], "already reserved")
            continue
        reserve = providers.reserve_micro_usd(ROUTE, wire, OUTPUT_CAP)
        n = begin(db, JOB, stage, ROUTE, wire, contract, reserve, BUDGET)
        if n is None:
            print(stage, "BUDGET_EXHAUSTED")
            break
        try:
            status, headers, raw = send(ROUTE, key, "POST", "/v1/responses", wire)
        except (TimeoutError, OSError) as exc:
            record(db, n, "AMBIGUOUS", reason=type(exc).__name__)
            print(stage, "AMBIGUOUS")
            continue
        if status == 429:
            # An arm has one POST. Other OpenAI attempts must honor this reset.
            reset = providers.retry_after(headers, raw)
            record(db, n, "RATE_LIMIT_EXHAUSTED", raw, status, 0,
                   reason="single pilot request throttled", retry_at=reset)
            print(stage, "RATE_LIMIT_EXHAUSTED", reset)
            return
        if status != 200:
            rejected = status in (400, 401, 402, 403, 404, 413, 422)
            state = "REJECTED" if rejected else "AMBIGUOUS"
            record(db, n, state, raw, status, 0 if rejected else None, "provider response")
            print(stage, state, status)
            if status in (401, 402, 403):
                break
            continue
        try:
            obj = json.loads(raw)
            charge = providers.measured_micro_usd(ROUTE, obj.get("usage"))
            response_id = obj.get("id")
        except (ValueError, AttributeError):
            charge, response_id = None, None
        record(db, n, "PILOT_ACQUIRED", raw, status, charge, response_id=response_id)
        print(stage, "PILOT_ACQUIRED", n)
    collect_input_items(db, key, send)
    print("cumulative_openai_micro_usd_measured_or_reserved", used(db))


def envelope_matches(envelope, wire, rid):
    return (isinstance(envelope, dict) and isinstance(rid, str) and bool(rid)
            and envelope.get("id") == rid and envelope.get("status") == "completed"
            and providers.matches_model(ROUTE, envelope.get("model"))
            and envelope.get("metadata") == wire["metadata"]
            and envelope.get("service_tier", "default") == wire["service_tier"]
            and isinstance(envelope.get("reasoning", {}), dict)
            and envelope.get("reasoning", {}).get("effort", "xhigh") == wire["reasoning"]["effort"])


def recover_pilot(db, attempt_row, rid, response_bytes, headers):
    """Attach one retrieved response to its exact pending request. No POST."""
    for case, guarded in ARMS:
        stage, contract, wire = request(db, case, guarded)
        if attempt_row["stage"] == stage:
            break
    else:
        raise ValueError("unknown pilot stage")
    current = known_attempt(db, stage, contract, wire)
    if (attempt_row["job"] != JOB or current is None or current["n"] != attempt_row["n"]
            or current["state"] not in ("SENT", "AMBIGUOUS")
            or current["provider_id"] not in (None, rid)):
        raise ValueError("require the matching pending pilot attempt")
    obj = json.loads(response_bytes, object_pairs_hook=object_without_duplicates)
    if not envelope_matches(obj, json.loads(wire), rid):
        raise ValueError("retrieved response does not match the completed pilot request")
    charge = providers.measured_micro_usd(ROUTE, obj.get("usage"))
    record(db, current["n"], "PILOT_ACQUIRED", response_bytes, 200, charge, response_id=rid)


def score_one(row, case, guarded, load_receipt=None, grade=verdict):
    wire = json.loads(row["request"])
    if row["prompt_sha"] != digest(row["request"]) or row["raw_sha"] != digest(row["raw"]):
        raise ValueError("recorded hash mismatch")
    input_sha = digest(wire["input"].encode())
    if input_sha != wire["metadata"]["input_sha256"]:
        raise ValueError("loaded input hash mismatch")
    echoed = echoed_input_sha(load_receipt)
    result = {"reported_input_sha256": echoed, "provider_input_verified": echoed == input_sha,
              "input_items_sha256": digest(load_receipt) if load_receipt else None,
              "actual_model": None, "reported_effort": None, "stage": row["stage"], "attempt": row["n"], "case_sha256": row["contract_sha"],
              "guard": guarded, "model": wire["model"], "effort": wire["reasoning"]["effort"],
              "input_sha256": input_sha, "response_sha256": row["raw_sha"],
              "usage": None, "provider_id": row["provider_id"],
              "answer_sha256": None, "verdict": "INVALID_PACKET"}
    try:
        envelope = json.loads(row["raw"], object_pairs_hook=object_without_duplicates)
        result["usage"] = envelope.get("usage")
        result["actual_model"] = envelope.get("model")
        result["reported_effort"] = (envelope.get("reasoning") or {}).get("effort")
        if not envelope_matches(envelope, wire, row["provider_id"]):
            return result
        texts = [part["text"] for item in envelope["output"] if item.get("type") == "message"
                 and item.get("role") == "assistant" for part in item["content"] if part.get("type") == "output_text"]
        if len(texts) != 1:
            return result
        result["answer_sha256"] = digest(texts[0].encode())
        answer = json.loads(texts[0], object_pairs_hook=object_without_duplicates)
        result["verdict"] = "FINITE_CHECKED" if grade(case_rows(case), answer) else "REJECTED"
    except (ValueError, AttributeError, KeyError, TypeError):
        pass
    return result


def score(db):
    db.execute("CREATE TABLE IF NOT EXISTS coverage_pilot_scores (attempt INTEGER PRIMARY KEY, result TEXT NOT NULL)")
    db.execute("CREATE TABLE IF NOT EXISTS coverage_pilot_loads (attempt INTEGER PRIMARY KEY, raw BLOB NOT NULL)")
    for case, guarded in ARMS:
        stage, contract, wire = request(db, case, guarded)
        row = known_attempt(db, stage, contract, wire)
        if row is None or row["state"] != "PILOT_ACQUIRED":
            print(stage, row["state"] if row else "UNSENT")
            continue
        load = db.execute("SELECT raw FROM coverage_pilot_loads WHERE attempt=?", (row["n"],)).fetchone()
        result = canonical(score_one(row, case, guarded, load[0] if load else None)).decode()
        previous = db.execute("SELECT result FROM coverage_pilot_scores WHERE attempt=?", (row["n"],)).fetchone()
        if previous:
            old = json.loads(previous[0])
            # Older scores copied the then-current charge into the semantic
            # receipt. Accounting lives on the attempt and can be repriced.
            old.pop("micro_usd", None)
            fresh = json.loads(result)
            # A later successful input-items GET may fill this corroborating evidence.
            evidence = {"reported_input_sha256", "provider_input_verified", "input_items_sha256"}
            if canonical(old) != canonical(fresh):
                if old["input_items_sha256"] or canonical({k:v for k,v in old.items() if k not in evidence}) != canonical({
                        k:v for k,v in fresh.items() if k not in evidence}):
                    raise ValueError("score changed under the pinned oracle")
            if previous[0] != result:
                db.execute("UPDATE coverage_pilot_scores SET result=? WHERE attempt=?", (result, row["n"]))
        else:
            db.execute("INSERT OR IGNORE INTO coverage_pilot_scores VALUES (?,?)", (row["n"], result))
        # Display the current meter beside this receipt without freezing its tariff.
        print(canonical({**json.loads(result), "micro_usd": row["charge"]}).decode())


def pilot_status(db):
    """Read-only count of four distinct arms whose saved decisions replay."""
    counts = dict(expected=len(ARMS), acquired=0, scored=0, input_verified=0, baseline_pass=0, guard_pass=0)
    tables = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    for case, guarded in ARMS:
        row = known_attempt(db, *request(db, case, guarded))
        if row is None or row["state"] != "PILOT_ACQUIRED":
            continue
        counts["acquired"] += 1
        if "coverage_pilot_scores" not in tables:
            continue
        saved = db.execute("SELECT result FROM coverage_pilot_scores WHERE attempt=?", (row["n"],)).fetchone()
        if saved is None:
            continue
        load = None
        if "coverage_pilot_loads" in tables:
            load = db.execute("SELECT raw FROM coverage_pilot_loads WHERE attempt=?", (row["n"],)).fetchone()
        persisted = json.loads(saved[0], object_pairs_hook=object_without_duplicates)
        persisted.pop("micro_usd", None)
        # A GET can land after a score was saved. Count only input evidence
        # bound to this saved score until the standalone scorer refreshes it.
        saved_load = load[0] if load and persisted["input_items_sha256"] else None
        replay = score_one(row, case, guarded, saved_load)
        if canonical(persisted) != canonical(replay):
            raise ValueError("pilot score failed offline replay")
        counts["scored"] += 1
        if replay["provider_input_verified"]:
            counts["input_verified"] += 1
            if replay["verdict"] == "FINITE_CHECKED":
                counts["guard_pass" if guarded else "baseline_pass"] += 1
    return counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("acquire", "score"))
    p.add_argument("--state-dir", type=Path, required=True, help="existing main campaign journal directory")
    p.add_argument("--env-file", type=Path)
    args = p.parse_args()
    verify_pins()
    journal = args.state_dir / "journal.sqlite"
    if not journal.is_file():
        p.error("existing campaign journal required")
    sha, _, _ = get_graph(ROOT)
    if args.action == "score":
        # A private snapshot can replay and store its own semantic scores.
        with exclusive(args.state_dir), closing(open_db(journal, sha)) as db:
            score(db)
        return
    with authoritative_db(journal, sha) as db, exclusive(args.state_dir):
        mark_interrupted(db)
        if not openai_ready(db):
            return
        key = providers.credentials([args.env_file] if args.env_file else [ROOT / ".ENV", ROOT / ".env"])["sol"]
        if not key or ROUTE.model not in providers.model_catalog(ROUTE, key):
            raise ValueError("existing Sol credential and model access required")
        acquire(db, key)


if __name__ == "__main__":
    main()
