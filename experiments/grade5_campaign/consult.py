"""One operator-selected continuation per leaf in the authoritative spend journal."""

import json
import time

from . import providers
from .packet import digest, encode, source_packet
from .runner import finish, make_request
from .state import begin, incoming, provider_reset, record, require_authority
from .stream_journal import bound_sender


def truncated_request(row, route):
    if (
        row["state"] != "NEEDS_INSPECTION"
        or row["http"] != 200
        or not row["provider_id"]
        or row["charge"] is None
    ):
        raise ValueError("original attempt is not a measured terminal truncation")
    reply = json.loads(row["raw"])
    if (
        reply.get("status") != "incomplete"
        or reply.get("incomplete_details", {}).get("reason") != "max_output_tokens"
        or reply.get("id") != row["provider_id"]
        or not providers.matches_model(route, reply.get("model"))
        or providers.measured_micro_usd(route, reply.get("usage")) != row["charge"]
        or digest(row["raw"]) != row["raw_sha"]
        or digest(row["request"]) != row["prompt_sha"]
    ):
        raise ValueError(
            "require exact model, usage, response ID and max_output_tokens stop"
        )
    return json.loads(row["request"])


def consult(
    db,
    root,
    cache,
    graph,
    jobs,
    keys,
    job,
    origin,
    route_name,
    effort,
    cap,
    limit,
    local=None,
    send=providers.transport,
    catalog=providers.model_catalog,
):
    if send is providers.transport:
        require_authority(db)
    if job not in jobs or job.startswith("PFP-"):
        raise ValueError("consultation needs a mathematical leaf")
    if not (64 <= cap <= 16_384) or not (0 <= limit <= 50_000_000):
        raise ValueError("invalid consultation output or spend cap")
    if db.execute("SELECT 1 FROM consultations WHERE job=?", (job,)).fetchone():
        raise ValueError("one-off consultation already recorded for this leaf")
    previous = db.execute(
        "SELECT * FROM attempts WHERE job=? ORDER BY n DESC LIMIT 1", (job,)
    ).fetchone()
    if previous and (origin is None or previous["n"] != origin):
        raise ValueError(
            "existing attempts: only the latest measured truncation can be continued"
        )
    if origin is not None and previous is None:
        raise ValueError("unknown original attempt")
    if previous and route_name and route_name != previous["route"]:
        raise ValueError("continue the original provider route")
    route = providers.ROUTES[previous["route"] if previous else (route_name or "astra")]
    if effort not in ({"xhigh"} if route.name == "fugu" else {"xhigh", "max"}):
        raise ValueError("effort unsupported on this model")
    if not keys.get(route.name):
        raise ValueError("missing credential for requested route")
    if local is None:
        local = db.execute(
            "SELECT artifact,receipt FROM receipts WHERE job=?", (job,)
        ).fetchone()
    evidence = None
    if local:
        receipt = json.loads(local["receipt"])
        evidence = {
            "receipt": receipt,
            "artifact_sha256": digest(local["artifact"]),
            "artifact_excerpt": local["artifact"].decode()[:4000],
            "complete": len(local["artifact"].decode()) <= 4000,
        }
    cid = db.execute("SELECT v FROM meta WHERE k='campaign_id'").fetchone()[0]
    if previous:
        req = truncated_request(previous, route)
        if cap <= req["max_output_tokens"] and effort == req["reasoning"]["effort"]:
            raise ValueError(
                "select a larger output cap or a different supported reasoning effort"
            )
        baseline = req["metadata"]["contract_sha256"]
        context = json.loads(req["input"])
        context["prior_terminal"] = {
            "attempt": origin,
            "response_id": previous["provider_id"],
            "raw_sha256": previous["raw_sha"],
            "reason": "max_output_tokens",
        }
    else:
        if not evidence or not (
            receipt["remaining"] or receipt["evidence"] == "checked-residual"
        ):
            raise ValueError("a fresh consultation requires a checked local residual")
        parents = incoming(db, jobs[job])
        if parents is None:
            raise ValueError(
                "missing prior task evidence for the frozen source contract"
            )
        packet = source_packet(root, cache, graph, jobs[job])
        wire, baseline = make_request(
            route, job, packet, parents, [], "consult", cap, cid
        )
        req = json.loads(wire)
        context = json.loads(req["input"])
    if evidence:
        context["local_consultation_evidence"] = evidence
    contract = digest(
        encode({"original_contract": baseline, "local_evidence": evidence})
    )
    req.update(
        input=encode(context).decode(),
        reasoning={"effort": effort},
        max_output_tokens=cap,
    )
    req["instructions"] += (
        " Give the shortest checkable derivation you can. Bound the search to one lemma. If a term is missing, identify that exact term immediately."
    )
    req["metadata"] = {
        "task_id": job,
        "stage": "consult",
        "campaign_id": cid,
        "contract_sha256": contract,
        "parent_attempt": str(origin or 0),
    }
    if route.name == "fugu":
        req["stream"] = True
    req["metadata"]["request_binding"] = digest(encode(req))
    wire = encode(req)
    reserve = providers.reserve_micro_usd(route, wire, cap)
    cooldown = provider_reset(db, route.name)
    if cooldown and cooldown > time.time():
        raise ValueError("provider has a recorded Retry-After; resume after its reset")
    if route.model not in catalog(route, keys[route.name]):
        raise ValueError("requested model unavailable in provider catalog")
    db.execute("BEGIN IMMEDIATE")
    try:
        n = begin(db, job, "consult", route, wire, contract, reserve, limit)
        if n is None:
            raise ValueError(
                "consultation would exceed the cumulative OpenAI spend ceiling"
            )
        db.execute("INSERT INTO consultations VALUES(?,?,?)", (job, n, origin))
        db.execute("COMMIT")
    except BaseException:
        db.execute("ROLLBACK")
        raise
    try:
        status, headers, raw = bound_sender(db, n, send)(
            route, keys[route.name], "POST", "/v1/responses", wire
        )
    except Exception as exc:  # noqa: BLE001 -- a sent POST can be ambiguous on any transport failure
        record(db, n, "AMBIGUOUS", reason=type(exc).__name__)
    else:
        finish(db, n, status, headers, raw)
    print("consultation attempt", n, "job", job, "parent", origin, "route", route.name)
    return n
