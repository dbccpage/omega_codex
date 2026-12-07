"""Finite institutional evaluation; local synthetic authority only.

No expression evaluation, global witness registry, network, or external action.
The caller supplies the trusted model/policy separately from proposed receipts.
"""

from copy import deepcopy
from .core import digest

CHECKER = "finite-institution/1"
SCHEMA = "institution-ledger/1"


def require_record(value, fields, label):
    if type(value) is not dict or set(value) != set(fields):
        raise ValueError(label + " schema")


def require_labels(values, label):
    if any(type(v) is not str or not v for v in values):
        raise ValueError(label + " must be nonempty strings")


def validate_scope(scope):
    require_record(scope, ("snapshot", "units", "source", "adapter"), "scope")
    require_labels(scope.values(), "scope")


def reserve_request():
    return {
        "schema": SCHEMA,
        "institution": "board",
        "version": 1,
        "model": {
            "id": "reserves/1",
            "states": [[a, 100 - a] for a in range(121)],
            "assumptions": ["synthetic integer reserves", "0 <= a <= 120", "a+b=100"],
        },
        "claim": {
            "id": "individual-reserves",
            "predicate": "both_nonnegative",
            "question": "Are both reserves nonnegative?",
            "intended_use": "simulated release",
        },
        "scope": {
            "snapshot": "synthetic-1",
            "units": "reserve-unit",
            "source": "synthetic-oracle",
            "adapter": "reserves/1",
        },
        "checker": CHECKER,
        "observations": [],
        "proof": {"theorem": "total_threshold", "premises": []},
        "policy": {
            "version": "policy/1",
            "actor": "reviewer",
            "roles": {"reviewer": "releaser"},
            "required_role": "releaser",
            "action": "simulate_release",
            "enabled": True,
        },
        "waivers": [],
        "compute_limit": 1000,
    }


def observation(request, local_id, field, value):
    body = {"id": local_id, "scope": deepcopy(request["scope"]), "field": field, "value": value}
    return dict(body, sha256=digest(body))


def validate_request(r):
    required = set(reserve_request())
    if type(r) is not dict or set(r) != required or r["schema"] != SCHEMA:
        raise ValueError("unsupported request schema")
    if type(r["version"]) is not int or r["version"] < 1 or not isinstance(r["institution"], str):
        raise ValueError("institution/version")
    require_labels((r["institution"], r["checker"]), "institution/checker")
    if r["checker"] != CHECKER:
        raise ValueError("unsupported checker")
    if type(r["compute_limit"]) is not int or not 0 <= r["compute_limit"] <= 100000:
        raise ValueError("compute limit")
    require_record(r["model"], ("id", "states", "assumptions"), "model")
    require_labels((r["model"]["id"],), "model id")
    if type(r["model"]["assumptions"]) is not list or not r["model"]["assumptions"]:
        raise ValueError("model assumptions required")
    require_labels(r["model"]["assumptions"], "assumptions")
    states = r["model"]["states"]
    if type(states) is not list or len(states) > 10000:
        raise ValueError("model cap")
    if any(
        type(s) is not list or len(s) != 2 or any(type(n) is not int or abs(n) > 1000000 for n in s)
        for s in states
    ):
        raise ValueError("integer reserve pairs required")
    if len({tuple(s) for s in states}) != len(states):
        raise ValueError("duplicate states")
    require_record(r["claim"], ("id", "predicate", "question", "intended_use"), "claim")
    require_labels(r["claim"].values(), "claim")
    if r["claim"]["predicate"] not in ("both_nonnegative", "total_threshold"):
        raise ValueError("unregistered predicate")
    validate_scope(r["scope"])
    if r["scope"]["adapter"] != "reserves/1":
        raise ValueError("unsupported adapter")
    p = r["policy"]
    require_record(p, ("version", "actor", "roles", "required_role", "action", "enabled"), "policy")
    if (
        set(p) != {"version", "actor", "roles", "required_role", "action", "enabled"}
        or type(p["enabled"]) is not bool
        or type(p["roles"]) is not dict
    ):
        raise ValueError("policy")
    if any(type(v) is not str for k, v in p.items() if k not in ("enabled", "roles")) or any(
        type(k) is not str or type(v) is not str for k, v in p["roles"].items()
    ):
        raise ValueError("role labels")
    require_labels((v for k, v in p.items() if k not in ("enabled", "roles")), "policy")
    require_labels((*p["roles"].keys(), *p["roles"].values()), "roles")
    if type(r["observations"]) is not list or len(r["observations"]) > 100:
        raise ValueError("observation cap")
    ids = set()
    for o in r["observations"]:
        require_record(o, ("id", "scope", "field", "value", "sha256"), "observation")
        validate_scope(o["scope"])
        if (
            set(o) != {"id", "scope", "field", "value", "sha256"}
            or type(o["id"]) is not str
            or not o["id"]
            or o["id"] in ids
        ):
            raise ValueError("observation schema/duplicate id")
        ids.add(o["id"])
        if o["sha256"] != digest({k: v for k, v in o.items() if k != "sha256"}):
            raise ValueError("observation integrity")
        if o["field"] not in ("total", "b", "b_nonnegative"):
            raise ValueError("unsupported observation field")
        if type(o["value"]) is not (bool if o["field"] == "b_nonnegative" else int):
            raise ValueError("observation value type")
    if type(r["waivers"]) is not list:
        raise ValueError("waivers")
    for w in r["waivers"]:
        require_record(w, ("obligation", "actor", "reason", "policy_version"), "waiver")
        require_labels(w.values(), "waiver")
        if (
            set(w) != {"obligation", "actor", "reason", "policy_version"}
            or w["obligation"] != "evidence"
            or not w["reason"]
            or w["policy_version"] != p["version"]
            or p["roles"].get(w["actor"]) != p["required_role"]
        ):
            raise ValueError("invalid waiver")


def predicate(name, state):
    a, b = state
    return a >= 0 and b >= 0 if name == "both_nonnegative" else a + b >= 100


def evaluate(r):
    """Produce a finite receipt. Input errors retain an unevaluated verdict."""
    from .proofs import check_proof

    result = {
        "verdict": "not_evaluated",
        "compatible": [],
        "counts": {"true": 0, "false": 0},
        "witnesses": {},
        "failures": [],
        "rejected_observations": [],
        "proof": {"status": "not_evaluated"},
        "authorization": "denied",
        "obligations": [],
    }
    try:
        validate_request(r)
        result["proof"] = check_proof(r["proof"])
        if result["proof"]["status"] == "not_evaluated":
            raise ValueError("proof_checker_unavailable")
        if len(r["model"]["states"]) > r["compute_limit"]:
            raise ValueError("compute_exhausted")
        accepted = []
        for o in r["observations"]:
            if o["scope"] != r["scope"]:
                result["rejected_observations"].append(o["id"])
            else:
                accepted.append(o)
        for s in r["model"]["states"]:
            a, b = s
            values = {"total": a + b, "b": b, "b_nonnegative": b >= 0}
            if all(values[o["field"]] == o["value"] for o in accepted):
                result["compatible"].append(s)
                truth = predicate(r["claim"]["predicate"], s)
                key = "true" if truth else "false"
                result["counts"][key] += 1
                result["witnesses"].setdefault(key, s)
        t, f = result["counts"].values()
        result["verdict"] = (
            "inconsistent_evidence_or_model"
            if t + f == 0
            else "underdetermined"
            if t and f
            else "supported"
            if t
            else "refuted"
        )
        state = "discharged" if t and not f else "failed" if not t else "open"
        if r["waivers"] and state == "open":
            state = "waived"
        result["obligations"] = [
            {
                "id": "evidence",
                "claim": r["claim"]["id"],
                "state": state,
                "reason": "establish target within admitted model",
                "evidence_needed": "matching discriminating observation",
                "checker": r["checker"],
                "role": r["policy"]["required_role"],
                "scope": r["scope"],
            }
        ]
        if result["rejected_observations"]:
            result["obligations"].append(
                {"id": "scope", "state": "open", "reason": "rejected observation scope"}
            )
        p = r["policy"]
        if (
            result["verdict"] == "supported"
            and not result["rejected_observations"]
            and p["enabled"]
            and p["roles"].get(p["actor"]) == p["required_role"]
            and p["action"] == "simulate_release"
        ):
            result["authorization"] = "authorized_simulation"
    except (ValueError, KeyError, TypeError) as e:
        result["verdict"] = "not_evaluated"
        result["authorization"] = "denied"
        result["failures"].append(str(e))
    payload = {"schema": SCHEMA, "request_sha256": digest(r), "checker": CHECKER, "result": result}
    return deepcopy(dict(payload, sha256=digest(payload)))


class Ledger:
    """Append-only event chain. Replay uses a separately supplied trusted genesis.

    Hashes detect alteration against a trusted head; they are not signatures.
    Every input mutation invalidates current evaluation. Transfer is testimony only.
    """

    def __init__(self, request):
        validate_request(request)
        self._initial = deepcopy(request)
        self._request = deepcopy(request)
        self._events = []
        self._evaluation = None

    @property
    def request(self):
        return deepcopy(self._request)

    @property
    def events(self):
        return deepcopy(self._events)

    def append(self, kind, data):
        data = deepcopy(data)
        candidate = self.request
        if kind == "observe":
            candidate["observations"].append(data)
        elif kind == "withdraw":
            if data not in {o["id"] for o in candidate["observations"]}:
                raise ValueError("unknown witness")
            candidate["observations"] = [o for o in candidate["observations"] if o["id"] != data]
        elif kind == "supersede":
            if data["old"] not in {o["id"] for o in candidate["observations"]}:
                raise ValueError("unknown witness")
            candidate["observations"] = [
                o for o in candidate["observations"] if o["id"] != data["old"]
            ] + [data["new"]]
        elif kind == "revise":
            if not data or not set(data) <= {"model", "claim", "checker", "policy", "scope"}:
                raise ValueError("revision fields")
            candidate.update(data)
            candidate["waivers"] = []
        elif kind == "waive":
            candidate["waivers"].append(data)
        elif kind in ("testimony", "interpretation"):
            if type(data) is not dict:
                raise ValueError("event data")
        elif kind == "evaluate":
            from .institution_checker import check

            if not check(candidate, data):
                raise ValueError("invalid evaluation")
        elif kind == "authorize":
            if (
                self._evaluation is None
                or data != self._evaluation["sha256"]
                or self._evaluation["request_sha256"] != digest(candidate)
                or self._evaluation["result"]["authorization"] != "authorized_simulation"
            ):
                raise ValueError("fresh receiving evaluation and mandate required")
        else:
            raise ValueError("unknown event")
        if kind not in ("evaluate", "authorize", "testimony", "interpretation"):
            candidate["version"] += 1
            # Unsupported checker revisions are retained, but cannot be evaluated.
            validation = deepcopy(candidate)
            validation["checker"] = CHECKER
            validate_request(validation)
        previous = self._events[-1]["sha256"] if self._events else digest(self._initial)
        event = {"sequence": len(self._events), "previous": previous, "kind": kind, "data": data}
        event["sha256"] = digest(event)
        self._events.append(event)
        self._request = candidate
        if kind == "evaluate":
            self._evaluation = data
        elif kind != "authorize":
            self._evaluation = None
        return deepcopy(event)

    @classmethod
    def replay(cls, initial, events, trusted_head):
        ledger = cls(initial)
        for e in events:
            if digest(ledger.append(e["kind"], e["data"])) != digest(e):
                raise ValueError("event-chain mismatch")
        head = ledger.events[-1]["sha256"] if ledger.events else digest(initial)
        if head != trusted_head:
            raise ValueError("head mismatch")
        return ledger


def compare(left, right, correspondence):
    """Mapping is admitted, not discovered or authenticated by this function."""
    l = {o["id"]: o for o in left.request["observations"]}
    r = {o["id"]: o for o in right.request["observations"]}
    if (
        not set(correspondence) <= set(l)
        or not set(correspondence.values()) <= set(r)
        or len(set(correspondence.values())) != len(correspondence)
    ):
        raise ValueError("invalid partial correspondence")
    conflicts = [
        a
        for a, b in correspondence.items()
        if any(l[a][k] != r[b][k] for k in ("scope", "field", "value"))
    ]
    return {
        "unmatched_left": sorted(set(l) - set(correspondence)),
        "unmatched_right": sorted(set(r) - set(correspondence.values())),
        "conflicts": conflicts,
        "status": "correspondence_unresolved"
        if conflicts or set(l) != set(correspondence) or set(r) != set(correspondence.values())
        else "matched_within_scope",
        "authority_effect": "None",
    }


def retrospective_breach(obligation, discovery):
    """No hindsight promotion; supplied historical applicability is explicit."""
    if type(obligation) is not dict or type(discovery) is not dict:
        return False
    # Missing values must not establish correspondence via None == None.
    for left, right in (("role", "responsible_role"), ("snapshot", "event_snapshot")):
        if any(type(v) is not str or not v for v in (obligation.get(left), discovery.get(right))):
            return False
    # This bounded reference uses nonnegative integer event ticks, not date inference.
    if any(
        type(v) is not int or v < 0
        for v in (obligation.get("required_by"), discovery.get("event_time"))
    ):
        return False
    return bool(
        obligation
        and obligation.get("applicable") is True
        and obligation.get("capable") is True
        and obligation.get("role") == discovery.get("responsible_role")
        and obligation.get("snapshot") == discovery.get("event_snapshot")
        and obligation.get("required_by") == discovery.get("event_time")
        and discovery.get("checked_violation") is True
    )
