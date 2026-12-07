"""Independent replay: no import or invocation of the optimizing solver.

Caller supplies the trusted fixture, budget, and observation journal separately.
This checks conditional feasibility/cost, not global optimality or empirical truth.
"""
import hashlib
import json


def check(fixture, receipt, budget, target="action"):
    def need(condition):
        if not condition:
            raise ValueError("receipt verification failed")

    expected_hash = hashlib.sha256(json.dumps(fixture, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    need(receipt["version"] == 1 and receipt["fixture_sha256"] == expected_hash)
    need(receipt["assumptions"] == fixture["assumptions"])
    need(type(budget) is int and budget >= 0 and receipt["budget"] == budget)
    need(target in ("action", "identity") and receipt["target"] == target)
    need(bool(fixture["models"]) and len(set(fixture["models"])) == len(fixture["models"]))
    need(set(fixture["actions"]) == set(fixture["models"]))
    for test in fixture["tests"].values():
        need(type(test["cost"]) is int and test["cost"] > 0)
        need(set(test["outcomes"]) == set(fixture["models"]))

    def allowed(k):
        return {a for a in fixture["actions"][k[0]] if all(a in fixture["actions"][m] for m in k)}

    if receipt["status"] == "impossible":
        k = receipt["certificate"]
        need(bool(k) and len(set(k)) == len(k) and set(k) <= set(fixture["models"]))
        need(not allowed(k) if target == "action" else len(k) > 1)
        for test in fixture["tests"].values():
            need(len({test["outcomes"][m] for m in k}) == 1)
        return True

    def walk(node, k, used):
        if "test" not in node:
            need(node["models"] == k)  # exact residual, including every compatible model
            need(node["action"] in allowed(k) if target == "action" else len(k) == 1 and node["action"] is None)
            return 0
        t = node["test"]
        need(t in fixture["tests"] and t not in used)
        test = fixture["tests"][t]
        outcomes = {test["outcomes"][m] for m in k}
        need(len(outcomes) > 1 and set(node["children"]) == outcomes)
        return test["cost"] + max(walk(node["children"][o],
            [m for m in k if test["outcomes"][m] == o], used | {t}) for o in outcomes)

    cost = walk(receipt["tree"], fixture["models"], set())
    need(type(receipt["worst_cost"]) is int and receipt["worst_cost"] == cost)
    need(receipt["status"] == ("certified" if cost <= budget else "unresolved_budget"))
    return True


def replay(fixture, receipt, journal, mandate, budget, target="action"):
    check(fixture, receipt, budget, target)
    if receipt["status"] != "certified":
        raise ValueError("only certified plans can be executed")
    node, spent = receipt["tree"], 0
    for observation in journal:
        if "test" not in node or observation["test"] != node["test"]:
            raise ValueError("observation does not match policy")
        t = fixture["tests"][node["test"]]
        if observation["context"] != fixture["context"] or observation["source"] != "synthetic-oracle-v1":
            raise ValueError("untrusted context or source")
        if observation["outcome"] not in node["children"]:
            raise ValueError("outcome outside model family")
        spent += t["cost"]
        node = node["children"][observation["outcome"]]
    if "test" in node:
        return {"status": "pending_observation", "spent": spent}
    authorized = node["action"] in mandate if target == "action" else False
    return {"status": "action_authorized" if authorized else "no_action_mandate",
            "action": node["action"], "residual_models": node["models"], "spent": spent}
