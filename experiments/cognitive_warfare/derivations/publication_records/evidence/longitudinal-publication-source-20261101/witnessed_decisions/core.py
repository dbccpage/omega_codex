"""Exact, exponential finite oracles. Costs are positive integer observation units."""
from functools import lru_cache
from itertools import combinations, product
import hashlib
import json


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def validate(f):
    models = f["models"]
    if not models or len(models) > 12 or len(set(models)) != len(models):
        raise ValueError("require 1..12 unique models")
    if any(not isinstance(m, str) for m in models):
        raise ValueError("model IDs must be strings")
    if set(f["actions"]) != set(models) or not f["assumptions"]:
        raise ValueError("complete action table and assumptions required")
    if any(not isinstance(a, list) or any(not isinstance(x, str) for x in a)
           or len(set(a)) != len(a) for a in f["actions"].values()):
        raise ValueError("action sets must be unique string lists")
    if len(f["tests"]) > 10:
        raise ValueError("reference oracle supports at most 10 tests")
    for t in f["tests"].values():
        if type(t["cost"]) is not int or t["cost"] <= 0:
            raise ValueError("positive integer costs required")
        if set(t["outcomes"]) != set(models) or any(type(x) is not str for x in t["outcomes"].values()):
            raise ValueError("total deterministic string outcome table required")


def common(f, models):
    return set.intersection(*(set(f["actions"][m]) for m in models)) if models else set()


def fibers(mapping):
    return [tuple(p for p in mapping if mapping[p] == d) for d in sorted(set(mapping.values()))]


def sufficient(mapping, actions):
    return all(set.intersection(*(set(actions[p]) for p in k)) for k in fibers(mapping))


def query_sufficient(mapping, query):
    return all(len({query[p] for p in k}) == 1 for k in fibers(mapping))


def conflicts(f):
    edges = []
    for n in range(1, len(f["models"]) + 1):
        for k in combinations(f["models"], n):
            if not common(f, k) and not any(set(e) <= set(k) for e in edges):
                edges.append(k)
    return edges


def terminal(f, k, target):
    return bool(common(f, k)) if target == "action" else len(k) == 1


def impossible_class(f, target):
    """A conflicting full-test signature class is a separate impossibility witness."""
    groups = {}
    for m in f["models"]:
        signature = tuple(t["outcomes"][m] for t in f["tests"].values())
        groups.setdefault(signature, []).append(m)
    return next((k for k in groups.values() if not terminal(f, k, target)), None)


def solve(f, budget, target="action"):
    validate(f)
    if target not in ("action", "identity") or type(budget) is not int or budget < 0:
        raise ValueError("invalid target or path budget")
    receipt = {"version": 1, "fixture_sha256": digest(f), "assumptions": f["assumptions"],
               "target": target, "budget": budget, "replay": "python -m witnessed_decisions.demo"}
    bad = impossible_class(f, target)
    if bad is not None:
        return dict(receipt, status="impossible", certificate=bad)

    @lru_cache(None)
    def visit(k, remaining):
        if terminal(f, k, target):
            action = sorted(common(f, k))[0] if target == "action" else None
            return 0, {"models": list(k), "action": action}
        candidates = []
        for name in remaining:
            test = f["tests"][name]
            outcomes = sorted({test["outcomes"][m] for m in k})
            if len(outcomes) < 2:
                continue
            rest = tuple(t for t in remaining if t != name)
            children = {o: visit(tuple(m for m in k if test["outcomes"][m] == o), rest) for o in outcomes}
            cost = test["cost"] + max(v[0] for v in children.values())
            candidates.append((cost, name, {"test": name, "children": {o: v[1] for o, v in children.items()}}))
        if not candidates:
            raise RuntimeError("signature certificate and recurrence disagree")
        best = min(candidates, key=lambda x: (x[0], x[1]))
        return best[0], best[2]

    cost, tree = visit(tuple(f["models"]), tuple(sorted(f["tests"])))
    return dict(receipt, status="certified" if cost <= budget else "unresolved_budget",
                worst_cost=cost, tree=tree)


def fixed_cost(f, target="action"):
    validate(f)
    if target not in ("action", "identity"):
        raise ValueError("invalid target")
    feasible = []
    tests = list(f["tests"])
    for n in range(len(tests) + 1):
        for selected in combinations(tests, n):
            signatures = {m: tuple(f["tests"][t]["outcomes"][m] for t in selected) for m in f["models"]}
            if all(terminal(f, k, target) for k in fibers(signatures)):
                feasible.append(sum(f["tests"][t]["cost"] for t in selected))
    return min(feasible) if feasible else None
