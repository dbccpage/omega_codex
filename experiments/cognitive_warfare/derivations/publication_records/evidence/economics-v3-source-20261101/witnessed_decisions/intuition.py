"""Small fully enumerated comparison, not a model of biological intuition.

All methods see the same tables, never the held-out hidden-model identifier.
Each run pays initialization=1, each test ranking/selection=number of tests,
proposal=1, and (when enabled) independent validation=1, plus observation cost.
Cached order construction is included in initialization; there is no free training.
"""
from copy import deepcopy
from itertools import permutations
import json
from .demo import load_fixture


def run(f, hidden, order, checked, budget=16, directed=False):
    k, used, spent, rejected = list(f["models"]), [], 1, []
    while True:
        remaining = [t for t in order if t not in used]
        overhead = len(remaining) + 1 + int(checked)
        affordable = [t for t in remaining if spent + overhead + f["tests"][t]["cost"] <= budget]
        if not affordable:
            return {"status": "unresolved_budget", "spent": spent, "residual": k, "rejected": rejected}
        if directed:
            # Explicit table scan scoring: number of conflicting outcome cells, then cost.
            def score(t):
                table = f["tests"][t]
                groups = [[m for m in k if table["outcomes"][m] == o]
                          for o in sorted({table["outcomes"][m] for m in k})]
                bad = sum(not set.intersection(*(set(f["actions"][m]) for m in g)) for g in groups)
                return bad, table["cost"], t
            t = min(affordable, key=score)
        else:
            t = affordable[0]
        spent += overhead + f["tests"][t]["cost"]
        used.append(t)
        outcome = f["tests"][t]["outcomes"][hidden]  # benchmark oracle only
        k = [m for m in k if f["tests"][t]["outcomes"][m] == outcome]
        # Cached top-model ranking proposes; it never deletes other models.
        shared = set.intersection(*(set(f["actions"][m]) for m in k))
        proposal = sorted(shared or set(f["actions"][k[0]]))[0]
        if checked and not all(proposal in f["actions"][m] for m in k):
            rejected.append(proposal)
            continue
        return {"status": "proposed", "spent": spent, "residual": k, "action": proposal,
                "valid_for_hidden": proposal in f["actions"][hidden],
                "valid_for_family": all(proposal in f["actions"][m] for m in k),
                "rejected": rejected}


def comparison():
    original = load_fixture()
    shifted = deepcopy(original)
    shifted["actions"] = {"m1": ["a"], "m2": ["b"], "m3": ["c"]}
    rows = []
    for environment, f in [("training_like", original), ("shifted_task", shifted)]:
        methods = [("uniform", list(p), False, False) for p in permutations(f["tests"])]
        methods += [("cached", ["t1", "t2"], False, False),
                    ("evidence_directed", ["t1", "t2"], True, True),
                    ("cached_plus_check", ["t1", "t2"], True, False),
                    ("misleading_plus_check", ["t2", "t1"], True, False)]
        for name, order, checked, directed in methods:
            for hidden in f["models"]:
                rows.append({"environment": environment, "method": name, "order": order,
                             "hidden_for_adjudicator_only": hidden,
                             **run(f, hidden, order, checked, directed=directed)})
    return {"budget_per_run": 16, "units": "declared abstract resource units",
            "uniform_distribution": "equal weight on both test permutations; all hidden models enumerated, no model prior",
            "rows": rows}


if __name__ == "__main__":
    print(json.dumps(comparison(), indent=2))
