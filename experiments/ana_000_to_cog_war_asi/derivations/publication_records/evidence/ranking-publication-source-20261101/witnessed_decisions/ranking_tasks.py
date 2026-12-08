"""Synthetic task design, public features and train-only finite teacher."""

from functools import lru_cache
from itertools import combinations, permutations
import random
import time
from .core import common, digest, validate

WIDTH = 6
FEATURES = [
    "bias",
    "cost_div_6",
    "collision_fraction",
    "terminal_fraction",
    "outcome_fraction",
    "largest_fiber_fraction",
]


def groups(task, belief, test):
    table = task["tests"][test]["outcomes"]
    return [
        [m for m in belief if table[m] == o] for o in sorted({table[m] for m in belief})
    ]


def features(task, belief, test):
    gs = groups(task, belief, test)
    n = len(belief)
    return [
        1.0,
        task["tests"][test]["cost"] / 6,
        sum(len(g) ** 2 for g in gs) / n**2,
        sum(len(g) for g in gs if common(task, g)) / n,
        len(gs) / n,
        max(map(len, gs)) / n,
    ]


def fingerprint(task):
    """Invariant under model, action, instrument and outcome-label permutations."""
    actions = {a for menu in task["actions"].values() for a in menu}
    representations = []
    for order in permutations(task["models"]):
        incidence = sorted(
            tuple(i for i, m in enumerate(order) if a in task["actions"][m])
            for a in actions
        )
        tests = []
        for t in task["tests"].values():
            labels = {}
            partition = []
            for m in order:
                label = t["outcomes"][m]
                labels.setdefault(label, len(labels))
                partition.append(labels[label])
            tests.append((t["cost"], tuple(partition)))
        representations.append((tuple(incidence), tuple(sorted(tests))))
    return digest(min(representations))


def corpus(seed=811, train_count=16, test_count=12):
    rng, seen, records = random.Random(seed), set(), []
    for split, count, n in (
        ("train", train_count, 4),
        ("heldout", test_count, 4),
        ("shifted", test_count, 6),
    ):
        for index in range(count):
            while True:
                models = [f"m{i}" for i in range(n)]
                menus = {
                    m: [f"a{i}"]
                    + (["p0"] if rng.random() < 0.5 else [])
                    + (["p1"] if rng.random() < 0.5 else [])
                    for i, m in enumerate(models)
                }
                if split == "shifted":
                    menus = {m: [f"a{i}"] for i, m in enumerate(models)}
                elif index % 8 == 0:
                    for menu in menus.values():
                        menu.append("common")
                tables = [
                    {
                        "cost": rng.randint(1, 6),
                        "outcomes": {m: str(rng.randrange(3)) for m in models},
                    }
                    for _ in range(4)
                ]
                tables.append(
                    {"cost": 6, "outcomes": {m: str(i) for i, m in enumerate(models)}}
                )
                rng.shuffle(tables)
                task = {
                    "models": models,
                    "actions": menus,
                    "tests": {f"t{i}": t for i, t in enumerate(tables)},
                    "assumptions": [
                        "synthetic noiseless deterministic admitted family"
                    ],
                }
                validate(task)
                key = fingerprint(task)
                if key not in seen:
                    seen.add(key)
                    records.append(
                        {
                            "split": split,
                            "index": index,
                            "fingerprint": key,
                            "task_sha256": digest(task),
                            "task": task,
                        }
                    )
                    break
    return records


def teacher_examples(task):
    """Uniform-model expected observation cost; no realized hidden-state access."""

    @lru_cache(None)
    def value(belief):
        if common(task, belief):
            return 0.0
        return min(
            q(belief, t) for t in task["tests"] if len(groups(task, belief, t)) > 1
        )

    def q(belief, test):
        return task["tests"][test]["cost"] + sum(
            len(g) / len(belief) * value(tuple(g)) for g in groups(task, belief, test)
        )

    rows = []
    for size in range(2, len(task["models"]) + 1):
        for belief in combinations(task["models"], size):
            if common(task, belief):
                continue
            for test in task["tests"]:
                if len(groups(task, belief, test)) > 1:
                    rows.append(
                        {
                            "features": features(task, belief, test),
                            "target": q(belief, test) / 24,
                            "belief": list(belief),
                            "test": test,
                        }
                    )
    return rows


def fit(records, epochs=160):
    if type(epochs) is not int or not 1 <= epochs <= 1000:
        raise ValueError("training epochs must be 1..1000")
    if not records or any(r["split"] != "train" for r in records):
        raise ValueError("fit accepts training split only")
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    examples = [row for r in records for row in teacher_examples(r["task"])]
    if not examples:
        raise ValueError("training requires nonterminal labelled examples")
    costs = {
        "label_preparation": {
            "wall_ns": time.perf_counter_ns() - wall,
            "cpu_ns": time.process_time_ns() - cpu,
        }
    }
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    weights = [0.0] * WIDTH
    for _ in range(epochs):
        gradient = [0.0] * WIDTH
        for row in examples:
            x = row["features"]
            residual = sum(w * v for w, v in zip(weights, x)) - row["target"]
            for j in range(WIDTH):
                gradient[j] += 2 * residual * x[j] / len(examples)
        weights = [w - 0.2 * (g + 0.002 * w) for w, g in zip(weights, gradient)]
    model = {
        "schema": "linear-ranking/1",
        "features": FEATURES,
        "weights": weights,
        "epochs": epochs,
        "step": 0.2,
        "l2_gradient": 0.002,
        "training_examples": len(examples),
        "training_fingerprints": [r["fingerprint"] for r in records],
    }
    costs["optimization"] = {
        "wall_ns": time.perf_counter_ns() - wall,
        "cpu_ns": time.process_time_ns() - cpu,
    }
    costs["gradient_coordinate_updates"] = epochs * len(examples) * WIDTH
    return model, costs
