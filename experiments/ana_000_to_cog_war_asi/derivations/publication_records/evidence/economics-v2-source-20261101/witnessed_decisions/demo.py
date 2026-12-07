"""Run from repository root; emits deterministic JSON with replayable policies."""
import json
from pathlib import Path
from .core import solve, fixed_cost, conflicts, sufficient, query_sufficient
from .checker import check, replay

ROOT = Path(__file__).resolve().parents[1]


def load_fixture():
    return json.loads((ROOT / "fixtures/institution.json").read_text(encoding="utf-8"))


def task_switch():
    # Two records retain today's x bit; the y receipt is discarded by compression.
    models = {"00": (0, 0), "01": (0, 1), "10": (1, 0), "11": (1, 1)}
    compressed = {m: xy[0] for m, xy in models.items()}
    today = {m: ["route-" + str(xy[0])] for m, xy in models.items()}
    tomorrow = {m: ["repair-" + str(xy[1])] for m, xy in models.items()}
    x = {m: xy[0] for m, xy in models.items()}
    y = {m: xy[1] for m, xy in models.items()}
    parity = {m: xy[0] ^ xy[1] for m, xy in models.items()}
    joint = {m: xy for m, xy in models.items()}
    return {"today_sufficient": sufficient(compressed, today),
            "tomorrow_sufficient": sufficient(compressed, tomorrow),
            "retained_receipt_repairs": sufficient(joint, tomorrow),
            "individual_x_knows_parity": query_sufficient(x, parity),
            "individual_y_knows_parity": query_sufficient(y, parity),
            "joint_knows_parity": query_sufficient(joint, parity),
            "constant_knows_parity": query_sufficient({m: 0 for m in models}, parity)}


def main():
    f = load_fixture()
    action, identity = solve(f, 1), solve(f, 11, "identity")
    check(f, action, 1)
    check(f, identity, 11, "identity")
    journal = [{"test": "t1", "outcome": "1", "source": "synthetic-oracle-v1", "context": f["context"]}]
    print(json.dumps({"action": action, "identity": identity,
        "fixed_action_cost": fixed_cost(f), "fixed_identity_cost": fixed_cost(f, "identity"),
        "conflict_hyperedges": conflicts(f), "no_mandate": replay(f, action, journal, [], 1),
        "task_switch": task_switch()}, indent=2))


if __name__ == "__main__":
    main()
