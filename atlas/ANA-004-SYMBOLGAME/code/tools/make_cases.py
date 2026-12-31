#!/usr/bin/env python3
"""Print cases for `lean/HostFixtures.lean` to answer, as JSON lines. No expected
value is computed here.

    python3 tools/make_cases.py [seed] [count]     # from code/, engine built

Some games end with the moves the engine's own search proposes, so Lean also
judges certificates that Rust constructed.
"""
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from frontend.infrastructure import engine  # noqa: E402

RATIONALS = ["0", "1", "-3", "3/4", "-7/2", "10/3", "", "-0", "01", "+1", "2/4", "4/1", "1/0", "1/-2", "0.5", "1e3",
             " 1", "1 ", "a", "/", "1/", "/2", "1/2/3", "--1", "-", "1_000", "١", "0/1", "0/5", "-1/3", "1/03",
             "1" * 8300, "1" * 8301, "1/" + "3" * 8298, "1/" + "3" * 8299]


def number(rng, positive=False):
    low = 1 if positive else -6
    return str(Fraction(rng.randint(low, 6), rng.choice([1, 1, 2, 3, 5, 7])))


def random_problem(rng, name):
    n = rng.randint(1, 5)
    names = rng.sample(["a", "b", "c", "d.1", "E_2", "f-3"], n)
    pairs = [(u, v) for u in names for v in names if u != v]
    edges = [{"u": u, "v": v, "weight": number(rng, True)} for u, v in rng.sample(pairs, rng.randint(0, min(7, len(pairs))))]
    return {"schema": "sg.problem/v1", "problem_id": name, "vertices": names, "edges": edges,
            "claims": [number(rng) for _ in edges]}


def spoiled(rng, p):
    """One field changed. Most changes make the problem invalid; Lean decides."""
    p = json.loads(json.dumps(p))
    if not p["edges"]:
        p |= {"vertices": ["a", "b"], "edges": [{"u": "a", "v": "b", "weight": "1"}], "claims": ["1"]}
    e = rng.choice(p["edges"])
    change = rng.randrange(17)
    if change == 0: p["schema"] = "sg.problem/v2"
    if change == 1: p["problem_id"] = rng.choice(["", "a b", "x" * 64, "x" * 65, "é"])
    if change == 2: p["vertices"] = p["vertices"] + [p["vertices"][0]]
    if change == 3: p["vertices"] = []
    if change == 4: p["claims"] = p["claims"][:-1]
    if change == 5: e["u"] = "nobody"
    if change == 6: e["v"] = e["u"]
    if change == 7: e["weight"] = rng.choice(["0", "-1", "-1/2"])
    if change == 8: p["edges"].append(dict(e)); p["claims"].append("1")
    if change == 9: e["weight"] = rng.choice(["2/2", "0.5", "1/0"])
    if change == 10: p["claims"][0] = "7" * rng.choice([96, 97])
    if change == 11: p["vertices"] = p["vertices"] + [f"n{i}" for i in range(rng.choice([64, 65]) - len(p["vertices"]))]
    if change == 12: e["u"], e["v"] = e["v"], e["u"]
    if change == 13: p["vertices"][0] = ""
    if change == 14 or change == 15:
        # The total length bound: a path whose claims add up to it or pass it by one.
        names = [f"v{i}" for i in range(44)]
        p |= {"vertices": names, "edges": [{"u": a, "v": b, "weight": "1"} for a, b in zip(names, names[1:])],
              "claims": ["1" * 95] * 42 + ["1" * (4096 - 42 * 96 - 1 + change - 14)]}
    if change == 16:
        names = [f"v{i}" for i in range(17)]
        count = rng.choice([256, 257])
        pairs = [(a, b) for a in names for b in names if a != b][:count]
        p |= {"vertices": names, "edges": [{"u": a, "v": b, "weight": "1"} for a, b in pairs], "claims": ["0"] * count}
    return p


def honest(move):
    """The engine's retract names an event; a case names it by number."""
    if move["op"] == "retract":
        return {"op": "retract", "event": int(move["target_event_id"].split("_")[1])}
    return {k: v for k, v in move.items() if k != "edge_index" and k != "claim"}


def random_move(rng, p, played):
    n, m = len(p["vertices"]), len(p["edges"])
    kind = rng.choice(["cut", "cut", "cut", "zero", "verify_zero", "verify_dual", "retract", "retract", "assert", "short"])
    if kind == "cut":
        return {"op": "cut", "section": [number(rng) if rng.random() < .6 else "0" for _ in range(n)]}
    if kind == "zero":
        return {"op": "cut", "section": ["0"] * n}
    if kind == "short":
        return rng.choice([{"op": "cut", "section": ["1"] * (n + 1)}, {"op": "verify_dual", "dual": ["0"] * (m + 1)}])
    if kind == "verify_dual":
        return {"op": "verify_dual", "dual": [rng.choice(["0", "0", number(rng)]) for _ in range(m)]}
    if kind == "retract":
        return {"op": "retract", "event": rng.randint(1, played + 1)}
    return {"op": kind}


def solved(p):
    done = engine.call("complete", problem=p, log=[])
    assert done["outcome"] == "FOUND"
    return [honest(q["move"]) for q in done["proposals"]]


def game(rng, name):
    p = random_problem(rng, name)
    if rng.random() < .25:
        return {"problem": spoiled(rng, p), "moves": []}
    moves = [random_move(rng, p, i) for i in range(rng.randint(0, 6))]
    if rng.random() < .7:
        found = solved(p)
        moves += found
        if rng.random() < .5:
            # A wrong certificate next to a right one: leaking, or too large or slack throughout.
            factors = [2, 0, Fraction(1, 2)]
            one = rng.choice(factors)
            pick = rng.choice([lambda: one, lambda: rng.choice(factors)])
            moves.append({"op": "verify_dual", "dual": [str(Fraction(z) * pick()) for z in found[-1]["dual"]]})
        if rng.random() < .5:
            moves.append({"op": "retract", "event": 1})
        moves += [random_move(rng, p, len(moves)) for _ in range(rng.randint(0, 4))]
    return {"problem": p, "moves": moves}


def main(seed=1, count=240):
    rng = random.Random(seed)
    for text in RATIONALS:
        print(json.dumps({"rational": text}))
    for i in range(count):
        print(json.dumps(game(rng, f"g{i}")))


main(*map(int, sys.argv[1:]))
