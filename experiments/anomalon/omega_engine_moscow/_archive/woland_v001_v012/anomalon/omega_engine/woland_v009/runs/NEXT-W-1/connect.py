"""Compare every move/change pair with Python's independent Fraction arithmetic."""
from fractions import Fraction
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, refused, run, success

VERSION = "v009"


def frac(x):
    return Fraction(x["n"], x["d"]) if isinstance(x, dict) else Fraction(x)


def expected(body):
    move = "refuse" if body["change"] == "xrx" else body["move"]
    write = move in ("discharge", "build")
    s, d, b = (body[key] for key in ("s","d","b"))
    demand = s
    if write:
        answer = frac(s) - frac(d) + frac(b)
        demand = ({"n":answer.numerator,"d":answer.denominator}
                  if any(isinstance(x, dict) for x in (s,d,b)) else int(answer))
    return success({"requested_move":body["move"], "move":move, "change":body["change"],
                    "s":s, "d":d, "b":b, "demand":demand, "demand_step_written":write})


def cases(_profile):
    base = {"op":"move", "move":"discharge", "change":"none", "s":3, "d":2, "b":4}
    rows = [Case("older_command", "v008", "tower", base, refused("unknown command: tower"), 1)]
    for name, (s,d,b) in {
        "integer":(3,2,4), "negative":(-5,3,-2), "fraction":({"n":6,"d":-8},-2,{"n":1,"d":4}),
        "mixed":(1,{"n":1,"d":3},0), "large":(10**80, -(10**80), 19)
    }.items():
        for move in ("discharge","build","enlarge","refuse"):
            for change in ("none","xrx"):
                body = {**base, "move":move, "change":change, "s":s, "d":d, "b":b}
                rows.append(Case(f"{name}_{move}_{change}",VERSION,"tower",body,expected(body)))
    for label, overrides, reason in [
        ("float", {"s":0.5}, "INTEGER_REQUIRED"), ("bool", {"d":True}, "INTEGER_REQUIRED"),
        ("string", {"b":"1"}, "INTEGER_REQUIRED"), ("zero_den", {"s":{"n":1,"d":0}}, "ZERO_DENOMINATOR"),
        ("bad_frac", {"b":{"n":1,"q":2}}, "missing property: d"),
        ("bad_change", {"change":"other"}, "UNKNOWN_CHANGE"), ("bad_move", {"move":"hold"}, "UNKNOWN_MOVE"),
        ("extra", {"authorized_by":"actor"}, "extra property: authorized_by")
    ]:
        rows.append(Case(label, VERSION, "tower", {**base,**overrides}, {**refused(reason),"authorized_by":None}, 1))
    return rows


def self_cases():
    rows = cases("offline")
    good = next(c for c in rows if c.label == "integer_enlarge_none")
    bad = next(c for c in rows if c.label == "float")
    return good, bad, lambda reply: reply["row"].update(demand=5)


if __name__ == "__main__":
    run(__file__, VERSION, cases, lambda case, reply: [], self_cases)
