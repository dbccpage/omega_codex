"""Verify the full Teamwork roster as data without dispatching a seat."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[10]
sys.path.insert(0, str(ROOT / "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1"))
from replay import Case, refused, run, success

VERSION = "v008"
ACTIVE = (
    "hella azazello natasha yaroslava begemot jeremy koroviev annushka polina "
    "bengalsky stravinsky liudmila levy_matvei aphranius pontius_pilate mark_ratslayer "
    "yeshua margarita abadonna master woland bezdomny"
).split()
INACTIVE = ["berlioz", "nikanor_bosoy", "aloisy_mogarych", "professor_verdict"]


def cases(_profile):
    def body(seats):
        return {"op":"bind", "seats":seats}
    rows = [Case("older_command", "v007", "roster", body(ACTIVE), refused("unknown command: roster"), 1),
            Case("default_22", VERSION, "roster", body(ACTIVE),
                 success({"active":ACTIVE, "call_list":ACTIVE, "inactive_labels":INACTIVE}))]
    for label, seats in [
        ("extra", ACTIVE + ["seat_woland"]), ("drop", ACTIVE[:-1]),
        ("reordered", [ACTIVE[1], ACTIVE[0], *ACTIVE[2:]]),
        ("duplicate", ACTIVE[:-1] + [ACTIVE[0]]),
        ("five_protocol_roles", ["Construct","Discriminate","Check","Critique","Integrate"]),
    ]:
        rows.append(Case(label, VERSION, "roster", body(seats), refused("ROSTER_MISMATCH"), 1))
    rows.append(Case("review_switch", VERSION, "roster", {**body(ACTIVE),"review":True}, refused("extra property: review"), 1))
    return rows


def self_cases():
    rows = cases("offline")
    return rows[1], rows[2], lambda reply: reply["row"].update(call_list=ACTIVE[:-1])


if __name__ == "__main__":
    run(__file__, VERSION, cases, lambda case, reply: [], self_cases)
