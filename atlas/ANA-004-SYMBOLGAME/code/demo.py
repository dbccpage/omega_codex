#!/usr/bin/env python3
"""Deterministic standalone demonstration. No model or network is used; the
proposals below stand in for an external proposer. Run: python3 demo.py"""
import json
from pathlib import Path

from frontend.controllers.sessions import SessionController

HERE = Path(__file__).parent


def play(name: str, moves: list[dict]) -> None:
    c = SessionController()
    sid = c.create(json.loads((HERE / "examples" / f"{name}.json").read_text()))["session_id"]
    print(f"\n== {name}")
    for move in moves:
        proposal = c.preview(sid, move, "simulated-model")["proposal"]
        if proposal is None:
            now = c.view(sid)["state"]
            proposal = {"schema": "sg.proposal/v1", "proposer_id": "simulated-model",
                        "problem_digest": now["problem_digest"], "parent_state_digest": now["state_digest"],
                        "move": move, "claimed_post_state_digest": "none"}
        done = c.submit(sid, proposal)
        v, s = done["verdict"], done["state"]
        word = "accepted" if v["accepted"] else f"refused {v['refusal']['code']}"
        print(f"{move['op']:<12} {word:<34} defect={s['defect']:<3} status={s['status']}")
    record = c.export(sid)
    again, live = c.load(record), c.view(sid)
    same = all(again[key] == live[key] for key in ("state", "events", "log_digest"))
    print(f"replay of the exported record gives the same state, events and log digest: {same}")
    print("log digest", live["log_digest"])


def search(name: str) -> None:
    c = SessionController()
    sid = c.create(json.loads((HERE / "examples" / f"{name}.json").read_text()))["session_id"]
    found = c.complete(sid)
    print(f"\n== {name}, finished by the engine's own search: {found['outcome']} in {found['steps']} steps")
    for proposal in found["proposals"]:
        done = c.submit(sid, proposal)
        word = "accepted" if done["verdict"]["accepted"] else "refused"
        s = done["state"]
        print(f"{proposal['move']['op']:<12} {word:<34} defect={s['defect']:<3} status={s['status']}")
    print("log digest", c.view(sid)["log_digest"])


if __name__ == "__main__":
    play("path_solvable", [
        {"op": "cut", "section": ["0", "1", "3"]},
        {"op": "verify_zero"},
    ])
    play("triangle_obstructed", [
        {"op": "assert", "edge_index": 0, "claim": "-2"},
        {"op": "verify_zero"},
        {"op": "cut", "section": ["0", "5", "0"]},
        {"op": "cut", "section": ["0", "1", "2"]},
        {"op": "verify_dual", "dual": ["1", "1", "1"]},
        {"op": "retract", "target_event_id": "ev_0001_cut"},
    ])
    search("path_solvable")
    search("triangle_obstructed")
