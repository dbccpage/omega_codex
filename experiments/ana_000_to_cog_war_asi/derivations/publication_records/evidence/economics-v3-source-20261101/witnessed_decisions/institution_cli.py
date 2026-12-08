"""JSON CLI: demo, evaluate REQUEST, check REQUEST RECEIPT, init REQUEST,
append INITIAL EVENTS HEAD KIND DATA, replay INITIAL EVENTS HEAD, compare.
Writes JSON to stdout; never overwrites the supplied files.
"""

import argparse
import json
from pathlib import Path
from .core import digest
from .institution import Ledger, reserve_request, observation, evaluate, compare
from .institution_checker import check


def load(path):
    def unique(items):
        result = {}
        for k, v in items:
            if k in result:
                raise ValueError("duplicate JSON key")
            result[k] = v
        return result

    return json.loads(
        Path(path).read_text(encoding="utf-8-sig"),
        object_pairs_hook=unique,
        parse_constant=lambda v: (_ for _ in ()).throw(ValueError(v)),
    )


def demo():
    r = reserve_request()
    r["observations"] = [observation(r, "total", "total", 100)]
    rows = []
    for b in (None, 20, -20):
        ledger = Ledger(r)
        if b is not None:
            ledger.append("observe", observation(r, "b", "b", b))
        receipt = evaluate(ledger.request)
        assert check(ledger.request, receipt)
        ledger.append("evaluate", receipt)
        if receipt["result"]["authorization"] == "authorized_simulation":
            ledger.append("authorize", receipt["sha256"])
        rows.append(
            {"b": b, "request": ledger.request, "receipt": receipt, "events": ledger.events}
        )
    receiver = Ledger(dict(r, institution="receiver"))
    receiver.append("testimony", {"sender": "board", "receipt": rows[1]["receipt"]})
    receiver.append("interpretation", {"claim": r["claim"], "status": "received_not_evaluated"})
    before = evaluate(receiver.request)
    receiver.append("observe", observation(r, "receiver-b", "b", 20))
    after = evaluate(receiver.request)
    receiver.append("evaluate", after)
    receiver.append("authorize", after["sha256"])
    old = receiver.events
    receiver.append("withdraw", "receiver-b")
    revised = evaluate(receiver.request)
    receiver.append("evaluate", revised)
    Ledger.replay(r | {"institution": "receiver"}, receiver.events, receiver.events[-1]["sha256"])
    return {
        "branches": rows,
        "transfer_before": before,
        "transfer_after": after,
        "withdrawn": revised,
        "historical_events_retained": receiver.events[: len(old)] == old,
        "receiver_events": receiver.events,
        "correspondence": compare(Ledger(r), receiver, {"total": "total"}),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "command", choices=("demo", "evaluate", "check", "init", "append", "replay", "compare")
    )
    p.add_argument("files", nargs="*")
    args = p.parse_args()
    try:
        xs = args.files
        if args.command == "demo":
            output = demo()
        elif args.command == "evaluate":
            output = evaluate(load(xs[0]))
        elif args.command == "check":
            accepted = check(load(xs[0]), load(xs[1]))
            print(json.dumps({"accepted": accepted}))
            return 0 if accepted else 1
        elif args.command == "init":
            initial = load(xs[0])
            Ledger(initial)
            output = {"initial": initial, "events": [], "head": digest(initial)}
        elif args.command == "compare":
            a, b = load(xs[0]), load(xs[1])
            output = compare(
                Ledger.replay(a["initial"], a["events"], a["head"]),
                Ledger.replay(b["initial"], b["events"], b["head"]),
                load(xs[2]),
            )
        else:
            initial, events, head = load(xs[0]), load(xs[1]), xs[2]
            ledger = Ledger.replay(initial, events, head)
            if args.command == "append":
                ledger.append(xs[3], load(xs[4]))
            output = {
                "initial": initial,
                "events": ledger.events,
                "head": ledger.events[-1]["sha256"] if ledger.events else digest(initial),
                "request": ledger.request,
            }
        print(json.dumps(output, indent=2, sort_keys=True))
        return 0
    except (ValueError, KeyError, TypeError, IndexError, OSError) as e:
        print(json.dumps({"status": "not_evaluated", "error": str(e)}))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
