"""Exercise the Rust task-bound protocol with Lean's exported trace and finite controls.

Run from fm/lean after building priced_feature_replay and the Aleph library:
    lake env lean --run verification/TaskBoundReplay.lean > /tmp/aleph-task.json
    python3 ../code/check_task_bound_replays.py --checker ../../code/rust/target/debug/priced_feature_replay --export /tmp/aleph-task.json --exhaustive
    lake env lean --run verification/priced_features/Benchmark.lean witnessed /tmp/task-array.json 1 > /tmp/decisions.jsonl
    python3 ../code/check_task_bound_replays.py --checker /path/to/priced_feature_replay --decisions /tmp/decisions.jsonl --tasks verification/priced_features/tasks.json --exact-policy
"""

import argparse
import copy
import hashlib
import itertools
import json
import subprocess
import tempfile
from pathlib import Path

import finite_report_ir


VERIFICATION = Path(__file__).resolve().parents[2] / "fm" / "lean" / "verification"
FIXTURE = VERIFICATION / "task-bound-replay-v1.json"
FORMAT = "aleph.priced-feature-replay.v1"


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False,
                                     separators=(",", ":")).encode()).hexdigest()


def residual(task, rows):
    return [[i,j] for i,j in itertools.combinations(range(len(rows)), 2)
            if rows[i] == rows[j] and task["need"][i] != task["need"][j]]


def numbered_readings(rows):
    # Give each composite reading its first position in this enumeration.
    return [[i, rows.index(row)] for i, row in enumerate(rows)]


def make_record(task, names, outcome, witness=None):
    table = {f["id"]: (i, f) for i, f in enumerate(task["features"])}
    rows = [{"base": value, "bits": []} for value in task["base"]]
    initial = residual(task, rows)
    spent = 0
    trace = []
    for name in names:
        ordinal, feature = table[name]
        spent += feature["price"]
        for row, bit in zip(rows, feature["bits"], strict=True):
            row["bits"].append(bit)
        trace.append({"ordinal": ordinal, "instrument": name, "spent": spent,
                      "active": residual(task, rows)})
    labels = finite_report_ir.normalize(numbered_readings(rows))
    result = {"task": task["id"], "taskBinding": digest(task), "outcome": outcome,
              "initial": initial, "selected": names, "cost": spent, "trace": trace,
              "report": rows, "normal": labels}
    if witness is not None:
        result["witness"] = witness
    return result


class Checker:
    def __init__(self, path, tmpdir):
        self.path = path
        self.input = Path(tmpdir) / "original-task.json"
        self.count = 0

    def call(self, task, receipts, version=FORMAT):
        self.input.write_text(json.dumps(task, ensure_ascii=False))
        packet = json.dumps({"format": version, "receipts": receipts}, ensure_ascii=False)
        return json.loads(subprocess.check_output([self.path, self.input], input=packet, text=True))

    def batch(self, task, examples):
        answer = self.call(task, [record for _, record, _ in examples])
        if answer.get("status") != "Verified" or len(answer.get("answers", [])) != len(examples):
            raise ValueError(f"failed to process trusted task {task['id']!r}: {answer}")
        for result, (label, record, expected) in zip(answer["answers"], examples, strict=True):
            if result["status"] != expected or (expected == "Verified" and result["outcome"] != record["outcome"]):
                raise ValueError(f"{label}: expected {expected} for {record['outcome']}, found {result}")
        self.count += len(examples)


def replace(record, path, value):
    result = copy.deepcopy(record)
    obj = result
    for key in path[:-1]:
        obj = obj[key]
    obj[path[-1]] = value
    return result


def passage_units(task):
    from check_passage_replays import accept, event, preplay, pstep

    history = [["admitOcc",0],["admitOcc",1],["assertWit",0,1],["admitWit",0,1],["protect",0,1],
               ["declareObs"],["admitOcc",2],["admitOcc",3],["assertWit",0,2],["admitWit",0,2],
               ["protect",0,2],["assertWit",2,3],["admitWit",2,3],["protect",2,3],
               ["setBudget",3],["addCol",[2,3]]]
    def passage_record(events, column, demand):
        source = preplay([event(e) for e in events])
        operation = ["addCol", column]
        target = pstep(source, event(operation))
        return {"history": events, "operation": operation, "source": source.json(), "target": target.json(),
                "policy": "projectOldReport", "cost": 1, "demand": demand}

    first = passage_record(history, [1], [0,1])
    second = passage_record(history + [first["operation"]], [3], [2,3])
    if not accept(first) or not accept(second) or first["target"] != second["source"] or second["target"]["budget"] != 0:
        raise ValueError("the original passage did not authorize and fund both one-unit extensions")
    outside = passage_record(history, [0], [0,1])
    registered_columns = [[i for i,bit in enumerate(f["bits"]) if bit] for f in task["features"]]
    if [0] in registered_columns or not accept(outside):
        raise ValueError("the comparison requires a passage-authorized column outside the task's fixed pool")
    if accept({**first, "cost":0}) or accept({**first, "target":first["source"]}):
        raise ValueError("a zero-priced or unchanged-target passage certificate was accepted")


def controls(checker, exported):
    task, receipt = exported["task"], exported["receipt"]
    passage_units(task)
    expected = make_record(task, ["first-pair", "second-pair"], "repaired")
    if expected != receipt:
        raise ValueError("Lean's actual two-step record differs from the source-bound wire adapter")
    ties = [["both"], ["inverse-both"], ["first-pair", "second-pair"]]
    examples = [("Lean two-event trace", receipt, "Verified")]
    for ids in ties:
        record = make_record(task, ids, "repaired")
        record["minimumTies"] = ties
        examples.append((f"tied optimum {ids}", record, "Verified"))
    edits = [
        ("forged instrument id", ["trace", 0, "instrument"], "read-need", "InvalidCertificate"),
        ("forged selected id", ["selected", 0], "read-need", "InvalidCertificate"),
        ("forged admitted ordinal", ["trace", 0, "ordinal"], 0, "InvalidCertificate"),
        ("Boolean instrument index", ["trace", 0, "ordinal"], True, "InvalidInput"),
        ("negative instrument index", ["trace", 0, "ordinal"], -1, "InvalidInput"),
        ("out-of-table index", ["trace", 0, "ordinal"], 5, "InvalidInput"),
        ("out-of-domain demand", ["initial", 0, 1], 4, "InvalidInput"),
        ("duplicate demand endpoints", ["initial", 0, 1], 0, "InvalidInput"),
        ("ignored step price", ["trace", 0, "spent"], 0, "InvalidCertificate"),
        ("ignored final price", ["cost"], 0, "InvalidCertificate"),
        ("Boolean final price", ["cost"], True, "InvalidInput"),
        ("object where a natural cost is required", ["cost"], {"number":"2"}, "InvalidInput"),
        ("erased original base distinction", ["report", 2, "base"], 0, "InvalidCertificate"),
        ("erased first instrument distinction", ["report", 1, "bits", 0], False, "InvalidCertificate"),
        ("removed original case", ["report"], receipt["report"][:-1], "InvalidCertificate"),
        ("zeroed initial diagnostic", ["initial"], [], "InvalidCertificate"),
        ("zeroed residual before second event", ["trace", 0, "active"], [], "InvalidCertificate"),
        ("omitted transition retaining success", ["trace"], receipt["trace"][:1], "InvalidCertificate"),
        ("forged normalized word", ["normal"], [0,0,0,0], "InvalidCertificate"),
        ("forged task identifier", ["task"], "another-task", "InvalidCertificate"),
        ("forged task binding", ["taskBinding"], "0" * 64, "InvalidCertificate"),
        ("omitted optimal alternatives", ["minimumTies"], [["first-pair", "second-pair"]], "InvalidCertificate"),
    ]
    examples += [(label, replace(receipt, keys, value), status) for label, keys, value, status in edits]
    for label, selected in [("no operation", []), ("incapable permitted instrument", ["constant"]),
                            ("over-budget actual prices", ["both", "inverse-both"]),
                            ("duplicate authorized id", ["first-pair", "first-pair"]),
                            ("unauthorized admission order", ["second-pair", "first-pair"])]:
        examples.append((label, make_record(task, selected, "repaired"), "InvalidCertificate"))
    examples += [("false budget refusal", make_record(task, [], "budgetRefused"), "InvalidCertificate"),
                 ("false pool refusal", make_record(task, [], "poolRefused", [0,1]), "InvalidCertificate"),
                 ("inconclusive policy", make_record(task, [], "unsupported"), "Unsupported")]
    checker.batch(task, examples)
    for label, keys, value in [("demand", ["need",0], 1), ("budget", ["budget"], 1),
                               ("price", ["features",1,"price"], 5), ("instrument", ["features",1,"id"], "new"),
                               ("column", ["features",1,"bits",0], True), ("source case", ["cases",0], "renamed")]:
        other = replace(task, keys, value)
        checker.batch(other, [(f"receipt reused under different {label}", receipt, "InvalidCertificate")])
    if checker.call(task, [], version="aleph.priced-feature-replay.v2")["status"] != "Unsupported":
        raise ValueError("unknown replay schema must return Unsupported")
    malformed = replace(task,["features",0,"id"],task["features"][1]["id"])
    if checker.call(malformed, [receipt])["status"] != "InvalidInput":
        raise ValueError("malformed instrument registry must return InvalidInput")
    large = {**task, "cases": [str(i) for i in range(13)], "need": [0]*13, "base": [0]*13, "features": []}
    if checker.call(large, [receipt])["status"] != "Unsupported":
        raise ValueError("valid over-cap task must return Unsupported")
    if checker.call({**large,"need":[3]*13}, [receipt])["status"] != "InvalidInput":
        raise ValueError("invalid over-cap demand must return InvalidInput")
    enormous = copy.deepcopy(task)
    enormous["id"] = "épreuve–自由"
    enormous["base"] = [v + 10**100 for v in task["base"]]
    enormous["needSize"] = 10**80 + 2
    enormous["need"] = [v + 10**80 for v in task["need"]]
    for f in enormous["features"]:
        f["price"] *= 10**64
    enormous["budget"] *= 10**64
    checker.batch(enormous, [("arbitrary-precision charged plan", make_record(enormous, ties[2], "repaired"), "Verified")])


def exhaustive(checker):
    total = 0
    for n in range(3):
        vectors = list(itertools.product(range(2), repeat=n))
        for base, need, bits, price, budget in itertools.product(vectors, vectors, vectors, [1,2], range(3)):
            task = {"schema":"aleph-priced-features-v1", "id":"two-case-grid", "cases":[str(i) for i in range(n)],
                    "base":base, "needSize":2, "need":need, "budget":budget,
                    "features":[{"id":"sensor", "price":price, "bits":list(map(bool,bits))}]}
            original = residual(task, base)
            separated = all(bits[a] != bits[b] for a,b in original)
            examples = []
            for plan in [[],["sensor"]]:
                decisions = [("alreadyAdequate", not plan and not original, None),
                             ("repaired", bool(plan and original and separated and price <= budget), None),
                             ("budgetRefused", bool(not plan and original and separated and price > budget), None)]
                for a,b in itertools.combinations(range(n), 2):
                    decisions.append(("poolRefused", not plan and [a,b] in original and bits[a] == bits[b], [a,b]))
                for outcome, valid, witness in decisions:
                    examples.append(("complete two-case grid", make_record(task, plan, outcome, witness),
                                     "Verified" if valid else "InvalidCertificate"))
            checker.batch(task, examples)
            total += 1
    return total


def compare_readout_prefixes(binary, prefixes):
    version = "aleph.finite-report.readouts.v1"
    fixture = VERIFICATION / "finite_report_v1.json"
    fiber_source = json.loads(fixture.read_text())["provenance"]["sourceBlob"]
    requests, expected = [], []
    tasks = set()
    out_of_range = 0
    for task, selected in prefixes.values():
        if any(v >= 2**64 for v in task["need"]):
            out_of_range += 1
            continue
        record = make_record(task, selected, "repaired")
        rows, labels = numbered_readings(record["report"]), record["normal"]
        pairs = record["trace"][-1]["active"] if selected else record["initial"]
        requests.append({"rows": rows, "certificate": labels, "need": task["need"]})
        statement = [version, fiber_source, rows, labels, task["need"]]
        expected.append((task["id"], selected, [[str(a), str(b)] for a,b in pairs], digest(statement)))
        tasks.add(task["id"])
    packet = json.dumps({"format": version, "requests": requests})
    answer = json.loads(subprocess.check_output([binary], input=packet, text=True))
    if answer.get("status") != "Verified" or len(answer.get("answers", [])) != len(expected):
        raise ValueError("finite-report readout checker could not evaluate the shared fragment")
    for result, (task, ids, pairs, fingerprint) in zip(answer["answers"], expected, strict=True):
        if (result.get("status") != "Verified" or result.get("raw") != pairs or result.get("normalized") != pairs
                or result.get("request_sha256") != fingerprint):
            raise ValueError(f"readout disagrees on executed prefix {ids} for {task}: {result}")
    print(f"{len(requests)} distinct prefix reports across {len(tasks)} tasks agreed with independent finite-report replay "
          f"on {sum(len(row[2]) for row in expected)} remaining pairs and every statement digest. "
          f"{out_of_range} prefixes exceeded the readout checker's scalar range.")


def compare_decisions(checker, tasks_path, decisions_path, exact, prefixes):
    packet = json.loads(tasks_path.read_text())
    tasks = packet if isinstance(packet, list) else packet["controls"] + packet["heldout"]
    original = {t["id"]:t for t in tasks}
    count = 0
    with decisions_path.open() as decisions:
        for line in decisions:
            issued = json.loads(line)
            task, outcome = original[issued["task"]], issued["outcome"]
            if outcome == "invalid" or len(task["cases"]) > 12 or len(task["features"]) > 8:
                expected = "InvalidInput" if outcome == "invalid" else "Unsupported"
                if checker.call(task, [])["status"] != expected:
                    raise ValueError(f"invalid/unsupported disagreement for {issued['task']}")
            else:
                record = make_record(task, issued.get("selected", []), outcome, issued.get("witness"))
                record["initial"] = issued["pairs"]
                if outcome in ("repaired", "alreadyAdequate"):
                    record["cost"], record["report"] = issued["cost"], issued["report"]
                    if exact:
                        record["minimumTies"] = issued["ties"]
                checker.batch(task, [(issued["task"], record, "Unsupported" if outcome == "unsupported" else "Verified")])
                if prefixes is not None:
                    for length in range(len(record["selected"]) + 1):
                        ids = record["selected"][:length]
                        prefixes[record["taskBinding"], tuple(ids)] = task, ids
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--export", type=Path, default=FIXTURE)
    parser.add_argument("--decisions", type=Path, action="append", default=[])
    parser.add_argument("--readout-checker", type=Path)
    parser.add_argument("--tasks", type=Path, default=VERIFICATION / "priced_features" / "tasks.json")
    parser.add_argument("--exact-policy", action="store_true")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    if args.readout_checker and not args.decisions:
        parser.error("--readout-checker needs policy output from --decisions")
    with tempfile.TemporaryDirectory() as tmpdir:
        checker = Checker(args.checker.resolve(), tmpdir)
        exported = json.loads(args.export.read_text())
        if exported != json.loads(FIXTURE.read_text()):
            raise ValueError("live Lean export differs from the checked-in fixture")
        controls(checker, exported)
        print(f"{checker.count} golden, alternate-plan, boundary and receipt checks passed; four packet/task boundaries passed.")
        if args.exhaustive:
            before = checker.count
            tasks = exhaustive(checker)
            print(f"Complete two-case grid: {tasks} tasks, {checker.count-before} typed claim/trace combinations passed.")
        if args.decisions:
            prefixes = {} if args.readout_checker else None
            count = sum(compare_decisions(checker, args.tasks, path, args.exact_policy, prefixes) for path in args.decisions)
            print(f"{count} independently supplied Lean policy decisions agreed with Rust replay.")
            if args.readout_checker:
                compare_readout_prefixes(args.readout_checker.resolve(), prefixes)


if __name__ == "__main__":
    main()
