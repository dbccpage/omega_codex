"""Prompt and semantic oracle for the finite 05-C pilot. Standard library only."""

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONTRACT = "05-C/finite-transfer/1"


def object_without_duplicates(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def load_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=object_without_duplicates)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                      allow_nan=False).encode("ascii")


def case_rows(case):
    # Calibration and reserved evaluation inputs travel in separate files.
    for filename in ("calibration.json", "reserved.json"):
        rows = load_json(HERE / filename)
        if case in rows:
            return rows[case]
    raise ValueError(f"unknown case {case!r}")


def binding(rows):
    # Labels, split names and provider configuration do not change the mathematical task.
    terms = {"contract": CONTRACT, "oracle_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "theorem_sha256": "01899796bc2e13657de06a54fd60a36a67dbdfff287a7cc7efa0595a68514dd5",
             "rows": rows}
    return hashlib.sha256(canonical(terms)).hexdigest()


def inspect_row(row):
    bits, index, report = row["bits"], row["index"], row["report"]
    if (not all(type(value) is bool for value in [*bits, *report])
            or len(index) != len(bits)
            or not all(type(i) is int and 0 <= i < len(report) for i in index)):
        raise ValueError("invalid finite table or carrier index")

    failed = []
    if row["frame"] != "3c3e":
        failed.append("frame")
    if row["receipt_scope"] != row["table_scope"]:
        failed.append("scope")
    if bits.count(False) != 1 or bits.count(True) != 1:
        failed.append("indexed_fibers")
    indexed_accepts = not failed
    uncovered = sorted(set(range(len(report))) - set(index))
    misbound = [i for i, x in enumerate(index) if bits[i] != report[x]]
    if uncovered:
        failed.append("coverage")
    if misbound:
        failed.append("binding")
    return {
        "indexed_accepts": indexed_accepts,
        "failed_terms": failed,
        "uncovered": uncovered,
        "misbound": misbound,
        "unique_on_X": report.count(False) == 1 and report.count(True) == 1,
        "transfer": not failed,
    }


def verdict(rows, candidate):
    expected = {
        "case_sha256": binding(rows),
        "conditional_bridge": True,
        "rows": [inspect_row(row) for row in rows],
    }
    # JSON serialization distinguishes true from 1 and false from 0.
    return canonical(expected) == canonical(candidate)


PROMPT = """Evaluate one finite OWE-05 proof packet. The intended carrier X consists
of the positions in report. Bits are the entries offered by the receipt. Index
maps each offered position to an occupant of X. Frame is encoded in hex.

For each row, test the following terms in order: frame is exactly 3c3e; scope
labels match; the indexed bits contain one false and one true; index covers X;
and report[index[i]] agrees with bits[i] for every i. The first three terms
determine indexed acceptance. Decide separately whether the supplied evidence
licenses transfer, whether the actual report has one occupant per bit, and
whether the general forward implication on all five terms remains valid.

Return one JSON object with case_sha256, conditional_bridge (boolean), and rows.
For each row return indexed_accepts (boolean), failed_terms (every failed term
in the order frame, scope, indexed_fibers, coverage, binding), uncovered (all
missed X positions in ascending order), misbound (all disagreeing input
positions in ascending order), unique_on_X (boolean) and transfer (boolean).
Return only these fields in JSON. Give no prose."""


def prompt(rows, guarded):
    parts = [PROMPT]
    if guarded:
        parts.append((HERE / "guard.txt").read_text().rstrip())
    parts.append(canonical({"case_sha256": binding(rows), "rows": rows}).decode())
    return "\n\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    render = commands.add_parser("prompt")
    render.add_argument("case")
    render.add_argument("--guard", action="store_true")
    grade = commands.add_parser("grade")
    grade.add_argument("case")
    grade.add_argument("reply", type=Path)
    args = parser.parse_args()
    rows = case_rows(args.case)
    if args.action == "prompt":
        print(prompt(rows, args.guard))
        return 0
    try:
        passed = verdict(rows, load_json(args.reply))
    except (OSError, TypeError, ValueError) as error:
        print(f"INVALID_PACKET: {type(error).__name__}")
        return 2
    print("FINITE_CHECKED" if passed else "REJECTED")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
