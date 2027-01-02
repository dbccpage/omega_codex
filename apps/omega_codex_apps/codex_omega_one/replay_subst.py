"""Replay witnessed-renaming substitution packets and compare verdicts + failure codes against Lean."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from omega_subst import evaluate_substitution


ROOT = Path(__file__).resolve().parent
VERDICT_CHAR = {"equal": "e", "different": "d", "refused": "r"}


def mk_sheet(scope, edge=None):
    record = {"scope": scope, "frame": [60, 62]}
    if edge is not None:
        record["edge"] = edge
    return record


def sheet_panels():
    a, b = mk_sheet(7, [3, 8]), mk_sheet(7, [8, 3])
    return [(a, b), (b, a), (a, mk_sheet(7, [3, 13])), (a, mk_sheet(8, [8, 3])), (a, mk_sheet(7))]


def renaming_panels():
    return [
        ({"3": 3, "8": 8}, {"3": 3, "8": 8}),
        ({"3": 8, "8": 3}, {"3": 8, "8": 3}),
        ({"3": 10, "8": 20}, {"3": 10, "8": 20}),
        ({"3": 10, "8": 10}, {"3": 10, "8": 10}),
        ({"3": 10}, {"3": 10}),
        ({"3": 10, "8": 20}, {"3": 20, "8": 10}),
    ]


def reading_panels():
    return ["endpoint", "history", None]


def path_panels():
    return [
        [], [3], [8], [13], [3, 8], [8, 3], [3, 3], [3, 8, 3], [8, 3, 8],
        [3, 13, 3], [3, 8, 3, 8, 3],
    ]


def table():
    rows = []
    paths = path_panels()
    readings = reading_panels()
    for l_sheet, r_sheet in sheet_panels():
        for t_left, t_right in renaming_panels():
            tokens = []
            for reading in readings:
                for xs in paths:
                    for ys in paths:
                        packet = {
                            "sheets": [l_sheet, r_sheet],
                            "left": xs,
                            "right": ys,
                            "renaming": [t_left, t_right],
                        }
                        if reading is not None:
                            packet["reading"] = reading
                        report = evaluate_substitution(packet)
                        v_char = VERDICT_CHAR[report["renamed_verdict"]]
                        f_code = report["first_failed_judgment"] or "ok"
                        tokens.append(f"{v_char}:{f_code}")
            rows.append(",".join(tokens))
    return ("\n".join(rows) + "\n").encode("ascii")


def check_controls():
    valid = json.loads((ROOT / "subst_valid.json").read_text(encoding="utf-8"))
    merge = json.loads((ROOT / "subst_merge.json").read_text(encoding="utf-8"))

    # 1. Valid 3,8 -> a,b under history
    r_hist = evaluate_substitution(valid)
    assert r_hist["verdict"] == "accepted"
    assert r_hist["source_verdict"] == "different"
    assert r_hist["renamed_verdict"] == "different"
    assert r_hist["verdict_preserved"] is True
    assert r_hist["first_failed_judgment"] is None
    assert r_hist["judgments"]["renamed_whole"] == "passed"
    assert r_hist["renamed"]["edges"] == [["a", "b"], ["b", "a"]]
    assert r_hist["renamed"]["left"] == ["a", "b", "a"]
    assert r_hist["renamed"]["right"] == ["a"]

    # 2. Valid 3,8 -> a,b under endpoint
    r_end = evaluate_substitution(dict(valid, reading="endpoint"))
    assert r_end["verdict"] == "accepted"
    assert r_end["source_verdict"] == "equal"
    assert r_end["renamed_verdict"] == "equal"
    assert r_end["verdict_preserved"] is True

    # 3. Valid 3,8 -> a,b with reading omitted
    r_omit = evaluate_substitution({k: v for k, v in valid.items() if k != "reading"})
    assert r_omit["verdict"] == "refused"
    assert r_omit["first_failed_judgment"] == "reading_omitted"
    assert r_omit["judgments"]["renamed_endpoint_distinctness"] == "passed"

    # 4. Merging 3,8 -> a,a on round trip [3,8,3] vs [3]
    r_merge = evaluate_substitution(merge)
    assert r_merge["verdict"] == "refused"
    assert r_merge["source_verdict"] == "different"
    assert r_merge["renamed_verdict"] == "refused"
    assert r_merge["first_failed_judgment"] == "endpoint_distinctness"
    assert r_merge["judgments"]["source_edge"] == "passed"
    assert r_merge["judgments"]["renaming_agreement"] == "passed"
    assert r_merge["judgments"]["renamed_mark"] == "passed"
    assert r_merge["judgments"]["renamed_endpoint_membership"] == "passed"
    assert r_merge["judgments"]["renamed_exact_roster_subset"] == "passed"
    assert r_merge["judgments"]["renamed_endpoint_distinctness"] == "failed"
    assert r_merge["judgments"]["renamed_whole"] == "failed"
    assert r_merge["judgments"]["renamed_left_path_steps"] == "failed"
    assert r_merge["judgments"]["renamed_right_path_steps"] == "passed"

    # 5. Merging 3,8 -> a,a on singleton paths [3] vs [3] isolates endpoint_distinctness
    r_merge_sing = evaluate_substitution(dict(merge, left=[3], right=[3]))
    assert r_merge_sing["verdict"] == "refused"
    assert r_merge_sing["first_failed_judgment"] == "endpoint_distinctness"
    assert r_merge_sing["judgments"]["renamed_left_path_steps"] == "passed"
    assert r_merge_sing["judgments"]["renamed_right_path_steps"] == "passed"

    # 6. Disagreed renaming across the two sheets
    r_disagree = evaluate_substitution(dict(valid, renaming=[{"3": "a", "8": "b"}, {"3": "b", "8": "a"}]))
    assert r_disagree["first_failed_judgment"] == "renaming_sheet_mismatch"

    # 7. Missing renaming entry
    r_missing = evaluate_substitution(dict(valid, renaming=[{"3": "a"}, {"3": "a"}]))
    assert r_missing["first_failed_judgment"] == "missing_renaming_entry"

    # 8. Bool-as-int target rejected, empty string target rejected, leading-zero key rejected
    assert evaluate_substitution(dict(valid, renaming=[{"3": True, "8": "b"}, {"3": True, "8": "b"}]))["first_failed_judgment"] == "malformed_renaming"
    assert evaluate_substitution(dict(valid, renaming=[{"3": "", "8": "b"}, {"3": "", "8": "b"}]))["first_failed_judgment"] == "malformed_renaming"
    assert evaluate_substitution(dict(valid, renaming=[{"03": "a", "8": "b"}, {"03": "a", "8": "b"}]))["first_failed_judgment"] == "malformed_renaming"

    # 9. CLI controls (valid, merge, duplicate key, broken JSON)
    raw_valid = (ROOT / "subst_valid.json").read_text(encoding="utf-8")
    raw_merge = (ROOT / "subst_merge.json").read_text(encoding="utf-8")
    dup = '{"reading":"endpoint",' + raw_valid.lstrip()[1:]
    for wire, expected_code, expected_verdict in [
        (raw_valid, 0, "accepted"),
        (raw_merge, 1, "refused"),
        (dup, 1, "refused"),
        ("[", 1, "refused"),
    ]:
        run = subprocess.run(
            [sys.executable, str(ROOT / "omega_subst.py")],
            input=wire,
            text=True,
            capture_output=True,
            check=False,
        )
        out = json.loads(run.stdout)
        assert (run.returncode, out["verdict"]) == (expected_code, expected_verdict), (run.returncode, out)

    return 14


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-table", type=Path, help="output of lean --run replay_subst.lean")
    parser.add_argument("--python-only", action="store_true",
                        help="skip invoking lake env lean and verify only against replay_subst.sha256")
    parser.add_argument("--write-sha256", action="store_true",
                        help="write replay_subst.sha256 after live Lean/Python agreement passes")
    args = parser.parse_args()

    controls = check_controls()
    data = table()
    hex_digest = sha256(data).hexdigest()
    py_rows = data.decode("ascii").splitlines()

    if args.lean_table:
        lean_rows = args.lean_table.read_text(encoding="ascii").splitlines()
        if py_rows != lean_rows:
            raise SystemExit("Lean and Python substitution diagnoses differ")
    elif not args.python_only:
        res = subprocess.run(
            ["lake", "env", "lean", "--run", str(ROOT / "replay_subst.lean")],
            cwd=ROOT.parents[1],
            capture_output=True,
            text=True,
            encoding="ascii",
            check=True,
        )
        lean_rows = res.stdout.splitlines()
        if py_rows != lean_rows:
            for r_idx, (pr, lr) in enumerate(zip(py_rows, lean_rows)):
                if pr != lr:
                    p_toks, l_toks = pr.split(","), lr.split(",")
                    for c_idx, (pt, lt) in enumerate(zip(p_toks, l_toks)):
                        if pt != lt:
                            raise SystemExit(f"Mismatch at row {r_idx} col {c_idx}: py={pt} lean={lt}")
            raise SystemExit(f"Row count mismatch: py={len(py_rows)} lean={len(lean_rows)}")

    sha_path = ROOT / "replay_subst.sha256"
    if args.write_sha256:
        if args.python_only:
            raise SystemExit("--write-sha256 requires live Lean agreement")
        sha_path.write_text(hex_digest + "\n", encoding="ascii")
    else:
        canonical = sha_path.read_text(encoding="ascii").split()[0]
        if hex_digest != canonical:
            raise SystemExit("decisions differ from the archived Lean substitution replay")

    all_tokens = [tok for row in py_rows for tok in row.split(",")]
    counts = Counter(all_tokens)
    print(f"substitution replay: {len(all_tokens)} decisions across {len(py_rows)} panels")
    for key, cnt in sorted(counts.items()):
        print(f"  {key}: {cnt}")
    print(f"{controls} named controls passed.")
    print(f"SHA-256 {hex_digest}")


if __name__ == "__main__":
    main()
