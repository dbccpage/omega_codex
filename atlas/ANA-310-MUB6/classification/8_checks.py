"""Recheck the two classification inventories using the deposited record identifiers."""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / "evidence"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def jaswal_sets(lists):
    def ids(name):
        values = lists[name]
        require(len(set(values)) == len(values), f"Duplicate record within {name}")
        require(all(0 <= i < 8630 for i in values), f"Out-of-range record in {name}")
        return set(values)

    early, late = ids("L_g13"), ids("L016")
    require(len(early) == 1194 and len(late) == 371 and max(early) < 5934 <= min(late),
            "Survivor list split")
    survivors = early | late
    k_old, k_new = ids("final_2c"), ids("new016_2c")
    require(len(k_old) == 714 and len(k_new) == 264 and max(k_old) < 5934 <= min(k_new),
            "Two-circulant list split")
    sinks = [ids(name) for name in ("S1", "S2", "S3")]
    require([len(s) for s in sinks] == [3, 26, 1], "Sink layers")
    groups = [k_old, k_new, *sinks, ids("k5_records"), ids("k6_records")]
    require([len(x) for x in groups[-2:]] == [483, 74], "Terminal group sizes")
    seen = set()
    for group in groups:
        require(not (seen & group), "Record assigned to two cases")
        seen.update(group)
    require(seen == survivors, "Partition does not reproduce the 1,565 original IDs")


def topology_rows(rows, summary, fourier):
    ids = [int(r["ball"]) for r in rows]
    require(sorted(ids) == list(range(2775)), "Missing or duplicate original seed")
    require(all(r["verdict"] == "CLOSED" for r in rows), "Unclosed original seed")
    scopes = {"all", "minimum-transition"}
    require(all(r["scope"] in scopes for r in rows), "Unknown scope")
    restricted = sorted(int(r["ball"]) for r in rows if r["scope"] == "minimum-transition")
    require(restricted == summary["minimum_transition"] == [1035, 1217, 1622, 2705],
            "Incorrect transition scope")
    require(all(re.fullmatch(r"[0-9a-f]{64}", r["certificate_sha256"]) for r in rows),
            "Malformed certificate digest")
    trees = [r for r in rows if int(r["certificate_bytes"]) > 0]
    require(len(trees) == summary["trees"]["balls"] == 402 and
            len(rows) - len(trees) == summary["whole_ball_native"]["balls"] == 2373,
            "Branch counts")
    account = fourier["account"]
    require(account["core_status"] == "CERTIFIED" and
            account["shell_required"] == account["shell_tested"] == account["shell_closed"] == 383829
            and not account["shell_unresolved"] and not account["shell_untested"],
            "Incomplete Fourier chart receipt")


def corner_values(matrix):
    """Evaluate the printed R exactly on all 3-by-3 corners over the sixth roots."""
    sixth_roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

    def product(z, w):
        a, b = z
        c, d = w
        return (a*c - b*d, a*d + b*c + b*d)  # t^2 = t - 1 for t = exp(i*pi/3)

    def norm(z):
        a, b = z
        return a*a + a*b + b*b

    def overlap(i, j, cols):
        terms = [sixth_roots[(matrix[i][k] - matrix[j][k]) % 6] for k in cols]
        return tuple(-sum(parts) for parts in zip(*terms))

    counts = Counter()
    for i, j, k in combinations(range(6), 3):
        for cols in combinations(range(6), 3):
            s, t, r = overlap(j, i, cols), overlap(k, i, cols), overlap(k, j, cols)
            x, y, z = norm(s), norm(t), norm(r)
            a, b = product(product(s, r), (t[0] + t[1], -t[1]))
            p, J = x + y + z, 2*a + b
            chi = x*y + x*z + y*z - x*y*z - (p-9)*(p-18) + (p-15)*J
            value = 4*(27-3*p+J)**2*(9-p+J) - chi**2
            counts[value] += 1
    return dict(counts)


def reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise AssertionError(f"Control accepted by {check.__name__}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jaswal-pdf", type=Path)
    parser.add_argument("--topology-pdf", type=Path)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    ledger = json.loads((HERE / "2_dag.json").read_text())
    for name, digest in ledger["evidence_sha256"].items():
        require(sha256(EVIDENCE / name) == digest, f"Evidence digest mismatch for {name}")
    for key, file in [("J", args.jaswal_pdf), ("CT", args.topology_pdf)]:
        if file:
            require(sha256(file) == ledger["editions"][key]["pdf_sha256"], f"Wrong {key} PDF")
    visited = set()
    for row in ledger["claims"]:
        require(row["id"] not in visited and set(row["depends_on"]) <= visited,
                f"Missing, repeated or cyclic proof step at {row['id']}")
        edition = ledger["editions"][row["edition"]]
        require(1 <= row["pages"][0] <= row["pages"][1] <= edition["pages"], "Invalid page span")
        visited.add(row["id"])

    with ZipFile(EVIDENCE / "jaswal-assembly-lists.zip") as z:
        lists = {Path(n).stem: list(map(int, z.read(n).split())) for n in z.namelist()}
    jaswal_sets(lists)
    print("Jaswal Proposition 9.1: all 1,565 deposited survivor IDs partition exactly as 978 + 30 + 483 + 74.")
    with (EVIDENCE / "balls.tsv").open() as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    summary = json.loads((EVIDENCE / "seed-summary.json").read_text())
    fourier = json.loads((EVIDENCE / "fourier-shell.json").read_text())
    topology_rows(rows, summary, fourier)
    print("Topology: all 2,775 seed IDs, four restricted scopes and the separate 383,829-shell receipt agree.")
    fourier_matrix = [[i*j for j in range(6)] for i in range(6)]
    # The entries here are exponents of the cube root, converted to sixth-root indices.
    tao_rows = ["000000", "001221", "010122", "021012", "022101", "012210"]
    tao_matrix = [[2*int(x) for x in r] for r in tao_rows]
    require(corner_values(fourier_matrix) == {0: 400}, "Fourier corner invariant")
    require(corner_values(tao_matrix) == {0: 40, 243: 360}, "Tao corner invariant")
    print("Independent exact corner check: F6 has 400 zeros. Tao has 40 zeros and 360 values of 243.")
    if args.selftest:
        wrong = {**lists, "k5_records": [lists["k6_records"][0], *lists["k5_records"][1:]]}
        reject(jaswal_sets, wrong)
        duplicate = [rows[1], *rows[1:]]
        reject(topology_rows, duplicate, summary, fourier)
        wrong_scope = [dict(r, scope="all") if r["scope"] == "minimum-transition" else r for r in rows]
        reject(topology_rows, wrong_scope, summary, fourier)
        print("Rejected an equal-sized overlapping partition, a duplicate seed and widened transition scopes.")


if __name__ == "__main__":
    main()
