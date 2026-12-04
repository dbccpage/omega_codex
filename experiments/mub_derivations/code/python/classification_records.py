# SPDX-License-Identifier: Apache-2.0
"""Audit the two published classifications at the level of record IDs and scopes."""
from collections import Counter
import csv
from decimal import Decimal
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from zipfile import ZipFile

EVIDENCE = Path(__file__).resolve().parents[2] / "evidence/classification"
DIGESTS = {
    "balls.tsv": "280e0beb1ae927215bb58887992de416a165d97be242d4b0e7940a63801d0757",
    "fourier-shell.json": "1becc6559bdfd5c13e7c863e7679af49b95a2721add7402f882d51f741b9b93e",
    "jaswal-assembly-lists.zip": "731c5efb409c9d7869b4493f0e35240eda480b22731f08239bd4c5020fc313cb",
    "seed-summary.json": "d0b1e054a6290babe0e212c4b37ffa5bb548fe049f8be1b699a0a5b9465b543e",
}


def jaswal(raw):
    with ZipFile(BytesIO(raw)) as archive:
        lists = {Path(name).stem: list(map(int, archive.read(name).split())) for name in archive.namelist()}
        names = ("L_g13", "L016", "final_2c", "new016_2c", "S1", "S2", "S3", "k5_records", "k6_records")
        if sorted(lists) != sorted(names) or len(archive.namelist()) != len(names):
            raise ValueError("assembly list names differ")
    if [len(lists[key]) for key in names] != [1194, 371, 714, 264, 3, 26, 1, 483, 74]:
        raise ValueError("assembly list sizes differ")
    for name in names:
        first = name in ("L_g13", "final_2c")
        last = name in ("L016", "new016_2c")
        if any(i < (5934 if last else 0) or i >= (5934 if first else 8630) for i in lists[name]):
            raise ValueError("assembly record outside the declared range")
    survivors = Counter(lists[names[0]] + lists[names[1]])
    terminals = Counter(i for name in names[2:] for i in lists[name])
    if survivors != terminals or set(survivors.values()) != {1}:
        raise ValueError("survivor and terminal partitions differ")
    return dict(survivors=len(survivors), two_circulant=len(lists["final_2c"])+len(lists["new016_2c"]),
                sink_layers=[len(lists[k]) for k in ("S1", "S2", "S3")],
                k5=len(lists["k5_records"]), k6=len(lists["k6_records"]))


def topology(rows, summary, shell):
    if (sorted(int(r["ball"]) for r in rows) != list(range(2775))
            or any(r["verdict"] != "CLOSED" or r["scope"] not in ("minimum-transition", "all") for r in rows)):
        raise ValueError("seed partition or scope differs")
    restricted = sorted(int(r["ball"]) for r in rows if r["scope"] == "minimum-transition")
    if restricted != [1035, 1217, 1622, 2705] or restricted != summary["minimum_transition"]:
        raise ValueError("restricted seed scopes differ")
    sizes = [int(r["certificate_bytes"]) for r in rows]
    if min(sizes) < 0 or any(not re.fullmatch("[a-f0-9]{64}", r["certificate_sha256"]) for r in rows):
        raise ValueError("invalid certificate size or digest")
    trees = sum(v > 0 for v in sizes)
    direct = len(rows)-trees
    if (trees != 402 or summary["trees"]["balls"] != trees or summary["whole_ball_native"]["balls"] != direct
            or summary["closed"] != len(rows) or summary["balls"] != len(rows)):
        raise ValueError("seed summary counts differ")
    account = shell["account"]
    if (account["core_status"] != "CERTIFIED" or account["status"] != "CERTIFIED" or
            any(account[key] != 383829 for key in ("shell_required", "shell_tested", "shell_closed")) or
            any(account[key] != [] for key in ("shell_unresolved", "shell_untested"))):
        raise ValueError("Fourier shell counts differ")
    return dict(seed_ids=len(rows), tree_roots=trees, direct_roots=direct, minimum_transition=restricted,
                reported_closed_shell_cells=account["shell_closed"])


def report(directory=EVIDENCE):
    data = {name: (Path(directory)/name).read_bytes() for name in DIGESTS}
    rows = list(csv.DictReader(data["balls.tsv"].decode().splitlines(), delimiter="\t"))
    assembly = jaswal(data["jaswal-assembly-lists.zip"])
    seeds = topology(rows, json.loads(data["seed-summary.json"], parse_float=Decimal),
                     json.loads(data["fourier-shell.json"], parse_float=Decimal))
    actual = {name: sha256(raw).hexdigest() for name, raw in data.items()}
    if actual != DIGESTS:
        raise ValueError("classification record source digest differs")
    return dict(authority_effect="None", scope="published_record_accounting",
                jaswal=assembly, cwt=seeds, source_sha256=actual)
