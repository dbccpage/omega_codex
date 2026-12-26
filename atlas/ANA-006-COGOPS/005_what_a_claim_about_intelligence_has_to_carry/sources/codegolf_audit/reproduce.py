"""Reproduce the frozen code-golf arithmetic and a separate Life-method model."""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import itertools
import json
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LANGUAGES = ("js", "py", "cc")
ASTRA = "gpt-6.2-astra-max"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def extracted_csv(data):
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(("problem_id", "problem_name", "language", "best_bytes",
                     "astra_bytes", "human_bytes"))
    require(len(data["problems"]) == 32 and len(data["languages"]) == 8,
            "Unexpected source dimensions")
    require(len({p["id"] for p in data["problems"]}) == 32,
            "Duplicate source problem ID")
    checked = 0
    for problem in data["problems"]:
        for cell in problem["cells"].values():
            sizes = [e["size"] for e in cell["entries"].values()
                     if e.get("size") is not None]
            if cell["known_best"] is not None:
                sizes.append(cell["known_best"])
            require(cell["best"] == min(sizes), "Inconsistent best-known size")
            checked += 1
        for language in LANGUAGES:
            cell = problem["cells"][language]
            writer.writerow((problem["id"], problem["name"], language,
                             cell["best"], cell["entries"][ASTRA]["size"],
                             cell["entries"]["humans"]["size"]))
    require(checked == 256, "Incomplete source cells")
    return output.getvalue().encode("utf-8")


def reference_life(board):
    height, width = len(board), len(board[0])
    result = []
    for y in range(height):
        row = ""
        for x in range(width):
            neighbors = sum(
                int(board[i][j])
                for i in range(max(0, y-1), min(height, y+2))
                for j in range(max(0, x-1), min(width, x+2))
                if (i, j) != (y, x)
            )
            row += str(int(neighbors == 3 or
                           (board[y][x] == "1" and neighbors == 2)))
        result.append(row)
    return result


def modeled_life(board):
    """Handwritten Python 3 model, not execution of the Python 2 submission.

    For binary string boards, the original's Python 2 list ordering selects
    strings versus tuples. We make that branch explicit. Repr-based counting,
    fixed padding, zip truncation and output formatting are modeled here.
    """
    padding = ["z" * 99]
    result = []
    for block in zip(board, padding + board, board[1:] + padding):
        if isinstance(board[0], str):
            result.append(repr(modeled_life(list(zip(*block))))[1::3])
        else:
            result.append(int(4 < repr(block * 2).count("1", 4) < 8))
    return result


def read_upstream(row, cache):
    if cache is not None:
        raw = (cache / row["path"]).read_bytes()
    else:
        curl = shutil.which("curl.exe") or shutil.which("curl")
        require(curl is not None, "curl is required for upstream retrieval")
        command = [curl, "--location", "--fail", "--silent", "--show-error",
                   "--max-time", "45", "--max-filesize", "1048576", row["url"]]
        raw = subprocess.run(command, check=True, capture_output=True).stdout
    require(len(raw) == row["bytes"], "Source byte count differs: " + row["path"])
    require(digest(raw) == row["sha256"], "Source hash differs: " + row["path"])
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(blob == row["git_blob_sha"], "Git blob differs: " + row["path"])
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-upstream", action="store_true",
                        help="Verify pinned public source bytes and extraction")
    parser.add_argument("--upstream-dir", type=Path,
                        help="Use an existing source cache instead of downloading")
    args = parser.parse_args()
    require(args.verify_upstream or args.upstream_dir is None,
            "--upstream-dir requires --verify-upstream")
    manifest = json.loads((ROOT / "source_manifest.json").read_text())
    for name, expected in manifest["local_inputs"].items():
        require(digest((ROOT / name).read_bytes()) == expected, "Local input differs: " + name)

    upstream_verified = False
    if args.verify_upstream:
        source = {r["path"]: read_upstream(r, args.upstream_dir)
                  for r in manifest["files"]}
        data = json.loads(source["data.json"])
        require(extracted_csv(data) == (ROOT / "cells_96.csv").read_bytes(),
                "The numeric extract differs from the pinned dataset")
        selected = json.loads(source["solutions/04.json"])["py"][ASTRA].encode()
        require(selected == (ROOT / "astra_life.py2.txt").read_bytes(),
                "Selected source differs")
        require(source["tests/04.jsonl"] == (ROOT / "life_cases.jsonl").read_bytes(),
                "Public test vectors differ")
        require(len(selected) == 103, "Unexpected source length")
        for competitor in data["competitors"]:
            if competitor["id"] in (ASTRA, "humans"):
                require(competitor["scores"]["contested"]["text"] ==
                        manifest["displayed_scores"][competitor["id"]],
                        "Displayed score differs")
        upstream_verified = True

    rows = list(csv.DictReader((ROOT / "cells_96.csv").open(newline="", encoding="utf-8")))
    require(len(rows) == 96, "Expected 96 comparison cells")
    require({(r["problem_id"], r["language"]) for r in rows} ==
            {(f"{i:02d}", lang) for i in range(1, 33) for lang in LANGUAGES},
            "Missing or duplicate problem/language cells")
    sums = {"astra": Fraction(), "humans": Fraction()}
    wins = {"astra_shorter": 0, "tied": 0, "human_shorter": 0}
    languages = {}
    for lang in LANGUAGES:
        group = [r for r in rows if r["language"] == lang]
        totals = {"astra": Fraction(), "humans": Fraction()}
        counts = dict.fromkeys(wins, 0)
        for row in group:
            b, a, h = (int(row[k]) for k in ("best_bytes", "astra_bytes", "human_bytes"))
            require(0 < b <= a and b <= h, "Invalid positive source lengths")
            for who, size in (("astra", a), ("humans", h)):
                value = Fraction(b, size) ** 2
                totals[who] += value
                sums[who] += value
            key = "astra_shorter" if a < h else "human_shorter" if h < a else "tied"
            counts[key] += 1
            wins[key] += 1
        languages[lang] = {
            "scores_percent": {k: round(float(v / 32 * 100), 6) for k, v in totals.items()},
            "pairwise": counts,
        }
    displayed = {"astra": ASTRA, "humans": "humans"}
    for key, competitor in displayed.items():
        require(f"{float(sums[key] / 96 * 100):.3f}%" ==
                manifest["displayed_scores"][competitor], "Aggregate mismatch")
    local_patterns = 0
    for bits in itertools.product((0, 1), repeat=9):
        center, neighbors = bits[4], sum(bits) - bits[4]
        require((4 < 2 * neighbors + center < 8) ==
                (neighbors == 3 or center == 1 and neighbors == 2),
                "Local-rule mismatch")
        local_patterns += 1
    small_boards = 0
    for height, width in itertools.product(range(1, 4), repeat=2):
        for bits in itertools.product("01", repeat=height * width):
            board = ["".join(bits[y*width:(y+1)*width]) for y in range(height)]
            require(modeled_life(board) == reference_life(board), "Small-board mismatch")
            small_boards += 1
    cases = [json.loads(line) for line in (ROOT / "life_cases.jsonl").read_text().splitlines()]
    for case in cases:
        board = case["input"][0]
        require(reference_life(board) == case["output"], "Reference/public-output mismatch")
        require(modeled_life(board) == case["output"], "Model/public-output mismatch")
    wide = ["0" * 100]
    original_width, modeled_width = len(reference_life(wide)[0]), len(modeled_life(wide)[0])
    require((original_width, modeled_width) == (100, 99), "Width boundary not reproduced")
    result = {
        "repository_revision": manifest["revision"],
        "upstream_bytes_and_extract_verified": upstream_verified,
        "comparison_cells": 96,
        "scores_percent": {k: round(float(v / 96 * 100), 6) for k, v in sums.items()},
        "astra_minus_humans_percentage_points":
            round(float((sums["astra"] - sums["humans"]) / 96 * 100), 6),
        "pairwise": wins, "per_language": languages,
        "life_method": {
            "source_bytes": len((ROOT / "astra_life.py2.txt").read_bytes()),
            "local_patterns_checked": local_patterns,
            "small_boards_checked": small_boards,
            "published_cases_checked": len(cases),
            "published_max_width": max(len(c["input"][0][0]) for c in cases),
            "width_100_countermodel": {"reference_width": original_width, "modeled_width": modeled_width},
            "original_python2_submission_executed": False,
            "scope": "Python 3 handwritten model; no original PyPy 2.3.1 sandbox replay.",
        },
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
