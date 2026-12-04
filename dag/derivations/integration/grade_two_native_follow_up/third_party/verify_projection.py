"""Check the Lean third-party census inputs against the pinned detailed trees."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "grade_three_identification"))
from replay import FULL, GENESES, MEASURES, PIN, SHA, require  # noqa: E402


def project(full: dict) -> list[int]:
    plain_r = [tree for tree in full["trees"] if tree["reading"] == "R" and not tree["alternate"]]
    keyed = {(tree["genesis"], tree["measure"]): tree for tree in plain_r}
    keys = [(genesis, measure) for genesis in GENESES for measure in MEASURES]
    require(len(keyed) == len(plain_r) == len(keys) and set(keyed) == set(keys), "plain-R coverage")
    changed = []
    for key in keys:
        count = 0
        for edge in keyed[key]["edges"]:
            match = re.fullmatch(r"identify\((\d+), (\d+)\)", edge["challenge"])
            require(match is not None, "a plain-R edge has no identification pair")
            pair = set(map(int, match.groups()))
            third_parties = edge["info"]["third_party_changed"]
            require(isinstance(third_parties, list) and all(type(i) is int and i >= 0 for i in third_parties),
                    "invalid third-party index list")
            require(len(set(third_parties)) == len(third_parties) and pair.isdisjoint(third_parties),
                    "changed-profile list contains a duplicate or target datum")
            count += bool(third_parties)
        changed.append(count)
    return changed


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="19L57G1 checkout containing the pinned commit")
    args = parser.parse_args()
    compressed = subprocess.check_output(["git", "-C", args.checkout, "show", f"{PIN}:{FULL}"])
    detailed = gzip.decompress(compressed)
    require(hashlib.sha256(detailed).hexdigest() == SHA, "unexpected decompressed export digest")
    rows = project(json.loads(detailed))
    lean = HERE.parents[4] / "fm/lean/ProofChecks/Reasoning/GradeThree/ThirdPartyCensus.lean"
    expected = "def changed : List Nat := [" + ", ".join(map(str, rows)) + "]"
    marker = "def changed : List Nat := "
    actual = [line for line in lean.read_text(encoding="utf-8").splitlines() if line.startswith(marker)]
    require(actual == [expected], "archived third-party count inputs differ from Lean")
    print(f"All {len(rows)} plain-R runs match the Lean inputs, with {sum(rows)} changed-profile edges.")


if __name__ == "__main__":
    main()
