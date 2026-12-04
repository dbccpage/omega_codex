"""Which address coordinates preserve the archive's existential leaf verdict?"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import tarfile

from try_projection import TREE_HASH


def analyze(evidence):
    digest = sha256()
    for name in ("tree.json", "leaves.tar"):
        digest.update(name.encode() + b"\0" + (evidence / name).read_bytes())
    if digest.hexdigest() != TREE_HASH:
        raise ValueError("wrong seed 2312 certificate")
    tree = json.loads((evidence / "tree.json").read_text())
    addresses = list(product((0, 1), repeat=4))
    names = ["1_" + "_".join(map(str, bits)) for bits in addresses]
    if (tree["ball"], tree["root"], tree["tree"]["children"]) != (
        2312,
        [0, [0] * 4],
        [{"normal_form": n} for n in names],
    ):
        raise ValueError("wrong tree or split")
    rows = {}
    with tarfile.open(evidence / "leaves.tar") as archive:
        for bits, name in zip(addresses, names):
            member = archive.extractfile("leaves/" + name + ".json.gz")
            leaf = json.loads(gzip.decompress(member.read()))
            form = leaf["normal_form"]
            record_hash = sha256(
                json.dumps(leaf["record"], sort_keys=True).encode()
            ).hexdigest()
            if (tuple(leaf["cell"]), leaf["record_sha256"], form["record_sha256"]) != (
                bits,
                record_hash,
                record_hash,
            ):
                raise ValueError(f"wrong record binding for {bits}")
            patterns = form["patterns"]
            if set(patterns) != {str(i) for i in range(form["pattern_count"])}:
                raise ValueError(f"incomplete pattern indices in {bits}")
            counts = Counter(p["status"] for p in patterns.values())
            if set(counts) - {"CLASSIFIED", "EXCLUDED"}:
                raise ValueError(f"unknown verdict in {bits}")
            rows[bits] = dict(
                excluded=counts["EXCLUDED"], classified=counts["CLASSIFIED"]
            )
    sufficient = []
    for size in range(5):
        for kept in combinations(range(4), size):
            fibers = {}
            for bits, counts in rows.items():
                key = tuple(bits[i] for i in kept)
                fibers.setdefault(key, set()).add(bool(counts["classified"]))
            if all(len(v) == 1 for v in fibers.values()):
                sufficient.append([i + 1 for i in kept])
    expected = [
        list(kept)
        for s in range(5)
        for kept in combinations(range(1, 5), s)
        if 3 in kept
    ]
    if sufficient != expected:
        raise ValueError("coordinate sufficiency did not reproduce")
    sides = []
    for bit in (0, 1):
        group = [v for bits, v in rows.items() if bits[2] == bit]
        sides.append(
            dict(
                third_bit=bit,
                leaves=len(group),
                classified_leaves=sum(bool(v["classified"]) for v in group),
                classified_patterns=sum(v["classified"] for v in group),
                excluded_patterns=sum(v["excluded"] for v in group),
            )
        )
    return dict(
        certificate_sha256=digest.hexdigest(),
        totals_by_third_bit=sides,
        sufficient_coordinate_sets_one_indexed=sufficient,
        leaves={"".join(map(str, b)): v for b, v in rows.items()},
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    print(json.dumps(analyze(p.parse_args().evidence), indent=2))
