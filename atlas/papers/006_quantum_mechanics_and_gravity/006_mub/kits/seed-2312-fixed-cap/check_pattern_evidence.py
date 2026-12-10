"""Offline checks of the row inequalities and the region excluded by eight child balls."""

from fractions import Fraction
from functools import cache
import gzip
import hashlib
from io import BytesIO
import json
from pathlib import Path
import sys
import tarfile

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1]
sys.path.insert(0, str(PAPER / "code/python"))
sys.path.insert(0, str(PAPER / "manuscript/forced-rays/local-replacement"))
from ct_seed_geometry import CELL_IDS, EVIDENCE, TREE_HASH, rational, read_packet, solve
from integer_edges import phase_table
from pattern_geometry import row_intervals, row_margin


PADDING = Fraction(1, 2**53)


def check_empty_child_balls(packet, results):
    """Show that each padded nominal lower ball lies in its empty checked record."""
    seed = packet["seed"]
    r = rational(seed["r"])
    frame = list(map(rational, seed["Mth"]))
    matrix = [frame[i:i+4] for i in range(0, 16, 4)]
    lower_patterns = 0
    empty = set()
    for leaf in packet["leaves"]:
        bits = leaf["cell"]
        address = "".join(map(str, bits))
        methods = [row["method"] for row in results[address]]
        if not methods or set(methods) - {"row", "graph", "symmetry", "empty_boxes"}:
            raise ValueError(f"incomplete outcomes in {address}")
        if "symmetry" in methods:
            continue
        empty.add(address)
        lower_patterns += len(methods)
        record = leaf["chart"]
        if r <= 0 or record["Mth"] != seed["Mth"]:
            raise ValueError("invalid common chart frame")
        middle = [Fraction(2*bit - 1, 2) for bit in bits]
        shift = [rational(t) - rational(s) + r*sum(a*m for a, m in zip(row, middle))
                 for t, s, row in zip(seed["theta0"], record["theta0"], matrix)]
        displacement = solve(matrix, shift)
        distance_sq = sum(x*x for x in displacement)
        def strictly_contains(padding):
            clearance = rational(record["r"]) - r * (1 + padding)
            return clearance > 0 and clearance**2 > distance_sq

        if not strictly_contains(PADDING):
            raise ValueError(f"padded ball lacks strict containment in {address}")
        if address == "0000" and strictly_contains(2 * PADDING):
            raise ValueError("doubled-padding control unexpectedly passed")
    lower = {"".join(map(str, bits)) for bits in CELL_IDS if bits[2] == 0}
    if empty != lower or lower_patterns != 28:
        raise ValueError("the eight lower balls do not have the required empty patterns")
    return len(empty), lower_patterns


def check():
    domains = json.loads(gzip.decompress((HERE / "pattern-domains.json.gz").read_bytes()))
    hints = json.loads((HERE / "row-separators.json").read_bytes())
    report = json.loads((HERE / "pattern-replay.json").read_bytes())
    tree = (EVIDENCE / "tree.json").read_bytes()
    archive = (EVIDENCE / "leaves.tar").read_bytes()
    digest = hashlib.sha256(b"tree.json\0" + tree + b"leaves.tar\0" + archive).hexdigest()
    cells = {"".join(map(str, bits)) for bits in CELL_IDS}
    hint_bytes = json.dumps(hints, sort_keys=True, separators=(",", ":")).encode()
    if (digest != TREE_HASH or report["certificate_sha256"] != digest or report["seed"] != 2312
            or report["separator_sha256"] != hashlib.sha256(hint_bytes).hexdigest()):
        raise ValueError("wrong seed archive")
    if any(set(data) != cells for data in (domains, hints, report["cells"])):
        raise ValueError("incomplete seed address set")
    table = phase_table()
    checks = single = 0
    with tarfile.open(fileobj=BytesIO(archive)) as leaves:
        for cell in sorted(cells):
            data = domains[cell]
            with leaves.extractfile("leaves/1_" + "_".join(cell) + ".json.gz") as member:
                cert = json.loads(gzip.decompress(member.read()))["normal_form"]
            canonical = json.dumps(data, sort_keys=True).encode()
            if hashlib.sha256(canonical).hexdigest() != cert["pattern_sha256"]:
                raise ValueError(f"unbound pattern domains in {cell}")
            rows = report["cells"][cell]
            if len(rows) != len(data["cliques"]) or len(rows) != cert["pattern_count"]:
                raise ValueError(f"wrong pattern count in {cell}")
            expected = {str(i) for i, row in enumerate(rows) if row["method"] == "row"}
            if set(hints[cell]) != expected:
                raise ValueError(f"row witness inventory differs in {cell}")

            @cache
            def intervals(color):
                return row_intervals(data["bin_indices"][color], table)

            for key, weights in hints[cell].items():
                i = int(key)
                colors = data["cliques"][i]
                if colors != cert["patterns"][key]["colours"] or len(set(colors)) != 6:
                    raise ValueError(f"wrong colours for {cell}/{i}")
                lower = row_margin(colors, intervals, weights)
                if lower <= 0 or lower != rows[i]["margin_units"]:
                    raise ValueError(f"invalid row inequality for {cell}/{i}")
                checks += 1
                single += sum(w != 0 for w in weights) == 1
                if (cell, i) == ("1111", 25):
                    if row_margin(colors, intervals, [-w for w in weights]) > 0:
                        raise ValueError("reversed witness passed")
    if (checks, single) != (91, 34):
        raise ValueError("incomplete row derivation")
    balls, patterns = check_empty_child_balls(read_packet(), report["cells"])
    print(f"{checks} strict row exclusions, {single} single components, 16 domain hashes matched")
    print(f"{balls} closed balls of radius 1 + 2^-53 contained, all {patterns} of their patterns excluded")


if __name__ == "__main__":
    check()
