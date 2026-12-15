# SPDX-License-Identifier: Apache-2.0
"""Read the deposited tree for seed 2312 and replay its closed-cell geometry."""
import gzip
import hashlib
import json
import re
import tarfile
from fractions import Fraction
from itertools import product
from pathlib import Path

import ct_center_sides
import ct_side_continuation

EVIDENCE = Path(__file__).resolve().parents[2] / "evidence/ct/b2312"
CHART_HASH = "0b257de1c462baaf92b28999bc665a279eab7acb2c54e2a65ef39b37f329d525"
PARENT_PHASE_HASH = "0b0a0d463b500a0b9a5cb1b1239f5644bfa42922bae6c6837627496f0970e424"
TREE_HASH = "51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc"
# Canonical geometry fields projected by read_packet() from the four pinned source files.
PACKET_HASH = "1ee9ae43af65118d05f7e51244e053008ce0c0c48bad09b055dfaae9bed79bb4"
CELL_IDS = list(product(range(2), repeat=4))
HEX = re.compile(r"(-?)0x([0-9a-f]+)\.([0-9a-f]+)p([+-][0-9]+)")


def rational(encoded):
    match = HEX.fullmatch(encoded)
    if match is None:
        raise ValueError("invalid hex rational")
    sign, integer, fraction, exponent = match.groups()
    return int(sign + integer + fraction, 16) * Fraction(2) ** (int(exponent) - 4 * len(fraction))


def chart(record):
    return {k: record[k] for k in ("theta0", "Mth", "r", "k", "o")}


def read_packet(directory=EVIDENCE):
    seed = (directory / "seed-chart.json").read_bytes()
    if hashlib.sha256(seed).hexdigest() != CHART_HASH:
        raise ValueError("seed-chart digest")
    digest = hashlib.sha256()
    for filename in ("tree.json", "leaves.tar"):
        digest.update(filename.encode() + b"\0")
        digest.update((directory / filename).read_bytes())
    if digest.hexdigest() != TREE_HASH:
        raise ValueError("tree digest")
    tree = json.loads((directory / "tree.json").read_bytes())
    if (tree["schema"], tree["ball"], tree["root"]) != ("onetree-v2", 2312, [0, [0]*4]):
        raise ValueError("wrong root")
    leaves = []
    with tarfile.open(directory / "leaves.tar") as archive:
        names = [f"1_{a}_{b}_{c}_{d}" for a, b, c, d in CELL_IDS]
        if tree["tree"] != {"children": [{"normal_form": n} for n in names]}:
            raise ValueError("incomplete split")
        if sorted(archive.getnames()) != sorted(f"leaves/{n}.json.gz" for n in names):
            raise ValueError("unexpected archive members")
        for cell, name in zip(CELL_IDS, names):
            with archive.extractfile(f"leaves/{name}.json.gz") as member:
                data = json.loads(gzip.decompress(member.read()))
            if (data["schema"], data["ball"], data["level"], data["cell"]) != (
                    "tc-h-cell-input-v1", 2312, 1, list(cell)):
                raise ValueError("wrong leaf")
            record_hash = hashlib.sha256(json.dumps(data["record"], sort_keys=True).encode()).hexdigest()
            if data["record_sha256"] != record_hash or data["normal_form"]["record_sha256"] != record_hash:
                raise ValueError("leaf record digest")
            bounds = [[str(bit-1), str(bit)] for bit in cell]
            if data["record"]["gauge"] != "hor":
                raise ValueError("unsupported phase gauge")
            leaves.append(dict(cell=list(cell), bounds=bounds, chart=chart(data["record"]),
                               horizontal_phases=data["record"]["P"], horizontal_tangent=data["record"]["U"]))
    parent_bytes = (directory / "parent-phases.json").read_bytes()
    if hashlib.sha256(parent_bytes).hexdigest() != PARENT_PHASE_HASH:
        raise ValueError("parent phase digest")
    parent = json.loads(parent_bytes)
    if parent["gauge"] != "hor":
        raise ValueError("unsupported parent phase gauge")
    return dict(seed=json.loads(seed), parent_phases=parent["P"], parent_tangent=parent["U"], leaves=leaves)


def solve(matrix, rhs):
    rows = [row + [value] for row, value in zip(matrix, rhs)]
    for i in range(4):
        pivot = next((j for j in range(i, 4) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("singular frame")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [v/scale for v in rows[i]]
        for j in range(4):
            if i != j:
                weight = rows[j][i]
                rows[j] = [a-weight*b for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def replay(packet):
    seed, leaves = packet["seed"], packet["leaves"]

    def refuse(reason, cell=None):
        return dict(seed=2312, refusal=reason, cell=cell)

    if len(leaves) != 16:
        return refuse("incomplete_split")
    if len(seed["Mth"]) != 16 or len(seed["theta0"]) != 4:
        raise ValueError("expected a four-dimensional seed chart")
    frame = list(map(rational, seed["Mth"]))
    matrix = [frame[i:i+4] for i in range(0, 16, 4)]
    radius = rational(seed["r"])
    if radius <= 0:
        return refuse("nonpositive_seed_radius")
    seed_angles = list(map(rational, seed["theta0"]))
    parent = list(map(rational, packet["parent_phases"]))
    parent_tangent = list(map(rational, packet["parent_tangent"]))
    if (len(parent) != 36 or not ct_center_sides.verify(seed_angles, parent, seed["o"]) or
            not ct_side_continuation.verify(seed_angles, matrix, parent, parent_tangent, radius)):
        return refuse("parent_side_not_certified")
    for leaf, bits in zip(leaves, CELL_IDS):
        cell = list(bits)
        expected = [(b-1, b) for b in bits]
        bounds = [tuple(map(Fraction, pair)) for pair in leaf["bounds"]]
        if leaf["cell"] != cell or bounds != expected:
            return refuse("incomplete_split", cell)
        rec = leaf["chart"]
        if len(rec["theta0"]) != 4:
            raise ValueError("expected a four-dimensional leaf chart")
        if any(seed[k] != rec[k] for k in ("Mth", "k", "o")):
            return refuse("chart_changed", cell)
        middle = [Fraction(a+b, 2) for a, b in bounds]
        shift = [rational(a)-rational(b) + radius*sum(v*c for v, c in zip(row, middle))
                 for a, b, row in zip(seed["theta0"], rec["theta0"], matrix)]
        offset = solve(matrix, shift)
        margin = rational(rec["r"]) - radius
        if margin <= 0 or margin**2 <= sum(x*x for x in offset):
            return refuse("cell_not_contained", cell)
        angles = [rational(x) for x in rec["theta0"]]
        phases = [rational(x) for x in leaf["horizontal_phases"]]
        if len(phases) != 36 or not ct_center_sides.verify(angles, phases, rec["o"]):
            return refuse("center_side_not_certified", cell)
        if not ct_center_sides.center_completion(angles, phases):
            return refuse("center_completion_not_certified", cell)
        tangent = [rational(v) for v in leaf["horizontal_tangent"]]
        if not ct_side_continuation.verify(angles, matrix, phases, tangent, rational(rec["r"])):
            return refuse("whole_ball_side_not_certified", cell)
        anchor = solve(matrix, [a-b for a,b in zip(seed_angles, angles)])
        if (sum(x*x for x in anchor) >= rational(rec["r"])**2 or
                not ct_side_continuation.shared_anchor(parent, phases, tangent, anchor)):
            return refuse("parent_overlap_not_certified", cell)
    canonical = json.dumps(packet, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(canonical).hexdigest() != PACKET_HASH:
        return {"refusal": "geometry_packet_digest"}
    return dict(seed=2312, scope="all", splits=1, cells_contained=16, whole_ball_side_branches=32,
                parent_side_overlaps=32, center_side_roots=32, center_unitary_completions=16,
                normal_form_leaves_replayed=0)


if __name__ == "__main__":
    print(json.dumps(replay(read_packet()), sort_keys=True))
