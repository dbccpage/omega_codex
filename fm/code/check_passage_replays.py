"""Check the version 1 Lean export against the repository's independent passage simulator.

From fm/lean, run:
  lake env lean --run verification/ExportPassageCases.lean | python3 ../code/check_passage_replays.py
"""

import hashlib
import json
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LEAN_ROOT = REPO / "fm" / "lean"
PRIMITIVES = REPO / (
    "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/primitives"
)
sys.path.insert(0, str(PRIMITIVES))
from primitives.code.primitive_passage import col_ok, obst_p, preplay, pstep, refine_ok, sep_p


def blob_id(path):
    content = path.read_bytes()
    return hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a natural number")
    return value


def column(value):
    if not isinstance(value, list):
        raise ValueError("expected a column of positions")
    return tuple(map(natural, value))


def event(wire):
    match wire:
        case ["halt" | "declareObs" as tag]:
            return (tag,)
        case ["admitOcc" | "setBudget" as tag, n]:
            return (tag, natural(n))
        case ["setLicense", flag] if type(flag) is bool:
            return ("setLicense", flag)
        case ["assertWit" | "admitWit" | "protect" | "refuse" as tag, i, j]:
            return (tag, natural(i), natural(j))
        case ["addCol", cells]:
            return ("addCol", column(cells))
        case ["refineCol", cells, p]:
            return ("refineCol", column(cells), natural(p))
        case _:
            raise ValueError(f"unknown or malformed event {wire!r}")


def same_state(wire, state):
    # Comparing JSON distinguishes a Boolean from 0 or 1 even within a pair store.
    return json.dumps(wire, sort_keys=True) == json.dumps(state.json(), sort_keys=True)


def accept(row):
    pair = column(row["demand"])
    if len(pair) != 2:
        raise ValueError("expected one ordered demand pair")
    price = natural(row["cost"])
    source = preplay([event(item) for item in row["history"]])
    if not same_state(row["source"], source) or not obst_p(source, *pair):
        return False
    move = event(row["operation"])
    match move:
        case ("addCol", cells):
            authorized = source.licensed and col_ok(source, cells)
            policy = "projectOldReport"
        case ("refineCol", cells, p):
            authorized = refine_ok(source, cells, p)
            policy = "keepProtectedSeparations"
        case _:
            raise ValueError("certificate operation must add or refine a column")

    if source.halted or source.budget == 0 or not authorized or row["policy"] != policy:
        return False
    target = pstep(source, move)
    if not same_state(row["target"], target) or obst_p(target, *pair):
        return False
    if price != 1 or source.budget != target.budget + price:
        return False
    if source.obs is None or target.obs is None:
        return False
    if policy == "projectOldReport":
        return target.obs[:-1] == source.obs
    return all(
        not sep_p(source.obs, i, j) or sep_p(target.obs, i, j)
        for i, j in source.prot
    )


def compare(packet):
    if packet.get("schema") != "aleph.passage-certificate.v1":
        raise ValueError("unrecognized passage certificate schema")
    if packet.get("sourceModule") != "Aleph.«0.3.3.0.0.Passage»" or (
        packet.get("soundness") != "Aleph.PassageCertificates.check_iff_certificate"
    ):
        raise ValueError("unrecognized transition or soundness theorem")
    sources = {
        "sourceBlob": LEAN_ROOT / "Aleph/0.3.3.0.0.Passage.lean",
        "checkerBlob": LEAN_ROOT / "Aleph/0.8.2.0.0.PassageCertificates.lean",
        "simulatorBlob": PRIMITIVES / "primitives/code/primitive_passage.py",
    }
    for key, source in sources.items():
        if packet.get(key) != blob_id(source):
            raise ValueError(f"{key} does not match {source.name}")
    rows = packet["cases"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected finite replay examples")
    accepted = 0
    for row in rows:
        result = accept(row)
        if result is not row["accepted"]:
            raise ValueError(f"replay disagrees with Lean for {row['name']!r}")
        accepted += int(result)
    return len(rows), accepted


if __name__ == "__main__":
    try:
        count, accepted = compare(json.load(sys.stdin))
    except (KeyError, OSError, TypeError, ValueError) as error:
        raise SystemExit(f"invalid passage replay: {error}") from error
    print(f"{count} Lean verdicts matched independent replay ({accepted} accepted, {count - accepted} rejected).")
