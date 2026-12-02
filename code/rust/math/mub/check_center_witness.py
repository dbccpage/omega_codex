"""Reproduce the coefficient fixture with Erlwein's pinned, standard-library field arithmetic."""

from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile


def fixture():
    repo = Path(__file__).resolve().parents[4]
    kit = repo / "experiments/noah_invariant_systems_mub/2_mub_invariant_systems_20261201"
    archive = kit / "One_equator_three_axes_verification/proofs/T1-center-proof.zip"
    member = "input/mub6_t1_exact_attainment.py"
    with ZipFile(archive) as deposited:
        source = deposited.read(member)
    if sha256(source).hexdigest() != "fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869":
        raise ValueError("center witness source digest differs")
    ns = {"__name__": "deposited_center", "__file__": member}
    exec(compile(source, member, "exec"), ns)
    lift = ns["cyc_to_l1"]
    rows = [ns["DELTA"]]
    for w0, w1 in zip(ns["W0"], ns["W1"], strict=True):
        coord = lift(ns["LAM00"] * w0) + ns["LAM01"] * lift(w1)
        rows.extend((coord.p, coord.q))
    return "".join(" ".join(map(str, row.a)) + "\n" for row in rows)


if __name__ == "__main__":
    if fixture() != Path(__file__).with_name("center_witness.txt").read_text():
        sys.exit("center_witness.txt differs from the deposit")
