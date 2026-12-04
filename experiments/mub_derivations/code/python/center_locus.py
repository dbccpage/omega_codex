"""Replay Erlwein's deposited split-prime jet and cubic-locus calculations."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ARCHIVE = Path(__file__).resolve().parents[2] / "kits/one-equator-three-axes/proofs/T1-center-proof.zip"
SOURCES = {
    "analytic/check_double_point_rank.py": "bb2dae69f2f859a391f6566689bfc2637e2fecc61e4251441e776904272ba291",
    "analytic/check_cubic_locus.py": "bd8a4a6c33b8f70f61018e68af946f641cc15279bb0c9fff0255992eee6b2f45",
    "input/mub6_t1_exact_attainment.py": "fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869",
}


def replay_sources(directory):
    with ZipFile(ARCHIVE) as archive:
        for name, expected in SOURCES.items():
            data = archive.read(name)
            if sha256(data).hexdigest() != expected:
                raise ValueError(f"center source digest differs for {name}")
            dest = directory / name
            dest.parent.mkdir(exist_ok=True)
            dest.write_bytes(data)
    runs = []
    for name in ("check_double_point_rank", "check_cubic_locus"):
        output = directory / (name + ".json")
        subprocess.run([sys.executable, "-E", "-s", "-B", directory/"analytic"/(name+".py"),
                        "--output", output], cwd=directory, check=True, stdout=subprocess.DEVNULL)
        runs.append(json.loads(output.read_bytes())["runs"])
    return runs


def report():
    with TemporaryDirectory() as tmp:
        jet_runs, locus_runs = replay_sources(Path(tmp))
    jets, loci = [], []
    for jet, loc in zip(jet_runs, locus_runs, strict=True):
        p = jet["prime"]
        if loc["prime"] != p:
            raise ValueError("different specializations")
        ordered = jet["minor_rows_in_pivot_order"]
        swaps = sum(x > y for j, y in enumerate(ordered) for x in ordered[:j])
        determinant = ((-1)**(swaps % 2) * jet["minor_determinant_in_pivot_order_mod_p"]) % p
        jets.append(dict(prime=p, zeta24=jet["zeta24"], radical=jet["positive_radical_symbol_image"],
                         ray_count=jet["ray_count"], rows=jet["rows"], columns=jet["columns"],
                         rank=jet["rank_mod_p"], minor_determinant=determinant))
        quartic, = [row for row in loc["ranks"] if row["degree"] == 4]
        loci.append(dict(prime=p, ray_count=jet["ray_count"], cubic_eval_rank=loc["cubic_eval_rank"],
                         vanishing_cubic_dimension=loc["vanishing_cubic_dimension"],
                         quartic_rank=quartic["rank"], quartic_ambient=quartic["cols"]))
    if ([j["prime"] for j in jets] != [1009, 1033] or
            any((j["rows"], j["columns"], j["rank"]) != (132, 1048, 132) for j in jets) or
            any((r["ray_count"], r["cubic_eval_rank"], r["vanishing_cubic_dimension"],
                 r["quartic_rank"], r["quartic_ambient"]) != (36, 36, 20, 90, 126) for r in loci)):
        raise ValueError("center ranks differ")
    return dict(authority_effect="None", accepted=True, kernel_dimension=jets[0]["columns"]-jets[0]["rank"],
                jets=jets, loci=loci)
