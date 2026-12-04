"""Run the two Lean entry points against every bundled direct-input certificate."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

from verify import HERE, require


def run(lean):
    subprocess.run([lean,str(HERE/"ForcedRay.lean")],check=True)
    data = HERE/"data"
    seeds = json.loads((data/"results.json").read_text())["seeds"]
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        for sid,meta in sorted(seeds.items()):
            bins, owners = temp/"bins", temp/"owners"
            bins.write_bytes(gzip.decompress((data/f"{sid}.bins.gz").read_bytes()))
            owners.write_bytes(gzip.decompress((data/f"{sid}.owners.gz").read_bytes()))
            colors = data/f"{sid}.colors"
            audit = [lean,"--run",str(HERE/"CheckColors.lean"),str(bins),str(owners)]
            result = subprocess.run([*audit,str(colors)],check=True,capture_output=True,text=True)
            v = meta["checked"]
            expected = f'{v["bins"]} {v["inside"]} {v["monochromatic_pairs"]}'
            require(result.stdout.strip()==expected, f"Lean counts differ on {sid}")
            print(sid, expected,flush=True)
            if sid == "2312":
                bad = temp/"colors"
                bad.write_bytes(bytes(len(colors.read_bytes())))
                rejected = subprocess.run([*audit,str(bad)],capture_output=True,text=True)
                require(rejected.returncode != 0 and "same-color overlap unresolved" in rejected.stderr,
                        "Lean accepted the all-one-color substitution")
                print("all-one-color substitution rejected",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    run(parser.parse_args().lean)
