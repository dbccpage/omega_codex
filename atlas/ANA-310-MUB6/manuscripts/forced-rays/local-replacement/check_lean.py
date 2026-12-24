"""Run the two Lean entry points against every bundled direct-input certificate."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from verify import HERE, read_seed_inputs, require


def run(lean):
    data = HERE/"data"
    seeds = json.loads((data/"results.json").read_text())["seeds"]
    inputs = {sid: read_seed_inputs(data, sid, meta) for sid, meta in seeds.items()}
    subprocess.run([lean,str(HERE/"ForcedRay.lean")],check=True)
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        for sid,meta in sorted(seeds.items()):
            bins, owners, colors = (temp/name for name in ("bins", "owners", "colors"))
            raw_bins, raw_owners, raw_colors = inputs[sid]
            bins.write_bytes(raw_bins)
            owners.write_bytes(raw_owners)
            colors.write_bytes(raw_colors)
            audit = [lean,"--run",str(HERE/"CheckColors.lean")]
            result = subprocess.run([*audit,str(bins),str(owners),str(colors)],
                                    check=True,capture_output=True,text=True)
            v = meta["checked"]
            expected = f'{v["bins"]} {v["inside"]} {v["monochromatic_pairs"]}'
            require(result.stdout.strip()==expected, f"Lean counts differ on {sid}")
            print(sid, expected,flush=True)
            if sid == "2312":
                bad = temp/"bad-colors"
                bad.write_bytes(bytes(len(raw_colors)))
                rejected = subprocess.run([*audit,str(bins),str(owners),str(bad)],
                                          capture_output=True,text=True)
                require(rejected.returncode != 0 and "same-color overlap unresolved" in rejected.stderr,
                        "Lean accepted the all-one-color substitution")
                print("all-one-color substitution rejected",flush=True)
                # Both entries have the same exterior owner. The old counters
                # remained 13956 186 33409 after this substitution.
                repeated_bins = temp/"repeated-bins"
                repeated_bins.write_bytes(raw_bins[:5*34] + raw_bins[5*4:5*5] + raw_bins[5*35:])
                rejected = subprocess.run([*audit,str(repeated_bins),str(owners),str(colors)],
                                          capture_output=True,text=True)
                require(rejected.returncode != 0 and "repeated bin" in rejected.stderr,
                        "Lean accepted the repeated-bin substitution")
                print("repeated-bin substitution rejected",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    run(parser.parse_args().lean)
