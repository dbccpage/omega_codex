"""Run the logic proofs and independent numerical Lean replays for both overlap certificates."""
import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from region_pairs import FILES, ROOT, read_tile
from verify import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    require(lean is not None, "Lean executable unavailable")
    version = subprocess.check_output([lean, "--version"], text=True)
    print(version.strip(), flush=True)
    repo = args.repo.resolve()
    specs = json.loads((HERE/"regions.json").read_bytes())
    results = json.loads((HERE/"edge-results.json").read_bytes())
    with TemporaryDirectory() as temp:
        work = Path(temp)
        (work/"MUB").mkdir()
        env = {**os.environ, "LEAN_PATH": str(work)}
        for source, output in [(repo/"fm/lean/Math/MUB/CombinatorialGluing.lean", work/"MUB/CombinatorialGluing.olean"),
                               (HERE.parent/"ForcedRay.lean", work/"ForcedRay.olean")]:
            subprocess.run([lean, "-o", str(output), str(source)], check=True, cwd=repo, env=env)
        for source in ("QuartetLanding.lean", "TwoProducts.lean"):
            subprocess.run([lean, str(HERE/source)], check=True, cwd=repo, env=env)
        for name in FILES:
            spec, expected = specs[name], results[name]
            rays, _ = read_tile(name, spec, repo, None)
            sides = [side for pair in spec["regions"] for side in pair]
            labels = bytearray()
            for i, phase in enumerate(rays):
                mask = sum(1 << k for k, side in enumerate(sides) if i in side)
                endpoints = [v for interval in phase[1:] for v in interval]
                labels.extend(struct.pack("<B10H", mask, *endpoints))
            stream = work/"labels.bin"
            q = spec["gap"].split("/")[1]
            types = expected["types"]
            want = [expected["32_direction_ortho_edges"], expected["cliques"],
                    *(types.get(k, 0) for k in ("1100", "0111", "1011"))]
            for mode in ([], ["--boxes"]):
                stream.write_bytes(labels)
                command = [lean, "--run", str(HERE/"CheckDirections.lean"), *mode, str(stream), q]
                run = subprocess.run(command, check=True, text=True, capture_output=True, cwd=repo, env=env)
                require(list(map(int, run.stdout.split())) == want, "Lean overlap replay differs")
                print(name, "boxes" if mode else "directions", *want, flush=True)
                if name == "reflected":
                    bad_labels = bytearray(labels)
                    bad_labels[::21] = bytes([15])*len(rays)
                    stream.write_bytes(bad_labels)
                    bad = subprocess.run(command, text=True, capture_output=True, cwd=repo, env=env)
                    require(bad.returncode != 0 and "region gap unresolved" in bad.stderr,
                            "Lean accepted the forged all-label product")


if __name__ == "__main__":
    main()
