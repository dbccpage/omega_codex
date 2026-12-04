"""Certify the two original collars by bisection in four ray phases and circle-line tests in the fifth."""
import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import replay_coverage as cover

HERE = Path(__file__).resolve().parent


def stream(path, labels, refs, depth):
    cover.write_input(path, labels, refs, depth=depth)
    grid = 1 << depth
    with path.open("a", encoding="ascii") as out:
        for k in range(grid+1):
            re, im = cover.phase(k, k, grid, cover.H)
            print(*re, *im, file=out)


def run():
    source = cover.inputs(None, None)
    tiles = {"reflected": (cover.reflected_references(source["ReflectedSlices.lean"]), "dita_torus_lean_slice.json"),
             "near": (cover.near_references(80), "dita_fourier_tile.json")}
    report = {}
    with TemporaryDirectory() as temp:
        work = Path(temp)
        exe, data = work/"fiber_coverage", work/"closed_cells.txt"
        subprocess.run([os.getenv("CXX","c++"), "-std=c++17", "-O3", str(HERE/"fiber_coverage.cpp"),
                        "-o", str(exe)], check=True)
        for name, (ref, fixture) in tiles.items():
            cover.exact_collar_slack(name, ref)
            labels = cover.load_labels(name, source[fixture])
            stream(data, labels, ref, 12)
            result = json.loads(subprocess.check_output([str(exe), str(data)]))
            hist = result["terminals_by_depth"]
            if (len(hist) != 49 or any(type(n) is not int or n < 0 for n in hist) or
                    sum(hist) != result["excluded"]+result["covered"] or
                    sum(Fraction(n, 1<<d) for d, n in enumerate(hist)) != 1):
                raise ValueError("projected tree does not cover the closed four-cube")
            report[name] = result
            if name == "reflected":
                for kept, depth in ((labels,9), (labels[:1]+labels[2:],12)):
                    stream(data, kept, ref, depth)
                    bad = subprocess.run([str(exe),str(data)], capture_output=True, text=True)
                    if not bad.returncode or "unresolved projected cell" not in bad.stderr:
                        raise ValueError("accepted a missing label or a shallow projected tree")
    return {"source_commit": cover.PIN, "tiles": report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", help="print all recomputed depth counts")
    args = parser.parse_args()
    report = run()
    if args.print:
        print(json.dumps(report, indent=2))
    else:
        if report != json.loads((HERE/"fiber-results.json").read_bytes()):
            raise ValueError("projected replay differs from the stored depth counts")
        for name, result in report["tiles"].items():
            print(name, sum(result["terminals_by_depth"]), "closed four-dimensional terminals")


if __name__ == "__main__":
    main()
