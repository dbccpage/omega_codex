"""Replay both proofs on the original reader ZIP. Python >=3.11, standard library."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from gram_input import Q_GZ, Q_JSON, W_JSON, analyze, assemble
from interval_ldlt import positive_pivots
from ratio_certificate import check_ratios

HERE = Path(__file__).resolve().parent


def expanded_pilot(den, upper, positive, order):
    with TemporaryDirectory() as temp:
        work = Path(temp)
        block = work/"block.hex"
        with block.open("w", encoding="ascii") as out:
            print(order, format(den,"x"), file=out)
            print(*positive["diagonal_scale_exponents"][:order], file=out)
            for col in upper[:order]:
                for x in col:
                    print(*(format(v,"x") for v in x), file=out)
        exe = work/"bareiss"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O2",str(HERE/"bareiss.cpp"),
                        "-lgmpxx","-lgmp","-o",str(exe)],check=True)
        run = subprocess.run([str(exe), str(block), str(order)],check=True,text=True,capture_output=True)
        print(run.stdout, end="")
        lines = run.stdout.splitlines()[1:]
        if len(lines) != order:
            raise ArithmeticError("wrong expanded pilot length")
        measurements = []
        for k,line in enumerate(lines):
            n,bdet,bnum,bden,lo,hi = map(int,line.split()[:-1])
            certified = positive["pivot_numerator_intervals"][k]
            if n != k+1 or not (certified[0] <= lo <= hi <= certified[1]):
                raise ArithmeticError(f"expanded field pivot {k} differs from interval replay")
            measurements.append([n,bdet,bnum,bden,lo,hi])
        return measurements


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--expanded", type=int, default=0, help="also fully expand this leading order with GMP")
    parser.add_argument("--write", type=Path, help="write verified numerical report here")
    args = parser.parse_args()
    if not 0 <= args.expanded <= 370:
        parser.error("expanded order must lie in [0,370]")
    t = time.monotonic()
    den, s, inputs = assemble(args.archive)
    structure = analyze(s)
    print(f"Authenticated and assembled W^T Q W in {time.monotonic()-t:.2f} s", flush=True)
    t = time.monotonic()
    positive = positive_pivots(den, s)
    print(f"Certified all 370 exact pivots and the Frobenius comparison in {time.monotonic()-t:.2f} s",flush=True)
    t = time.monotonic()
    ratios = check_ratios(den,s)
    print(f"Certified the relative floor and unique worst row in {time.monotonic()-t:.2f} s",flush=True)
    report = {"input_sha256":{"Q-gzip":Q_GZ, "Q-JSON":Q_JSON, "PSD-witness":W_JSON},
              "assembly":inputs, "structure":structure, "positive":positive, "ratios":ratios}
    reference = HERE/"results.json"
    if report != json.loads(reference.read_text()):
        raise ValueError("independent recomputation differs from the checked results")
    if args.write:
        args.write.write_text(json.dumps(report,indent=2)+"\n")
    if args.expanded:
        rows = expanded_pilot(den,s,positive,args.expanded)
        ref = HERE/"expanded32.json"
        if ref.exists():
            expected = json.loads(ref.read_text())["rows"]
            common = min(len(rows),len(expected))
            if rows[:common] != expected[:common]:
                raise ValueError("expanded pivot measurement differs from the checked results")
    print("PASS")


if __name__ == "__main__":
    main()
