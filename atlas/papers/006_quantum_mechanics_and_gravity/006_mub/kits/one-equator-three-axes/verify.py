"""Run the companion proof packages, using a fresh writable extraction for each job."""
import argparse
import hashlib
import json
import os
import platform
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parent
QUAT_DIR = Path("2026-11-30/MUB6-full-scope/quaternionic")
V13_DIGEST = "57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63"
CENTER_SOURCE = "80ed1c7b0aea532d55e0ab50f52de0ff821c9da9d69ce1fe89cbbcd9c3f8f72f"
CENTER_MANIFEST = "e1c600048f225d8549cdb9b0319ea8cea94d51a306f1f659f55de3710fc349a9"
JOBS = {
    "published": None,
    "boundary": "boundary.zip",
    "center": "T1-center-proof.zip",
    "minimum": "family-minimum.zip",
    "maximum": "family-maximum.zip",
    "isolated": "isolated-equality.zip",
    "fixed-pair": "fixed-pair-v1.4.zip",
    "regular": "quaternionic-regular.zip",
    "pairs": "quaternionic-pairs.zip",
    "circles": "quaternionic-pairs.zip",
}


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def verify_files():
    manifest = json.loads((ROOT/"manifest.json").read_text(encoding="utf-8"))
    for name, record in manifest["files"].items():
        path = ROOT/name
        if path.stat().st_size != record["bytes"] or sha(path) != record["sha256"]:
            raise ValueError(f"Size or SHA-256 mismatch for {name}")
    return manifest


def unpack(path, target):
    with zipfile.ZipFile(path) as bundle:
        for member in bundle.infolist():
            relative = Path(member.filename)
            if relative.is_absolute() or relative.drive or ".." in relative.parts:
                raise ValueError(f"Invalid member path {relative}")
        bundle.extractall(target)


def invoke(path, *args, reference=None, comparison="exact", standard=False):
    command = [sys.executable, "-S", "-B"] if standard else [sys.executable, "-B"]
    command += [path.name, *map(str, args)]
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    if reference is None:
        subprocess.run(command, cwd=path.parent, env=env, check=True)
        return
    output = subprocess.run(command, cwd=path.parent, env=env, stdout=subprocess.PIPE, check=True)
    result = json.loads(output.stdout)
    expected = json.loads(reference.read_bytes())
    if comparison == "exact":
        if result != expected:
            raise ValueError(f"{path.name}: replay differs from {reference.name}")
    elif comparison == "trace":
        def labels(row):
            return row["l"], row["s"], row["phase"]
        if (result.get("status") != "PASS" or result["input_sha256"] != expected["input_sha256"]
                or result["physical_cube_lower"] != expected["physical_cube_lower"]
                or result["scale"] != expected["scale"]
                or len(result["cases"]) != 96 or sorted(map(labels,result["cases"])) != sorted(map(labels,expected["cases"]))
                or any(case["cube_upper"] >= result["physical_cube_lower"] for case in result["cases"])):
            raise ValueError("Circle trace certificate failed the 96-case comparison")
        print(f"96 circle traces checked; numerical proposals reproduced reference exactly: {result == expected}")


def verify_pair_outputs(audit, expected, work):
    """The independent integer join has fixed coverage and two immutable graph inputs."""
    pinned = {"expanded-centers.json", "expanded-graph-receipt.json"}
    generated = {"pluecker-certified.json", "trace-cubic-receipt.json", "sign-flip-receipt.json"}
    if ({k:v for k,v in audit.items() if k != "sha256"} !=
            {k:v for k,v in expected.items() if k != "sha256"}):
        raise ValueError("Pair-coverage audit disagrees on its exact graph or partition")
    digests = audit["sha256"]
    if (set(digests) != pinned | generated or
            any(digests[n] != expected["sha256"][n] for n in pinned)):
        raise ValueError("Immutable pair inputs or expected receipt names differ")
    quat = work / QUAT_DIR
    cub = quat.parent/"strongest"/"trace-cubic-receipt.json"
    quad = quat/"pluecker-certified.json"
    for path in (quad, cub, quat/"sign-flip-receipt.json"):
        if sha(path) != digests[path.name]:
            raise ValueError(f"Generated receipt digest differs for {path.name}")
    c = json.loads(cub.read_bytes())
    q = json.loads(quad.read_bytes())
    if (not isinstance(q["scale"], int) or q["scale"] <= 0 or
            not isinstance(c["scale"], int) or c["scale"] <= 0 or
            8 * c["strict_physical_cube_lower_scaled"] != c["scale"]):
        raise ValueError("Unexpected physical threshold or invalid denominator")
    qr = [r["left_residual"] for r in q["results"]]
    cr = [r["cube_upper_scaled"] for r in c["results"]]
    if (len(qr) != 624 or len(cr) != 192 or
            any(type(x) is not int or not 0 <= x < q["scale"] for x in qr) or
            any(type(x) is not int or not 0 <= 8*x < c["scale"] for x in cr) or
            max(qr) != q["maximum_left_residual"] or max(cr) != c["max_cube_upper_scaled"]):
        raise ValueError("An isolated-pair certificate fails its strict exact inequality")
    return {"coverage":{k:v for k,v in audit.items() if k != "sha256"},
            "input_sha256":{k:digests[k] for k in sorted(pinned)},
            "generated_sha256":{k:digests[k] for k in sorted(generated)},
            "reference_bytes_reproduced":{k:digests[k]==expected["sha256"][k] for k in sorted(generated)},
            "max_quadratic_residual":str(Fraction(max(qr),q["scale"])),
            "max_cubic_upper":str(Fraction(max(cr),c["scale"])), "strict_physical_lower":"1/8"}


def replay(job, v13, temporary_parent):
    print(f"Starting {job}", flush=True)
    details = {}
    with tempfile.TemporaryDirectory(prefix="mub-", dir=temporary_parent) as scratch:
        work = Path(scratch)
        if job == "center":
            archive = ROOT / "proofs" / JOBS[job]
            if sha(archive) != CENTER_SOURCE:
                raise ValueError("The frozen center proof archive changed")
        else:
            archive = v13 if job == "published" else ROOT/"kits"/JOBS[job]
        unpack(archive, work)
        if job == "published":
            invoke(work/"proofs"/"replay.py", "complex")
            invoke(work/"proofs"/"check_quaternionic.py")
            baseline = work/"baseline"/"mub6-wall-artifacts-v1.zip"
            if sha(baseline) != "e5f90a3af5b504e7bd13fb7588c038b5d8b78487f2ae07c6c83c9eddfd49f75f":
                raise ValueError("Published June baseline differs")
            target = work/"exact-margin"
            unpack(baseline, target)
            margin = work/"proofs"/"check_margin_exact.py"
            completed = subprocess.run([sys.executable, "-S", "-B", str(margin),
                    "--export-dir", str(target/"public-export")], check=True, capture_output=True, text=True)
            print(completed.stdout, end="")
            if "at row 23 and lies strictly between 0.9999985 and 0.9999987 (exact)" not in completed.stdout:
                raise ValueError("The exact minimum margin or its zero-based row changed")
            details = {"rows":370, "minimum_margin_zero_based_row":23,
                       "minimum_margin_open_interval":["0.9999985","0.9999987"],"checker_sha256":sha(margin)}
        elif job == "boundary":
            invoke(work/"check.py")
        elif job == "center":
            output = work / "center-receipt.json"
            invoke(work / "replay.py", "--receipt", output)
            result = json.loads(output.read_bytes())
            if (result["status"] != "PASS" or result["manifest_sha256"] != CENTER_MANIFEST
                    or result["minimum_two_copy_agreement"] != "(861-38*sqrt(3))/4554"
                    or result["attaining_projective_rays"] != 36 or result["verified_inputs"] != 18):
                raise ValueError("Central-triple replay disagreed with the sharp bound or equality count")
            details = {"archive_sha256": sha(archive), "proof": result}
        elif job == "minimum":
            invoke(work/"verify_family.py")
        elif job == "maximum":
            invoke(work/"replay.py", standard=True)
        elif job == "isolated":
            invoke(work/"replay.py", "--kit", v13, reference=work/"receipt.json")
            invoke(work/"audit.py", "--kit", v13, reference=work/"audit-receipt.json")
        elif job == "fixed-pair":
            invoke(work/"replay.py")
        elif job == "regular":
            invoke(work/QUAT_DIR/"replay.py", standard=True)
            circles = work/"2026-11-28"/"pap"/"work"/"general-triples-branches"/"certify_circles.py"
            out = subprocess.run([sys.executable, "-S", "-B", str(circles)], cwd=circles.parent,
                                 capture_output=True, check=True)
            report = json.loads(out.stdout)
            if (report["checker_sha256"] != sha(circles) or report["circle_labels"] != 32 or
                    report["distinct_ray_circles"] != 8 or report["triangles_in_union"] != 0):
                raise ValueError("All-phase circle classification differs")
            details = {"circle_labels":32, "distinct_ray_circles":8, "triangles_in_union":0,
                       "circle_checker_sha256":sha(circles)}
        elif job == "pairs":
            invoke(work/QUAT_DIR/"replay_pair_extensions.py")
            audit = work/QUAT_DIR.parent/"audit_pair_coverage.py"
            shutil.copy2(ROOT/"cross-checks"/audit.name, audit)
            result = subprocess.run([sys.executable, "-S", "-B", str(audit)], check=True, capture_output=True)
            reference = json.loads((ROOT/"cross-checks"/"pair-coverage-audit.json").read_bytes())
            details = verify_pair_outputs(json.loads(result.stdout), reference, work)
            print(json.dumps(details, indent=2))
        elif job == "circles":
            cir = work/QUAT_DIR/"circle-pairs"
            shutil.copytree(ROOT/"circle-pairs", cir)
            invoke(cir/"verify_circle_pluecker.py", reference=cir/"circle-pair-receipt.json")
            invoke(cir/"verify_circle_trace.py", "--all24",
                   reference=cir/"circle-trace-24-receipt.json", comparison="trace")
    print(f"PASS {job}", flush=True)
    return details


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jobs", nargs="*", default=["smoke"],
                        help="smoke, full, integrity, or individual jobs: " + ", ".join(JOBS))
    parser.add_argument("--v13", type=Path, help="Published mub6-wall-artifacts-v1.3.zip")
    parser.add_argument("--work", type=Path, help="Parent for temporary extractions; default is system temp")
    parser.add_argument("--receipt", type=Path, help="Optional output JSON")
    a = parser.parse_args()
    if sys.version_info < (3,11) or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Use Python 3.11+ with assertions enabled and PYTHONOPTIMIZE unset")
    manifest = verify_files()
    if a.jobs == ["integrity"]:
        jobs = []
    elif a.jobs == ["smoke"]:
        jobs = ["fixed-pair","circles"]
    elif a.jobs == ["full"]:
        jobs = list(JOBS)
    else:
        jobs = list(dict.fromkeys(a.jobs))
        unknown = set(jobs)-set(JOBS)
        if unknown:
            parser.error(f"Unknown job or combined preset: {', '.join(sorted(unknown))}")
    v13 = a.v13.resolve() if a.v13 else ROOT/"mub6-wall-artifacts-v1.3.zip"
    if ("published" in jobs or "isolated" in jobs) and (not v13.is_file() or sha(v13) != V13_DIGEST):
        parser.error("The published or isolated jobs require the exact v1.3 ZIP (see README.md); pass --v13 PATH")
    if a.work:
        a.work.mkdir(parents=True, exist_ok=True)
    results = []
    for job in jobs:
        start = time.monotonic()
        details = replay(job,v13,a.work)
        results.append({"job":job,"seconds":round(time.monotonic()-start,2), **details})
    from importlib.metadata import PackageNotFoundError, version
    try:
        numpy_version = version("numpy")
    except PackageNotFoundError:
        numpy_version = None
    receipt = {"status":"PASS","python":sys.version.split()[0],
               "platform":platform.platform(),"numpy":numpy_version,
               "manifest_sha256":sha(ROOT/"manifest.json"),
               "payload_files_verified":len(manifest["files"]),"jobs":results}
    if a.receipt:
        a.receipt.write_bytes((json.dumps(receipt,indent=2)+"\n").encode("utf-8"))
    print(json.dumps(receipt,indent=2))


if __name__ == "__main__":
    main()
