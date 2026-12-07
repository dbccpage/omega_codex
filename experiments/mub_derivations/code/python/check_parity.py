"""Compare independent exact Python calculations with JSON from the Rust CLI."""
import argparse
import copy
import shutil
from fractions import Fraction
import json
import math
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import ct_seed_geometry as geometry
import family_bounds
from mub_invariant_systems import CANONICAL, COLLECTION, available_homes, command
import reference


RETIRED_REPORTS = COLLECTION / "evidence/rust-replacement-parity.json"
CLASSIFICATION_EVIDENCE = COLLECTION / "evidence/classification"
CLASSIFICATION_INPUTS = ("balls.tsv", "fourier-shell.json", "seed-summary.json", "jaswal-assembly-lists.zip")
_FLAT_CIRCLE_CERTIFICATE = COLLECTION / "lean4/v_eq_iu_compact_cover.json"
CIRCLE_CERTIFICATE = (
    _FLAT_CIRCLE_CERTIFICATE
    if _FLAT_CIRCLE_CERTIFICATE.is_file()
    else COLLECTION / "lean4/MUB/v_eq_iu_compact_cover.json"
)
QUATERNIONIC_ARCHIVES = {"fixed-pair": "fixed-pair-v1.4.zip", "regular": "quaternionic-regular.zip"}


def retired_job(arguments):
    if arguments[:2] == ["quaternionic-obstructions", "--mode"] and len(arguments) >= 3:
        return " ".join(arguments[:3])
    return arguments[0]


def expected_report(arguments):
    reports = json.loads(RETIRED_REPORTS.read_bytes())["reports"]
    job = retired_job(arguments)
    if job in reports:
        return reports[job], "pinned parity report"
    return reference.report(arguments), "Python"


def compare(arguments):
    expected, source = expected_report(arguments)
    for home in available_homes():
        output = subprocess.check_output([*command(home), *arguments])
        actual = json.loads(output)
        if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError(f"{arguments}: {home} Rust {actual!r} differs from {source} {expected!r}")
    print("PASS", arguments[0])


def reject(arguments):
    reports = json.loads(RETIRED_REPORTS.read_bytes())["reports"]
    if retired_job(arguments) not in reports:
        try:
            reference.report(arguments)
        except (ValueError, ZeroDivisionError):
            pass
        else:
            raise ValueError(f"Python accepted {arguments}")
    for home in available_homes():
        proc = subprocess.run([*command(home), *arguments], capture_output=True)
        if proc.returncode != 1 or proc.stdout or not proc.stderr.strip():
            raise ValueError(f"{home} did not refuse {arguments}: {proc!r}")
    print("PASS rejected", arguments[0])


def check_geometry():
    commands = {}
    for home in available_homes():
        if home == "canonical":
            manifest, package, variable = CANONICAL, "omega_mub", "MUB_CT_GEOMETRY_BIN"
        else:
            manifest, package, variable = (
                COLLECTION / "code/Cargo.toml",
                "omega_mub_math",
                "MUB_STANDALONE_CT_GEOMETRY_BIN",
            )
        binary = os.environ.get(variable)
        commands[home] = [binary] if binary else [
            "cargo", "run", "--quiet", "--locked", "--offline", "--manifest-path",
            str(manifest), "-p", package, "--bin", "ct_seed_geometry",
        ]
    packet = geometry.read_packet()
    origin = [0]*4

    def check(label, data, expected, code):
        actual = geometry.replay(data)
        if actual != expected:
            raise ValueError(f"{label}: Python produced {actual}")
        for home, cmd in commands.items():
            rust = subprocess.run(cmd, input=json.dumps(data), capture_output=True, text=True)
            if rust.returncode != code or json.loads(rust.stdout) != expected:
                raise ValueError(f"{label}: {home} {rust.returncode}: {rust.stdout} {rust.stderr}")
        print("PASS", label)

    check("seed-2312-geometry", packet, dict(seed=2312, scope="all", splits=1,
          cells_contained=16, center_side_roots=32, center_unitary_completions=16, whole_ball_side_branches=32, parent_side_overlaps=32, normal_form_leaves_replayed=0), 0)
    changed_k = copy.deepcopy(packet)
    for chart in [changed_k["seed"], *(leaf["chart"] for leaf in changed_k["leaves"])]:
        chart["k"] = 99
    check("consistent_chart_change_rejected", changed_k, {"refusal": "geometry_packet_digest"}, 1)
    changed_leaf = copy.deepcopy(packet)
    last_chart = changed_leaf["leaves"][-1]["chart"]
    last_chart["r"] = math.nextafter(float.fromhex(last_chart["r"]), math.inf).hex()
    check("unbound_leaf_radius_rejected", changed_leaf, {"refusal": "geometry_packet_digest"}, 1)
    for value in ("0x0.0p+0", "-0x1.0p-10"):
        invalid_seed = copy.deepcopy(packet)
        invalid_seed["seed"]["r"] = value
        check(f"nonpositive_seed_radius_{value}", invalid_seed,
              dict(seed=2312, refusal="nonpositive_seed_radius", cell=None), 1)
    for label in ("seed", "leaf"):
        invalid = copy.deepcopy(packet)
        chart = invalid["seed"] if label == "seed" else invalid["leaves"][0]["chart"]
        chart["theta0"].append("0x0.0p+0")
        try:
            geometry.replay(invalid)
        except ValueError as error:
            if str(error) != f"expected a four-dimensional {label} chart":
                raise
        else:
            raise ValueError(f"Python accepted a five-dimensional {label} center")
        for home, cmd in commands.items():
            rust = subprocess.run(cmd, input=json.dumps(invalid), capture_output=True, text=True)
            if rust.returncode != 1 or rust.stdout or not rust.stderr.strip():
                raise ValueError(f"unexpected {home} {label} shape result: {rust}")
        print("PASS", f"invalid_{label}_dimension")
    smaller = copy.deepcopy(packet)
    smaller["leaves"][0]["chart"]["r"] = packet["seed"]["r"]
    check("invalid_leaf_rejected", smaller, dict(seed=2312, refusal="cell_not_contained", cell=origin), 1)
    wrong_phase = copy.deepcopy(packet)
    phases = wrong_phase["leaves"][0]["horizontal_phases"]
    phases[9] = phases[10]
    check("center_side_rejected", wrong_phase, dict(seed=2312, refusal="center_side_not_certified", cell=origin), 1)
    wrong_corner = copy.deepcopy(packet)
    corner = wrong_corner["leaves"][0]["horizontal_phases"]
    corner[21] = corner[22]
    check("center_completion_rejected", wrong_corner,
          dict(seed=2312, refusal="center_completion_not_certified", cell=origin), 1)
    wrong_sign = copy.deepcopy(packet)
    wrong_sign["seed"]["o"] *= -1
    for leaf in wrong_sign["leaves"]:
        leaf["chart"]["o"] *= -1
    check("center_orientation_rejected", wrong_sign, dict(seed=2312, refusal="parent_side_not_certified", cell=None), 1)
    bad_tangent = copy.deepcopy(packet)
    bad_tangent["leaves"][0]["horizontal_tangent"][4*(6+3)] = "0x1.0p+6"
    check("whole_ball_side_rejected", bad_tangent, dict(seed=2312, refusal="whole_ball_side_not_certified", cell=origin), 1)
    # An equivalent parent with columns 3 and 4 exchanged passes the parent
    # contraction and orientation, but disagrees with this tree's fixed labels.
    swapped = copy.deepcopy(packet)
    for field, stride in (("parent_phases", 1), ("parent_tangent", 4)):
        values = swapped[field]
        for row in range(6):
            start = (6*row+3)*stride
            mid = start+stride
            values[start:mid], values[mid:mid+stride] = values[mid:mid+stride], values[start:mid]
    check("parent_labels_rejected", swapped, dict(seed=2312, refusal="parent_overlap_not_certified", cell=origin), 1)
    gap = copy.deepcopy(packet)
    # Bounds are stored in units of seed radius. Remove 10^-12 in chart coordinates.
    gap["leaves"][0]["bounds"][0][1] = str(-Fraction(1, 10**12) / geometry.rational(packet["seed"]["r"]))
    check("incomplete_split_rejected", gap, dict(seed=2312, refusal="incomplete_split", cell=origin), 1)


def check_records():
    compare(["classification-records", str(CLASSIFICATION_EVIDENCE)])
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        for name in CLASSIFICATION_INPUTS:
            shutil.copyfile(CLASSIFICATION_EVIDENCE / name, folder / name)
        table = folder / "balls.tsv"
        lines = table.read_bytes().splitlines(keepends=True)
        table.write_bytes(b"".join([lines[0], lines[2], *lines[2:]]))
        reject(["classification-records", temp])
        table.write_bytes(b"".join(lines).replace(b"minimum-transition", b"all", 1))
        reject(["classification-records", temp])
        table.write_bytes(b"".join(lines))
        shell = folder / "fourier-shell.json"
        account = json.loads(shell.read_bytes())
        account["account"]["shell_tested"] -= 1
        shell.write_text(json.dumps(account))
        reject(["classification-records", temp])
        shutil.copyfile(CLASSIFICATION_EVIDENCE / shell.name, shell)
        archive_path = folder / "jaswal-assembly-lists.zip"
        with ZipFile(archive_path) as source:
            members = {name: source.read(name) for name in source.namelist()}
        key = "assembly/lists/k5_records.txt"
        ids = members[key].split()
        ids[0] = members["assembly/lists/k6_records.txt"].split()[0]
        members[key] = b"\n".join(ids) + b"\n"
        with ZipFile(archive_path, "w") as target:
            for name, data in members.items():
                target.writestr(name, data)
        reject(["classification-records", temp])


def check_circle_cover():
    compare(["circle-cover-bounds", str(CIRCLE_CERTIFICATE)])
    raw = CIRCLE_CERTIFICATE.read_bytes()
    with TemporaryDirectory() as temp:
        path = Path(temp) / "changed.json"
        for original, changed in ((b'"t_lo_num":"-1"', b'"t_lo_num":"0"'),
                                  (b'"z_max":"100391102929931/100000000000000"', b'"z_max":"1/2"')):
            if original not in raw:
                raise ValueError("missing compact-cover control field")
            path.write_bytes(raw.replace(original, changed, 1))
            reject(["circle-cover-bounds", str(path)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ct-seed-geometry", action="store_true", help="run only the seed 2312 geometry controls")
    parser.add_argument("--full", action="store_true", help="also replay all three continuous-family archives")
    parser.add_argument("--published-ratios", metavar="PATH", help="also replay the external June evidence directory or v1.3 zip")
    parser.add_argument("--isolated-ranks", metavar="Q_OR_ZIP", help="also recompute the three Macaulay rank certificates")
    parser.add_argument("--isolated-psd", metavar="EVIDENCE_DIR", help="also replay the full June PSD certificate")
    parser.add_argument("--classification-records", action="store_true", help="only verify the deposited classification indices")
    parser.add_argument("--circle-cover", action="store_true", help="only verify all equal-sign circle scalar bounds")
    args = parser.parse_args()
    if args.circle_cover:
        check_circle_cover()
        return
    if args.classification_records:
        check_records()
        return
    check_geometry()
    if args.ct_seed_geometry:
        return
    check_records()
    check_circle_cover()
    if args.published_ratios:
        compare(["published-ratios", args.published_ratios])
    with TemporaryDirectory() as directory:
        (Path(directory) / "global-wall-certificate-Q-exact.json").write_bytes(b"{}")
        reject(["published-ratios", directory])
        damaged = Path(directory) / "v13.zip"
        damaged.write_bytes(b"x")
        reject(["published-ratios", "--v13-zip", str(damaged)])
    compare(["family-archive-sample"])
    with TemporaryDirectory() as temp:
        wrong = bytearray((family_bounds.KITS / "boundary.zip").read_bytes())
        wrong[len(wrong)//2] ^= 1
        (Path(temp) / "boundary.zip").write_bytes(wrong)
        reject(["family-archive-sample", temp])
    if args.full:
        for mode in ("boundary", "maximum", "minimum"):
            compare(["family-bounds", "--mode", mode])
    kit = COLLECTION / "kits/one-equator-three-axes/kits/isolated-equality.zip"
    compare(["isolated-wall", "--psd-dir", args.isolated_psd] if args.isolated_psd else ["isolated-wall"])
    with TemporaryDirectory() as temp:
        damaged = Path(temp) / "damaged.json"
        damaged.write_bytes(b"{}")
        reject(["isolated-locus", str(damaged)])
        reject(["isolated-locus", str(kit), "--q-file", str(damaged)])
        reject(["isolated-wall", "--psd-dir", temp])
    if args.isolated_ranks:
        flag = "--v13-zip" if args.isolated_ranks.endswith(".zip") else "--q-file"
        compare(["isolated-locus", str(kit), flag, args.isolated_ranks])
    else:
        compare(["isolated-locus", str(kit)])
    compare(["jaswal-appendix-a2"])
    compare(["openai-bridge"])
    compare(["cube-fibers"])
    compare(["quaternionic-quartet"])
    for mode in ("fixed-pair", "regular"):
        compare(["quaternionic-obstructions", "--mode", mode])
        with TemporaryDirectory() as temp:
            directory = Path(temp) / "kits"
            directory.mkdir()
            name = QUATERNIONIC_ARCHIVES[mode]
            damaged = bytearray((family_bounds.KITS / name).read_bytes())
            damaged[len(damaged)//2] ^= 1
            (directory / name).write_bytes(damaged)
            reject(["quaternionic-obstructions", "--mode", mode, temp])
    compare(["two-circulant"])
    compare(["frame-potential"])
    for job in ("exceptional-corners", "balanced-words", "tao-cross-ratios", "product-ceilings", "quadrant", "center-locus"):
        compare([job])
    chart = json.loads(RETIRED_REPORTS.read_bytes())["control_inputs"]["tao_chart"]
    rephased = [[x + 7*r - 11*c + 24*(r*c-9) for c, x in enumerate(row)]
                for r, row in enumerate(chart)]
    compare(["tao-cross-ratios", json.dumps(rephased)])
    rephased[3][4] += 1
    for bad in (["tao-cross-ratios", json.dumps(rephased)], ["tao-cross-ratios", "[[]]"],
                ["agreement-margin", "1/6", "-1", "0"], ["agreement-margin", "1/0", "0", "0"]):
        reject(bad)
    for inputs in (("6671528671451/39062500000000", "1/40", "1/1000"),
                   ("64021/375000", "1/40", "1/1000"), ("0", "0", "0")):
        compare(["agreement-margin", *inputs])


if __name__ == "__main__":
    main()
