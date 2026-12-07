"""Replay Erlwein's boundary and continuous-family proofs from its pinned December archive."""
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction
from hashlib import sha256
import os
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

KITS = Path(__file__).resolve().parents[2] / "kits/one-equator-three-axes/kits"
BOUNDARY_SHA = "f8167939e79e96da96de623852c1d130c2968e2db0ca80b265741f36217790c1"


ARCHIVES = {
    "boundary": ("boundary.zip", BOUNDARY_SHA, "check.py"),
    "maximum": ("family-maximum.zip", "3545b012444dc6c207538abeb871ed0441ef51db0f26e46e259e193939bea878", "replay.py"),
    "minimum": ("family-minimum.zip", "85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8", "verify_family.py"),
}


@contextmanager
def replayed(mode, directory):
    name, expected, script = ARCHIVES[mode]
    with (Path(directory) / name).open("rb") as stream, TemporaryDirectory() as temp:
        digest = sha256()
        for chunk in iter(lambda: stream.read(1024*1024), b""):
            digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"{mode} archive digest differs")
        stream.seek(0)
        root = Path(temp)
        with ZipFile(stream) as archive:
            archive.extractall(root)
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONOPTIMIZE", "PYTHONHOME")}
        subprocess.run([sys.executable, "-E", "-s", "-B", root/script], cwd=root, check=True,
                       stdout=subprocess.DEVNULL, env=env)
        yield root


def boundary(directory=KITS):
    with replayed("boundary", directory) as root:
        folder = root / "2026-11-30/MUB6-alpha1-global"
        fixed = json.loads((folder/"fixed-alpha-proof.json").read_bytes())
        four = json.loads((folder/"search/exterior/exterior-certificate.json").read_bytes())
        audit = folder / "reduction/gram-audit"
        exterior = json.loads((audit/"full-exterior-audit.json").read_bytes())
        orbit = json.loads((audit/"orbit.json").read_bytes())

    def rational(s):
        return str(Fraction(s))

    # The orbit audit uses the 18 distinct columns of the three measurement bases.
    # The independent Gram calculation checks every upper-triangle entry including the diagonal.
    dimensions = {len(p) for p in orbit["same_basis_permutations_S_T_J"]}
    if dimensions != {18}:
        raise ValueError("unexpected size of the alpha=1 measurement system")
    n, = dimensions
    lo, hi = map(rational, fixed["minimum_probability_interval"])
    report = dict(authority_effect="None", archive_sha256=BOUNDARY_SHA, accepted=True,
                  minimum_agreement_lower=lo, minimum_agreement_upper=hi,
                  exterior_degree8_lower=rational(fixed["exterior_lower_probability"]),
                  exterior_4cell_lower=rational(four["minimum_exterior_certificate"]),
                  independent_cholesky_lower=rational(exterior["strict_exterior_lower"]),
                  equality_rays=fixed["equality_rays"], pairwise_separations_checked=orbit["distinct_pairs"],
                  cap_tangent_upper=rational(fixed["cap_tangent_norm_upper"]), independent_mub_checks=n*(n+1)//2,
                  orbit_verified_images=orbit["verified_ray_images"])
    return dict(authority_effect="None", mode="boundary", boundary=report, accepted=True)


def read(folder, name):
    return json.loads((folder/name).read_bytes())


def maximum(directory=KITS):
    with replayed("maximum", directory) as root:
        folder = root/"2026-11-30/MUB6-full-scope/strongest"
        cells = read(folder, "peak-witnesses.json")
        kinds = Counter(c.get("mode", "rows") for c in cells)
        bracket = read(folder, "maximum-bracket.json")
        tip = read(folder, "tip-equality/tip-equality-receipt.json")
        orbit = read(folder, "tip-equality/symmetry-receipt.json")
        moving = read(folder, "moving-tip-receipt.json")
    iso = Fraction(1795, 10000)
    g = 24-120*iso
    below = Fraction(moving["test_envelope_upper"]) < iso and g > 0 and g*g > 6
    if not below or set(kinds) != {"rows", "spectral"} or len(cells) != tip["global_search_boxes"]:
        raise ValueError("tip comparison or outer witnesses differ")
    report = dict(authority_effect="None", accepted=True, archive_sha256=ARCHIVES["maximum"][1],
                  outer_witness_squares=len(cells), rows_witness_squares=kinds["rows"],
                  spectral_witness_squares=kinds["spectral"], localized_boxes=len(bracket["possible_boxes"]),
                  tip_gram_lower=str(Fraction(bracket["tip_lower"])),
                  tip_height_lower=str(Fraction(tip["tip_floor_lower"])),
                  tip_height_upper=str(Fraction(tip["tip_floor_upper"])),
                  tip_percent_outward=tip["final_outward_percent"],
                  moving_hessian_min_curvature=str(Fraction(tip["exact_curvature_lower"])),
                  tip_equality_rays=tip["agreeing_pure_rays_at_tip"], unitary_generators=len(orbit["generators"]),
                  unitary_orbit_diameter=orbit["max_word_length"], unitary_orbits=tip["unitary_orbits_of_tip_minimizers"],
                  strictly_below_isolated_wall=below)
    return dict(authority_effect="None", mode="maximum", maximum=report, accepted=True)


def minimum(directory=KITS):
    with replayed("minimum", directory) as root:
        folder = root/"2026-11-30/MUB6-family-floor"
        overall = read(folder, "family-receipt.json")
        disk = read(folder, "search/grid/disk-receipt.json")
        joined = read(folder, "boundary/chart/joined-5000.json")
        bracket = read(folder.parent/"MUB6-alpha1-global", "sharp-bracket.json")
        vertices = sum(1 for _ in (folder/"chart/vertices").glob("*/factor.json.gz"))
        # Recompute with integer root proposals. The author's floating proposals
        # give a slightly different, also valid, outward enclosure on this disk.
        disk_lower = Fraction(subprocess.check_output(
            [sys.executable, "-E", "-s", "-B", Path(__file__).with_name("family_disk.py"),
             folder/"search/grid"], text=True).strip())
    lo, hi = map(Fraction, overall["probability_interval"])
    least = Fraction(overall["strict_outer_leaf_lower"])
    if not (Fraction(bracket["global_lower_probability"]) <= lo <= hi < least and disk["closed_disk_valid"]):
        raise ValueError("family-minimum comparison failed")
    report = dict(authority_effect="None", accepted=True, archive_sha256=ARCHIVES["minimum"][1],
                  minimum_agreement_lower=str(lo), minimum_agreement_upper=str(hi),
                  tight_bracket_lower=str(Fraction(bracket["global_lower_probability"])),
                  disk_radius_squared=str(Fraction(disk["radius_squared"])),
                  disk_vertex_count=overall["disk_vertex_certificates"], disk_proved_cells=disk["proved"],
                  disk_unresolved_cells=disk["unresolved"], disk_lower=str(disk_lower),
                  outer_strict_cells=overall["outer_strict_cells"], terminal_local_cells=overall["local_cells"],
                  largest_residual_coordinate=str(Fraction(overall["largest_residual_coordinate"])),
                  verified_chart_vertices=vertices, near_exterior_cards=overall["local_exterior_certificates"],
                  near_halfwidth=str(Fraction(joined["uniform_parameter_halfwidth"])), least_outer_lower=str(least),
                  near_exterior_lower=str(Fraction(joined["strict_exterior_lower"])),
                  endpoint_rays_joined=len(joined["cap_centers_mapped_to_base_seed_and_clock_power"]),
                  basis_column_controls=joined["same_ordered_basis_column_controls"])
    return dict(authority_effect="None", mode="minimum", minimum=report, accepted=True)


def sample(directory=KITS):
    """Authenticate three archives and rederive 60 interpolation bounds from vertex receipts."""
    from contextlib import ExitStack
    from itertools import product

    with ExitStack() as stack:
        kits = {}
        for mode, (name, digest, _) in ARCHIVES.items():
            stream = stack.enter_context((Path(directory)/name).open("rb"))
            h = sha256()
            for chunk in iter(lambda: stream.read(1024*1024), b""):
                h.update(chunk)
            if h.hexdigest() != digest:
                raise ValueError(f"{name} digest differs")
            stream.seek(0)
            kits[mode] = stack.enter_context(ZipFile(stream))
        prefix = "2026-11-30/MUB6-family-floor/chart"
        fixed = json.loads(kits["boundary"].read("2026-11-30/MUB6-alpha1-global/fixed-alpha-proof.json"))
        tip = json.loads(kits["maximum"].read(
            "2026-11-30/MUB6-full-scope/strongest/tip-equality/tip-equality-receipt.json"))
        lo, hi = map(Fraction, fixed["minimum_probability_interval"])
        tip_lo, tip_hi = map(Fraction, (tip["tip_floor_lower"], tip["tip_floor_upper"]))
        if not (Fraction(1,6) < lo <= hi < Fraction(fixed["exterior_lower_probability"])
                and hi < tip_lo <= tip_hi < Fraction(1795,10000)):
            raise ValueError("family endpoint order differs")
        z = kits["minimum"]
        levels = []
        for level in range(7, 17):
            denominator = 2**level
            packet = json.loads(z.read(f"{prefix}/outer-{denominator}.json"))
            samples = []
            for accepted, key in ((True, "certified_squares"), (False, "unresolved_at_requested_target")):
                rows = packet[key]
                for row in (rows[0], rows[len(rows)//2], rows[-1]):
                    i, j, d = row["cell"]
                    if d <= 0 or d & (d-1):
                        raise ValueError("invalid dyadic denominator")
                    values = []
                    for a, b in product((i,i+1), (j,j+1)):
                        x, y = Fraction(a,d), Fraction(b,d)
                        folder = f"{prefix}/vertices/{x.numerator}-{x.denominator}_{y.numerator}-{y.denominator}"
                        vertex = json.loads(z.read(f"{folder}/receipt.json"))
                        if (vertex["status"] != "PASS" or tuple(map(Fraction,vertex["uv"])) != (x,y)
                                or sha256(z.read(f"{folder}/factor.json.gz")).hexdigest() != vertex["card"]):
                            raise ValueError("vertex receipt differs")
                        values.append(Fraction(vertex["lower"]))
                    derivatives = row["derivatives"]
                    if len(derivatives) != 2 or min(derivatives) < 0:
                        raise ValueError("invalid derivative bounds")
                    lower = min(values) - Fraction(sum(derivatives), 8*10**15*d*d)
                    if lower != Fraction(row["lower"]) or (lower > Fraction(packet["target"])) != accepted:
                        raise ValueError("interpolation inequality differs")
                    samples.append(dict(accepted=accepted, cell=row["cell"], lower=str(lower)))
            levels.append(dict(denominator=denominator, samples=samples))
    return dict(scope="deposited endpoints and sampled interpolation bounds", levels=levels,
                boundary_sha256=ARCHIVES["boundary"][1], minimum_sha256=ARCHIVES["minimum"][1],
                maximum_sha256=ARCHIVES["maximum"][1], boundary_interval=[str(lo), str(hi)],
                tip_interval=[str(tip_lo), str(tip_hi)])
