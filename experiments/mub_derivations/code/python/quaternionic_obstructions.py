# SPDX-License-Identifier: Apache-2.0
"""Replay Erlwein's fixed-pair and regular quaternionic obstruction kits."""
from contextlib import contextmanager
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from family_bounds import KITS

ARCHIVES = {
    "fixed-pair": ("fixed-pair-v1.4.zip", "db84ead4d53be6867e2b725dc0299603284c4c599d522ce5f932d4839d50d7c5", "manifest.json"),
    "regular": ("quaternionic-regular.zip", "d8b78485bfc3a8efa5c6e973f2bdb71fdae9e51912fefdc2e382aa6a3949144f", "SHA256.json"),
}


@contextmanager
def extracted(mode, package):
    name, digest, manifest_name = ARCHIVES[mode]
    with (package/"kits"/name).open("rb") as source, TemporaryDirectory() as tmp:
        if sha256(source.read()).hexdigest() != digest:
            raise ValueError(f"{name} digest differs")
        source.seek(0)
        root = Path(tmp)
        with ZipFile(source) as archive:
            raw = archive.read(manifest_name)
            manifest = json.loads(raw)
            members = manifest["sha256"] if mode == "fixed-pair" else manifest
            for member, expected in members.items():
                if sha256(archive.read(member)).hexdigest() != expected:
                    raise ValueError(f"{member} digest differs")
            archive.extractall(root)
        yield root, sha256(raw).hexdigest(), len(members)


def run(script, *args):
    # Drop Python options inherited by the author's child processes as well.
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONOPTIMIZE", "PYTHONPATH", "PYTHONHOME")}
    return subprocess.check_output([sys.executable, "-E", "-s", "-B", script, *args],
                                   env=env, cwd=script.parent, text=True)


def read(path):
    return json.loads(path.read_bytes())


def primary_bounds(path):
    spec = importlib.util.spec_from_file_location("mub_fixed_pair", path)
    kit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kit)
    residual = row_error = Fraction(0)
    matrix = []
    for column, target in kit.constraints():
        interval, jacobian = kit.enclose_at_center(column, target)
        residual = max(residual, *map(abs, interval))
        row = [Fraction(round((lo+hi)*500000), 10**6) for lo, hi in jacobian]
        matrix.append(row)
        row_error = max(row_error, sum(max(abs(lo-a), abs(hi-a)) for (lo, hi), a in zip(jacobian, row)))
    inverse_norm = max(sum(map(abs, row)) for row in kit.inverse(matrix))
    hessian_change = 2*4*2**2*kit.DIM**2*kit.RADIUS
    contraction = inverse_norm*(row_error+hessian_change)
    displacement = inverse_norm*residual
    image = displacement+contraction*kit.RADIUS
    if len(matrix) != 20 or contraction >= 1 or image >= kit.RADIUS:
        raise ValueError("primary box is not a strictly contracting self-map")
    return dict(primary_existence_inverse_norm=str(inverse_norm), primary_existence_contraction=str(contraction),
                primary_existence_displacement=str(displacement), primary_existence_image_radius=str(image))


def fixed_pair(root, manifest_digest, count):
    local = root/"local-receipt.json"
    run(root/"replay.py", "--receipt", local)
    receipt = read(local)
    archived = read(root/"verification-rev1.json")
    if receipt["status"] != "PASS" or receipt["exact_endpoints"] != archived["exact_endpoints"]:
        raise ValueError("independent minor endpoints differ from the deposited receipt")
    bounds = primary_bounds(root/"verify_mub6_unbiased_pair.py")
    other = receipt["published_independent_existence"]
    endpoints = receipt["exact_endpoints"]["primary"]
    return dict(authority_effect="None", accepted=True, archive_sha256=ARCHIVES["fixed-pair"][1],
                manifest_sha256=manifest_digest, verified_members=count, center_numerators=receipt["input"]["center_numerators"],
                **bounds, independent_within_basis=other["within_basis_identities"],
                independent_cross_basis=other["cross_basis_identities"],
                independent_sign_flip_exchanges=other["nonstandard_columns_exchanged_by_sign_flip"],
                independent_inverse_norm_upper_21dp=other["inverse_norm_upper"],
                independent_contraction_upper_21dp=other["contraction_upper"],
                independent_displacement_upper_21dp=other["center_displacement_upper"],
                independent_image_radius_upper_21dp=other["box_image_radius_upper"],
                primary_cofactor_norm_sq=endpoints["first_axis_cofactor_norm_squared"],
                primary_positive_minor=endpoints["positive_minor"], primary_negative_minor=endpoints["negative_minor"],
                primary_endpoints_match_archived=True, independent_audit_matches_archived=True, strict_paper_enclosures_hold=True)


def regular(root, manifest_digest, count):
    folder = root/"2026-11-30/MUB6-full-scope/quaternionic"
    old = root/"2026-11-28/pap/work"
    replay = json.loads(run(folder/"replay.py"))
    if replay["status"] != "PASS" or len(replay["checked"]) != 5:
        raise ValueError("incomplete regular-stratum replay")
    circles = json.loads(run(old/"general-triples-branches/certify_circles.py"))
    graph = read(old/"general-triples-graph/expanded-graph-receipt.json")
    mixed = read(old/"general-triples-structure/expanded-mixed-certificate.json")
    reduction = read(folder/"reduction-receipt.json")
    isolation = read(folder/"circle-isolation-receipt.json")
    zero = read(folder/"zero-coordinate-receipt.json")
    fields = {(r["prime"], r["root"]) for r in isolation["cases"] if r["gcd"] == [1]}
    if len(fields) != 1 or any(r["gcd"] != [1] for r in isolation["cases"]):
        raise ValueError("transverse minors have a common factor or incompatible residue fields")
    prime, primitive = fields.pop()
    num, den = map(int, mixed["exact_min_sample_squared"])
    return dict(authority_effect="None", accepted=True, archive_sha256=ARCHIVES["regular"][1],
                sha256_manifest_sha256=manifest_digest, verified_members=count,
                born_nodal_checks=circles["born_nodal_checks"], circle_labels=circles["circle_labels"],
                distinct_ray_circles=circles["distinct_ray_circles"], circle_union_triangles=circles["triangles_in_union"],
                within_color_squared_overlap_lower=circles["within_color_squared_overlap_lower_bound"],
                area_identity=reduction["area_identity"], real_phase_slice_excluded=reduction["real_phase_slice_excluded"],
                finite_sign_patterns=reduction["finite_sign_patterns"], regular_chirp_identities=reduction["regular_chirp_identities"],
                isolation_labels_certified=len(isolation["cases"]), isolation_transverse_rank=isolation["transverse_rank"],
                isolation_prime=prime, isolation_primitive_root=primitive, isolated_boxes=graph["exact_isolated_roots_in_disjoint_boxes"],
                maximum_contraction_upper=graph["maximum_contraction_rounded_up"], maximum_image_radius_upper=graph["maximum_image_radius_rounded_up"],
                unordered_pairs_tested=graph["unordered_pairs_tested"], possible_edges=graph["possible_edges"],
                upper_graph_triangles=graph["triangles_in_upper_graph"], minimum_separated_center_component=graph["minimum_separated_center_component"],
                mixed_circles=mixed["circles"], mixed_mesh_nodes=mixed["mesh_nodes"], mixed_min_sample_squared=str(Fraction(num, den)),
                mixed_sample_modulus_lower=mixed["sample_modulus_lower"], mixed_uniform_modulus_lower=mixed["all_angles_and_boxes_modulus_lower"],
                zero_coord_excluded_patterns=zero["excluded_sign_patterns"],
                zero_coord_min_failure_lower=str(Fraction(zero["strict_phase_failure_lower_numerator"], zero["interval_scale"])),
                zero_coord_candidates_checked=zero["regular_zero_row_candidates_checked"], zero_coord_matched_boxes=zero["matched_isolated_boxes"],
                zero_coord_matched_indices=zero["matched_indices"], zero_coord_multiplicity=zero["matched_multiplicity"])


def report(arguments):
    if len(arguments) not in (2, 3) or arguments[0] != "--mode" or arguments[1] not in ARCHIVES:
        raise ValueError("expected --mode fixed-pair|regular [VERIF_PKG_DIR]")
    mode = arguments[1]
    package = Path(arguments[2]) if len(arguments) == 3 else KITS.parent
    with extracted(mode, package) as packet:
        result = (fixed_pair if mode == "fixed-pair" else regular)(*packet)
    return {"authority_effect": "None", "mode": mode, mode.replace("-", "_"): result, "accepted": result["accepted"]}
