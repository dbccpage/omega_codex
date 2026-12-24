"""Replay the CHSH norm-admission evidence and write verification.json.

Run from any directory with the repository Python environment and cargo. --lean-bin may
select an installed Lean executable; otherwise the declared toolchain under
ELAN_HOME is used. Mathlib must already be built (lake build CHSHAdmission).
The receipt records commands and working directories relative to the
repository, so it carries no machine-specific paths.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
LEAN_SOURCE = ROOT / "fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean"
THEOREMS = """unitEffect_iff_dual_bound correlator_bound dual_sum_difference_bound algebraic_bound
chsh_sq_le_eight chsh_le_two_sqrt_two reconstructed_polarization
inner_product_implies_parallelogram probability_nonnegative probability_normalized
marginal_alice marginal_bob probability_recovers_correlator deterministic_local_bound
positive_mixture_bound l1_effect_plus l1_effect_minus l1_pr_witness
l1_fails_parallelogram linfty_effect_first linfty_effect_second linfty_pr_witness
l2_effect l2_norm_sq l2_parallelogram l2_upper_bound l2_witness_effects l2_attainment
bitSymmetry_of_normedSpace parallelogram_of_upperParallelogram
reconstructed_polarization_of_upperParallelogram
chsh_le_two_sqrt_two_of_upperParallelogram l2_upper_parallelogram l2_bit_symmetry
l1_fails_upper_parallelogram l1_fails_ptolemy linfty_fails_ptolemy polar_so2_alignment
so2_invariant_norm_sq_eq_euclidean upperParallelogram_of_so2TwoModeReversibility
parallelogram_of_so2TwoModeReversibility chsh_le_two_sqrt_two_of_so2TwoModeReversibility
l2_so2_norm_sq_invariant l2_so2TwoModeReversibility l1_fails_so2TwoModeReversibility
l1_fails_birkhoff_james_symmetry holder_self_dual_iff_p_eq_two spinFactor_comm
spinFactor_jordan_identity spinFactor_trace_parallelogram
jordanHermitianDim_bipartite_defect localTomography_iff_d_eq_two
chsh_sq_le_four_mul_sum_sq chsh_sq_le_eight_of_informationCausality
local_box_informationCausality pr_box_violates_informationCausality
chsh_le_two_sqrt_two_of_informationCausality rac_quadratic_bound_of_parallelogram
informationCausality_of_parallelogram birkhoff_james_iff_inner_eq_zero_of_parallelogram
birkhoff_james_symm_of_parallelogram l2_birkhoff_james_iff_inner_eq_zero
l2_birkhoff_james_symmetry apollonius_iff_parallelogram l1_fails_apollonius
l2_schoenberg_four_point_negative_type l1_fails_schoenberg_four_point_negative_type
frechet_iff_parallelogram l1_fails_frechet ficken_symm_of_parallelogram
l1_fails_ficken_symm isosceles_iff_pythagorean_of_parallelogram
l1_isosceles_without_pythagorean euler_four_square_identity
hopf_fibration_bloch_norm_identity schur_complement_gram_psd_iff_tsirelson
positive_orthant_self_dual qsqrt2_galois_conjugate_hadamard_conservation
qsqrt2_galois_conjugate_state_divergence quartic_rival_breaks_hadamard_conservation
l2_cayley_menger_four_point_zero l1_fails_cayley_menger_four_point
schur_hadamard_product_psd l1_cosine_gram_fails_psd landau_chsh_sq_commutator_identity selfAdjointReflection_norm_le
landau_chsh_operator_norm_sq_le_eight ficken_symm_implies_birkhoff_james_symm
ficken_symm_implies_homogeneous_isosceles hexagon_radon_reciprocity_without_ficken_reaches_three
hexagon_norm_laws hexagon_birkhoff_james_symmetry
qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze
qsqrt2_hadamard_family_positive_squeeze_selects_sqrt2
three_sector_norm_conservation_implies_quadratic_additivity
three_sector_norm_conservation_nonneg_normalized_implies_born
hadamard_conservation_implies_sqrt2_scaling_and_parallelogram
pell_conjugate_amplification_and_sqrt2_homogeneity
householder_three_fifths_four_fifths_exchange
two_sector_circle_conservation_pythagorean_multipliers""".split()


def run(command, cwd=ROOT, env=None):
    p = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=600)
    shown = [Path(str(command[0])).name, *(str(x) for x in command[1:])]
    return {"command": shown, "cwd": Path(cwd).relative_to(ROOT).as_posix(),
            "exit_code": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path)
    args = parser.parse_args()
    toolchain = (ROOT / "lean4/lean-toolchain").read_text().strip()
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    binary = args.lean_bin or (elan / "toolchains" /
        toolchain.replace("/", "--").replace(":", "---") / "bin" /
        ("lean.exe" if os.name == "nt" else "lean"))
    if not binary.is_file():
        parser.error("declared Lean binary not found; supply --lean-bin")
    env = os.environ.copy()
    lean_dir = ROOT / "lean4"
    env["LEAN_PATH"] = os.pathsep.join(str(p.relative_to(lean_dir)) for p in [
        lean_dir / "b/lib/lean",
        *sorted((lean_dir / ".lake/packages").glob("*/.lake/build/lib/lean")),
    ])
    print("Checking Lean declarations and axiom dependencies...", flush=True)
    lean = run([str(binary), "CHSHNormAdmission.lean"], lean_dir, env)
    reported = dict(re.findall(
        r"'CHSHNormAdmission\.([^']+)' depends on axioms: \[([^\]]*)\]", lean["stdout"]))
    axioms = {k: sorted(filter(None, (s.strip() for s in v.split(","))))
              for k, v in reported.items()}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_ok = set(axioms) == set(THEOREMS) and all(set(a) <= allowed for a in axioms.values())
    hole_free = not re.search(r"\b(sorry|admit|axiom)\b", LEAN_SOURCE.read_text(encoding="utf-8"))
    print("Checking exact replay, negative controls, and atlas...", flush=True)
    checks = {
        "lean": lean,
        "tests": run(["cargo", "test", "-q", "-p", "tfqm_chsh_norm_admission",
                      "--test", "replay", "--", "--skip", "replay_matches_the_recorded_receipt"],
                     ROOT / "code/rust"),
        "exact_checks": run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider",
            "evidence/chsh_norm_admission/checks"]),
        "atlas": run(["cargo", "test", "-q", "-p", "theory_of_finite_qm", "--test", "qm_atlas_loc"],
                     ROOT / "code/rust"),
        "dag": run([sys.executable, "-I", "-X", "utf8", "dag/derivations/implementation/validate_derivation_dag.py",
                    "--repo-root", "."]),
    }
    replay_run = run(["cargo", "run", "-q", "--release", "-p", "tfqm_chsh_norm_admission",
                      "--bin", "chsh_norm_admission_replay"], ROOT / "code/rust")
    checks["replay"] = {**replay_run, "stdout": ""}
    replay = json.loads(replay_run["stdout"]) if replay_run["exit_code"] == 0 else None
    crate = ROOT / "code/rust/src/chsh_norm_admission"
    tracked_inputs = [LEAN_SOURCE, crate / "lib.rs", crate / "main.rs", Path(__file__),
        crate / "tests/replay.rs", ROOT / "code/rust/tests/qm_atlas_loc.rs",
        ROOT / "docs/QM_PROBLEM_AND_PROOF_ATLAS.md",
        ROOT / "lean4/lean-toolchain", ROOT / "../../../../../../fm/lean/lake-manifest.json",
        ROOT / "lean4/lakefile.lean", ROOT / "dag/derivation_dag.json",
        ROOT / "dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md",
        *sorted((HERE / "checks").glob("*.py"))]
    passed = (axiom_ok and hole_free and replay is not None
              and all(c["exit_code"] == 0 for c in checks.values()))
    receipt = {
        "schema": "chsh-norm-admission-verification/1",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Conditional norm/dual theorems and exact finite checks only; no selection of the supplied premises.",
        "scope_passed": passed,
        "toolchain": toolchain,
        "lean_version": run([str(binary), "--version"])["stdout"].strip(),
        "checks": checks,
        "expected_theorems": THEOREMS,
        "axiom_audit_passed": axiom_ok,
        "axiom_dependencies": axioms,
        "no_source_holes_or_new_axioms": hole_free,
        "finite_replay": replay,
        "source_sha256": {str(p.relative_to(ROOT)).replace(os.sep, "/"):
                          hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked_inputs},
        "limitations": ["No derivation of carriers, real scalars, norm, effects or probability rule from Genesis.",
                        "Parallelogram law is an explicit premise of the general quadratic bound.",
                        "Negative controls are tests of invalid data, not a proof of minimal assumptions.",
                        "Information causality enters only as the supplied quadratic condition E_I^2 + E_II^2 <= 1; it is not derived from an information measure.",
                        "The general theorems hold in every real normed space; the l1 and l_infinity failures are proved on the plane only. Results named *_of_parallelogram go one way and are not characterizations."],
    }
    (HERE / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"scope_passed": passed, "theorems": len(axioms),
                      "checks": {k: v["exit_code"] for k, v in checks.items()}}))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
