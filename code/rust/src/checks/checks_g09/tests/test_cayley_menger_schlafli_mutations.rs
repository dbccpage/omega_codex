//! Statement mutations across the two Test 1b Gravity-refinement Lean modules
//! (`DER-15010`, `DER-15011`, `DER-15012`) that must fail to compile:
//! - `lean4/WitnessedDifference/CayleyMengerSchlafli.lean`
//! - `lean4/WitnessedDifference/CurvatureRefinement.lean`
//!
//! Each mutation alters a theorem conclusion to a mathematically false statement over `Q`.
//! Both unmutated modules are compiled first as controls, and all six mutants (`3` per module)
//! are compiled sequentially under `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const CMS_HARNESS: Harness = Harness::new(
    "lean4/WitnessedDifference/CayleyMengerSchlafli.lean",
    "CayleyMengerSchlafliMutant.lean",
);

const CURVATURE_REFINEMENT_HARNESS: Harness = Harness::new(
    "lean4/WitnessedDifference/CurvatureRefinement.lean",
    "CurvatureRefinementMutant.lean",
);

const CMS_MUTATIONS: &[Mutation] = &[
    (
        "M01_cms_quadInv_split_zero_divisor_claims_nonzero_product",
        "    u ≠ qzero 1 ∧ v ≠ qzero 1 ∧ qmul u v = qzero 1 ∧",
        "    u ≠ qzero 1 ∧ v ≠ qzero 1 ∧ qmul u v ≠ qzero 1 ∧",
    ),
    (
        "M02_cms_schlafli_upper_sum_claims_nonzero",
        "    sumUpper (d + 1) (schlafliT B dB) = 0 := by",
        "    sumUpper (d + 1) (schlafliT B dB) = 1 := by",
    ),
    (
        "M03_cms_stellar_hessian_claims_half_entry",
        "theorem stellarHessian_all_quarter (i j : Fin 4) :\n    stellarHessian i j = 1 / 4 := by",
        "theorem stellarHessian_all_quarter (i j : Fin 4) :\n    stellarHessian i j = 1 / 2 := by",
    ),
];

const CURVATURE_REFINEMENT_MUTATIONS: &[Mutation] = &[
    (
        "M04_cr_tetrahedron_gb_claims_four_full_turns",
        "    V - F / 2 = 2 ∧\n    V - L + F = 2 ∧\n    (V - F / 2) ≠ 4 := by",
        "    V - F / 2 = 4 ∧\n    V - L + F = 2 ∧\n    (V - F / 2) ≠ 2 := by",
    ),
    (
        "M05_cr_torus_cap_blowup_claims_quadratic_rate",
        "    (apexDeficit * apexDeficit) / dualAreaSq =\n      4 * (natToQ N * natToQ N * natToQ N * natToQ N) / 3 := by",
        "    (apexDeficit * apexDeficit) / dualAreaSq =\n      4 * (natToQ N * natToQ N) / 3 := by",
    ),
    (
        "M06_cr_schwarz_lantern_excess_claims_half_N",
        "theorem schwarzLantern_excess_over_two_pi (N : Nat) (hN : 64 ≤ N) (A_lateral twoPi : Q)\n    (harea : natToQ N / 4 ≤ A_lateral) (hpi : twoPi ≤ 8) :\n    natToQ N / 8 ≤ A_lateral - twoPi := by",
        "theorem schwarzLantern_excess_over_two_pi (N : Nat) (hN : 64 ≤ N) (A_lateral twoPi : Q)\n    (harea : natToQ N / 4 ≤ A_lateral) (hpi : twoPi ≤ 8) :\n    natToQ N / 2 ≤ A_lateral - twoPi := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    CMS_HARNESS.assert_table_well_formed(CMS_MUTATIONS);
    CURVATURE_REFINEMENT_HARNESS.assert_table_well_formed(CURVATURE_REFINEMENT_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 2] = [
        (&CMS_HARNESS, CMS_MUTATIONS),
        (&CURVATURE_REFINEMENT_HARNESS, CURVATURE_REFINEMENT_MUTATIONS),
    ];

    let mut faults = Vec::new();
    for (harness, mutations) in suites {
        let original = harness.original();
        let control = harness.compile(&original);
        if !control.ok() {
            faults.push(format!(
                "{} does not compile (code {:?})\n{}",
                harness.source, control.code, control.out
            ));
            continue;
        }
        for (label, old, new) in mutations {
            let count = original.matches(old).count();
            if count != 1 {
                faults.push(format!(
                    "{label}: anchor occurs {count} times in {}",
                    harness.source
                ));
                continue;
            }
            if harness.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles in {}", harness.source));
            }
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
