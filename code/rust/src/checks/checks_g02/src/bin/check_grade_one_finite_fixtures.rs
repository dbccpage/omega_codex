//! Replay the exact libtest cases cited by the finite-fixture worksheet.
use codex_check_common::repo_root;
use std::process::Command;

struct Suite {
    package: &'static str,
    target: &'static [&'static str],
    cases: &'static [&'static str],
}

const SUITES: &[Suite] = &[
    Suite {
        package: "checks_g02",
        target: &["--test", "test_grade_one_fermions"],
        cases: &[
            "signed_measure::tests::exact_opposite_mask_charges",
            "car_ring::tests::exact_atomic_moments_on_the_labelled_ring",
        ],
    },
    Suite {
        package: "engine_homology",
        target: &["--lib"],
        cases: &[
            "maurer_cartan::tests::try_new_accepts_valid_lie_algebra",
            "maurer_cartan::tests::try_new_rejects_jacobi_violation",
            "maurer_cartan::tests::try_new_rejects_non_antisymmetric_table",
        ],
    },
    Suite {
        package: "tfqm_linear_algebra",
        target: &["--lib"],
        cases: &[
            "linear_algebra::smith_form::admitted_smith_challenges::smith_grid_matches_determinantal_divisors_and_unimodular_transforms",
        ],
    },
    Suite {
        package: "engine_solvers",
        target: &["--lib"],
        cases: &[
            "solver_graph_phi1_distance::paper_conformance::rational_triangle_uses_exact_weighted_minimum",
            "solver_graph_phi1_distance::paper_conformance::planar_triangular_multi_cycle_b1_2",
            "solver_graph_phi1_distance::paper_conformance::kagome_trimer_multi_cycle_b1_4",
        ],
    },
    Suite {
        package: "tfqm_finite_probability",
        target: &["--lib"],
        cases: &[
            "pfp_old_image_injective::tests::pfp_old_image_injective_law_forces_injective_and_counts_match_closed_form",
            "pfp_old_image_injective::tests::pfp_old_image_injective_degenerate_cases_and_replay",
        ],
    },
    Suite {
        package: "linear_algebra",
        target: &["--lib"],
        cases: &[
            "exact_field::elimination::tests::solve_inconsistent_yields_a_replayable_certificate",
        ],
    },
    Suite {
        package: "engine_quantum_physics",
        target: &["--lib"],
        cases: &[
            "regge_gravity_ghz_chern_finite_maps::tests::test_qm230_phase_damping_three_applications",
        ],
    },
    Suite {
        package: "theory_of_finite_qm",
        target: &["--example", "grade_one_quadratic_encoding"],
        cases: &[
            "quadratic_encoding_checks_all_declared_pairs",
        ],
    },
];

fn main() -> Result<(), String> {
    let root = repo_root();
    for suite in SUITES {
        for name in suite.cases {
            let output = Command::new("cargo")
                .current_dir(&root)
                .args(["test", "--locked", "--offline", "--manifest-path", "code/rust/Cargo.toml", "-p", suite.package])
                .args(suite.target)
                .args(["--", name, "--exact", "--format", "pretty"])
                .output().map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&output.stdout);
            if !output.status.success() || !stdout.lines().any(|line| line == format!("test {name} ... ok")) {
                return Err(format!("{} {name}: {stdout}\n{}", suite.package, String::from_utf8_lossy(&output.stderr)));
            }
            println!("{} {name} passed", suite.package);
        }
    }
    Ok(())
}
