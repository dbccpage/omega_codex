use finite_qm::{
    authority_from_structure, bell_amplitude_population, born_l1_reencoding, born_total,
    channel_population_shadow, check::check_dag, check::check_join, competitor,
    double_slit_visibility_duality, dw_galois_counterexample, factors_on_declared_product,
    gate_triple, kernel_action, kraus_resolution, mix, mix_triple, path_sum_step, quarter_triple,
    quarter_turn, quantum_eraser_flat_sum, reading_paths, rotation_population_split,
    controlled_phase_factor, sector_add, separable_half_mixture_population,
    third_order, two_path_interference, Edge, Gauss, Kraus, MatrixRole, Rational, Sector, StructureCert,
    WitnessError, ZSqrt2,
};
use std::path::PathBuf;

fn repo_file(parts: &[&str]) -> PathBuf {
    let mut path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    path.pop();
    path.pop();
    path.pop();
    for part in parts {
        path.push(part);
    }
    path
}

#[test]
fn l1_reencodes_born_value_on_a_finite_vector() {
    let weights = born_l1_reencoding(&[Gauss::real(3), Gauss::real(4)]).unwrap();
    assert_eq!(weights, vec![Rational::new(9, 25).unwrap(), Rational::new(16, 25).unwrap()]);
    let sum = weights[0].add(weights[1]).unwrap();
    assert_eq!(sum, Rational::new(1, 1).unwrap());
}

#[test]
fn zero_mass_is_refused() {
    let err = born_l1_reencoding(&[Gauss::real(0), Gauss { re: 0, im: 0 }]).unwrap_err();
    assert_eq!(err, WitnessError::ZeroMass);
}

#[test]
fn cross_term_is_not_the_l1_sum() {
    let same = two_path_interference(Gauss::real(1), Gauss::real(1)).unwrap();
    let opposite = two_path_interference(Gauss::real(1), Gauss::real(-1)).unwrap();
    assert_eq!(same.coherent, 4);
    assert_eq!(same.l1_sum, 2);
    assert_ne!(same.coherent, same.l1_sum);
    assert_eq!(opposite.coherent, 0);
    assert_eq!(opposite.l1_sum, 2);
    assert_eq!(same.l1_sum, opposite.l1_sum);
    assert_ne!(same.coherent, opposite.coherent);
}

#[test]
fn product_factors_and_bell_does_not() {
    assert_eq!(
        factors_on_declared_product(MatrixRole::PureAmplitude, [[1, 1], [0, 0]]).unwrap(),
        true
    );
    assert_eq!(
        factors_on_declared_product(MatrixRole::PureAmplitude, [[1, 0], [0, 1]]).unwrap(),
        false
    );
}

#[test]
fn one_path_sum_step_equals_the_kernel() {
    let edges = [
        Edge { from: 0, to: 0, weight: 2 },
        Edge { from: 1, to: 0, weight: 3 },
        Edge { from: 0, to: 1, weight: 0 },
        Edge { from: 1, to: 1, weight: 1 },
    ];
    let state = [4, 5];
    let summed = path_sum_step(2, &edges, &state).unwrap();
    let acted = kernel_action(2, &edges, &state).unwrap();
    assert_eq!(summed, acted);
    assert_eq!(summed, vec![23, 5]);
}

#[test]
fn population_shadow_of_a_swap_is_column_stochastic() {
    let swap = Kraus {
        matrix: [
            [Gauss::real(0), Gauss::real(1)],
            [Gauss::real(1), Gauss::real(0)],
        ],
    };
    let shadow = channel_population_shadow(&[swap]).unwrap();
    assert_eq!(shadow[0][0], Rational::new(0, 1).unwrap());
    assert_eq!(shadow[1][0], Rational::new(1, 1).unwrap());
    assert_eq!(shadow[0][1], Rational::new(1, 1).unwrap());
    assert_eq!(shadow[1][1], Rational::new(0, 1).unwrap());
    assert_eq!(shadow[0][0].add(shadow[1][0]).unwrap(), Rational::new(1, 1).unwrap());
    assert_eq!(shadow[0][1].add(shadow[1][1]).unwrap(), Rational::new(1, 1).unwrap());
}

#[test]
fn a_non_channel_is_refused() {
    let fat = Kraus {
        matrix: [
            [Gauss::real(2), Gauss::real(0)],
            [Gauss::real(0), Gauss::real(0)],
        ],
    };
    assert_eq!(channel_population_shadow(&[fat]).unwrap_err(), WitnessError::NotAChannel);
}

#[test]
fn column_sums_of_one_do_not_resolve_the_identity() {
    let bad = Kraus {
        matrix: [
            [Gauss::real(1), Gauss::real(1)],
            [Gauss::real(0), Gauss::real(0)],
        ],
    };
    let resolution = kraus_resolution(&[bad]).unwrap();
    assert_eq!(resolution.column_sums, [1, 1]);
    assert_eq!(resolution.gram[0][1], Gauss::real(1));
    assert_eq!(channel_population_shadow(&[bad]).unwrap_err(), WitnessError::NotAChannel);
    let identity = Kraus {
        matrix: [
            [Gauss::real(1), Gauss::real(0)],
            [Gauss::real(0), Gauss::real(1)],
        ],
    };
    assert!(channel_population_shadow(&[identity]).is_ok());
}

#[test]
fn population_table_is_not_an_amplitude_matrix() {
    assert_eq!(bell_amplitude_population(), separable_half_mixture_population());
    assert_eq!(bell_amplitude_population(), [1, 0, 0, 1]);
    let shared = [[1, 0], [0, 1]];
    assert_eq!(
        factors_on_declared_product(MatrixRole::PopulationTable, shared).unwrap_err(),
        WitnessError::NotAnAmplitudeMatrix
    );
    assert_eq!(
        factors_on_declared_product(MatrixRole::PureAmplitude, shared).unwrap(),
        false
    );
}

#[test]
fn seven_readings_split_born_from_the_competitor() {
    let (x, y, z) = reading_paths();
    let xy = sector_add(x, y).unwrap();
    let xz = sector_add(x, z).unwrap();
    let yz = sector_add(y, z).unwrap();
    let xyz = sector_add(xy, z).unwrap();
    for sector in [x, y, z] {
        assert_eq!(born_total(sector).unwrap(), 1);
        assert_eq!(competitor(sector).unwrap(), 1);
    }
    for sector in [xy, xz, yz] {
        assert_eq!(born_total(sector).unwrap(), 2);
        assert_eq!(competitor(sector).unwrap(), 2);
    }
    assert_eq!(born_total(xyz).unwrap(), 3);
    assert_eq!(competitor(xyz).unwrap(), 2);
    assert_eq!(third_order(born_total, x, y, z).unwrap(), 0);
    assert_eq!(third_order(competitor, x, y, z).unwrap(), -1);
}

#[test]
fn gates_permute_the_triple_on_a_finite_window() {
    for p in -2..=2 {
        for q in -2..=2 {
            for r in -2..=2 {
                for s in -2..=2 {
                    let sector = Sector {
                        a: Gauss { re: p, im: q },
                        b: Gauss { re: r, im: s },
                    };
                    let triple = gate_triple(sector).unwrap();
                    let mixed = mix(sector).unwrap();
                    assert_eq!(gate_triple(mixed).unwrap(), mix_triple(triple).unwrap());
                    let turned = quarter_turn(sector).unwrap();
                    assert_eq!(gate_triple(turned).unwrap(), quarter_triple(triple).unwrap());
                    if (p == 0 && q == 0) || (r == 0 && s == 0) {
                        assert_eq!(competitor(sector).unwrap(), born_total(sector).unwrap());
                    }
                }
            }
        }
    }
}

#[test]
fn structure_does_not_grant_authority() {
    let granted_shape = StructureCert { claim_id: "FQ-INT".to_string(), derived: true };
    let refused_shape = StructureCert { claim_id: "FQ-QED".to_string(), derived: false };
    let yes = authority_from_structure(&granted_shape);
    let no = authority_from_structure(&refused_shape);
    assert!(!yes.grants_authority);
    assert!(!no.grants_authority);
    assert_eq!(yes.reviewed_claim, "FQ-INT");
    assert_eq!(no.reviewed_claim, "FQ-QED");
}

#[test]
fn shipped_dag_matches_the_monograph_twice() {
    let dag = repo_file(&["docs", "sources", "fq_derivation_dag.json"]);
    let monograph = repo_file(&["docs", "sources", "finite_qm_monograph_fq.md"]);
    let first = check_dag(&dag, &monograph).unwrap();
    let second = check_dag(&dag, &monograph).unwrap();
    assert!(first.acyclic);
    assert!(!first.inert_identification);
    assert_eq!(first, second);
    assert_eq!(first.node_count, first.monograph_count);
    assert!(first.node_count > 0);
}

#[test]
fn gutted_one_equals_one_theorems_fail_the_join() {
    let dir = std::env::temp_dir().join(format!("fq-join-gap-{}", std::process::id()));
    let lean = dir.join("Lean");
    std::fs::create_dir_all(&lean).unwrap();
    let monograph = "### FQ-L1\n- Type: mechanized\n- Witness: Lean `l1_total_is_sum_of_born_values`.\n### FQ-CPTP\n- Type: mechanized\n- Witness: Lean `population_shadow_columns`.\n";
    let join = r#"{"claims":[
        {"id":"FQ-L1","type":"mechanized","lean":"l1_total_is_sum_of_born_values","marker":null},
        {"id":"FQ-CPTP","type":"mechanized","lean":"population_shadow_columns","marker":null}
    ]}"#;
    std::fs::write(dir.join("mono.md"), monograph).unwrap();
    std::fs::write(dir.join("join.json"), join).unwrap();
    std::fs::write(
        lean.join("Stub.lean"),
        "theorem l1_total_is_sum_of_born_values : 1 = 1 := by rfl\n\
         theorem population_shadow_columns : 1 = 1 := by rfl\n",
    )
    .unwrap();
    let missing_ratios = check_join(&dir.join("join.json"), &lean, &dir.join("mono.md")).unwrap_err();
    assert!(
        missing_ratios.contains("9/25"),
        "{missing_ratios}"
    );
    std::fs::write(
        lean.join("Stub.lean"),
        "theorem l1_total_is_sum_of_born_values :\n\
             bornNum 3 = (9/25 : Rat) ∧ bornNum 4 = (16/25 : Rat) := by rfl\n\
         theorem population_shadow_columns : 1 + 0 = 1 ∧ 0 + 1 = 1 := by decide\n",
    )
    .unwrap();
    let missing_columns = check_join(&dir.join("join.json"), &lean, &dir.join("mono.md")).unwrap_err();
    assert!(
        missing_columns.contains("swap columns"),
        "{missing_columns}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn shipped_join_matches_lean_sources() {
    let join = repo_file(&["lean4", "finite_qm_core", "claim_join.json"]);
    let lean_dir = repo_file(&["lean4", "finite_qm_core", "FiniteQM"]);
    let monograph = repo_file(&["docs", "sources", "finite_qm_monograph_fq.md"]);
    let report = check_join(&join, &lean_dir, &monograph).unwrap();
    assert_eq!(report.sorry_hits, 0);
    assert_eq!(report.fenced_as_proved, 0);
    assert_eq!(report.claim_count, report.monograph_count);
    assert!(report.mechanized > 0);
}

#[test]
fn exact_witnesses_refuse_out_of_range_arithmetic_and_edges() {
    use finite_qm::{Rational, WitnessError};
    let huge = Gauss::real(1_i64 << 32);
    assert_eq!(born_l1_reencoding(&[huge, Gauss::real(1)]), Err(WitnessError::Overflow));
    assert_eq!(two_path_interference(huge, huge), Err(WitnessError::Overflow));
    assert_eq!(Rational::new(2, i64::MIN), Rational::new(-1, 1_i64 << 62));
    assert_eq!(Rational::new(1, i64::MIN), Err(WitnessError::Overflow));
    let edges = [Edge { from: 0, to: 1, weight: 1 }];
    assert_eq!(kernel_action(1, &edges, &[1]), Err(WitnessError::OutOfRange));
    assert_eq!(path_sum_step(1, &edges, &[1]), Err(WitnessError::OutOfRange));
}

#[test]
fn join_cannot_borrow_another_claims_witness_or_marker() {
    let join = repo_file(&["lean4", "finite_qm_core", "claim_join.json"]);
    let lean = repo_file(&["lean4", "finite_qm_core", "FiniteQM"]);
    let mono = repo_file(&["docs", "sources", "finite_qm_monograph_fq.md"]);
    let original = std::fs::read_to_string(join).unwrap();
    let copy = std::env::temp_dir().join(format!("fq-wrong-binding-{}.json", std::process::id()));
    for (old, new, error) in [
        ("phase_invisible_to_born", "interference_not_l1", "differs from the monograph witness"),
        ("fence:luders-not-derived", "fence:full-separability-open", "marker differs"),
    ] {
        std::fs::write(&copy, original.replace(old, new)).unwrap();
        assert!(check_join(&copy, &lean, &mono).unwrap_err().contains(error));
    }
    std::fs::remove_file(copy).unwrap();
}

#[test]
fn dw_galois_counterexample_clears_to_137_48() {
    let (square, conjugate, denominator) = dw_galois_counterexample().unwrap();
    assert_eq!(square, ZSqrt2 { re: 137, sq: 48 });
    assert_eq!(conjugate, ZSqrt2 { re: 137, sq: -48 });
    assert_eq!(denominator, 289);
    assert_eq!(square.re * square.re, 137 * 137);
}

#[test]
fn double_slit_visibility_duality_is_36_plus_64() {
    let (visibility, distinguishability, mass) = double_slit_visibility_duality(9, 1, 10, 1).unwrap();
    assert_eq!((visibility, distinguishability, mass), (36, 64, 100));
    assert_eq!(visibility + distinguishability, mass);
}

#[test]
fn quantum_eraser_flat_sum_is_twice_the_unconditioned_weight() {
    let (plus, minus, flat) = quantum_eraser_flat_sum(1, 1, 1).unwrap();
    assert_eq!((plus, minus, flat), (4, 0, 4));
    assert_eq!(plus + minus, flat);
    let equiprobable = (plus + minus) / 2;
    assert_eq!(equiprobable, flat / 2);
}

#[test]
fn rotation_population_split_is_49_576_and_one() {
    let (plus_first, plus_second, minus_first, minus_second, cross_plus, cross_minus) =
        rotation_population_split().unwrap();
    assert_eq!((plus_first, plus_second), (-7, 24));
    assert_eq!((minus_first, minus_second), (25, 0));
    assert_eq!(plus_first * plus_first, 49);
    assert_eq!(plus_second * plus_second, 576);
    assert_eq!(49 + 576, 625);
    assert_eq!(minus_first * minus_first + minus_second * minus_second, 625);
    assert_eq!(cross_plus, -288);
    assert_eq!(cross_minus, 288);
    let diagonal = 3 * 3 * 3 * 3 + 4 * 4 * 4 * 4;
    assert_eq!(diagonal, 337);
    assert_eq!(diagonal + cross_plus, 49);
    assert_eq!(diagonal + cross_minus, 625);
}

#[test]
fn controlled_phase_factor_squares_to_four() {
    let (factor, square) = controlled_phase_factor().unwrap();
    assert_eq!((factor, square), (2, 4));
}
