#![forbid(unsafe_code)]

use tfq2520_observer_presheaf_pilot::{
    bell_nc2, caru10_model, caru_allowed_cells, caru_literal_sec4_buggy_witness, caru_witness_for,
    is_gyo_acyclic, normalize_nat_weights, pr_box2, vorobev_path3_glue, BellCtx,
    BellEmpiricalModel, DescentOutcome, PilotError, Rat,
};

#[test]
fn test_delta0_iff_no_signalling_and_zero_cocycle_blindness() {
    let nc = bell_nc2();
    let pr = pr_box2();
    assert!(nc.is_no_signalling().unwrap());
    assert!(pr.is_no_signalling().unwrap());
    assert!(!nc.global_support().is_empty());
    assert!(pr.global_support().is_empty());

    // Signalling mutant: break A1 marginal agreement between A1B1 and A1B2
    let half = Rat::new(1, 2).unwrap();
    let mut sig_tables = nc.tables.clone();
    sig_tables[BellCtx::A1B1.idx()] = vec![Rat::ONE, Rat::ZERO, Rat::ZERO, Rat::ZERO];
    sig_tables[BellCtx::A1B2.idx()] = vec![half, Rat::ZERO, half, Rat::ZERO];
    let sig = BellEmpiricalModel::from_rat_tables(2, sig_tables).unwrap();
    assert!(!sig.is_no_signalling().unwrap());
    let nonzero_edges: Vec<_> = sig
        .delta0()
        .unwrap()
        .into_iter()
        .filter(|(_, _, d)| !d.is_zero())
        .collect();
    assert!(!nonzero_edges.is_empty());
}

#[test]
fn test_maximal_cover_unique_gluing_vs_arc_cover_nge() {
    let nc = bell_nc2();
    assert_eq!(nc.global_support(), vec![[0, 0, 0, 0], [1, 0, 0, 1]]);
    assert_eq!(
        nc.classify_maximal_cover(),
        vec![
            DescentOutcome::Unique([0, 0, 0, 0]),
            DescentOutcome::Unique([1, 0, 0, 1]),
        ]
    );
    let pr = pr_box2();
    assert!(pr.classify_maximal_cover().is_empty());

    let arc = nc.classify_bell_arc_cover();
    assert_eq!(arc.len(), 4);
    let unique_count = arc.iter().filter(|x| matches!(x.2, DescentOutcome::Unique(_))).count();
    let nge_count = arc.iter().filter(|x| matches!(x.2, DescentOutcome::NoGlobalExtension)).count();
    assert_eq!(unique_count, 2);
    assert_eq!(nge_count, 2);
    assert!(arc.contains(&([0, 0, 0], [0, 0, 1], DescentOutcome::NoGlobalExtension)));
    assert!(arc.contains(&([1, 0, 0], [0, 0, 0], DescentOutcome::NoGlobalExtension)));
}

#[test]
fn test_vorobev_path3_gluing_and_4cycle_gyo_refusal() {
    assert!(is_gyo_acyclic(4, &[vec![0, 1], vec![1, 2], vec![2, 3]]));
    assert!(!is_gyo_acyclic(4, &[vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]]));

    // tfq_2515: path {0,1},{1,2},{2,3} with parity targets 0, 1, 1 (uniform on allowed pairs)
    let half = Rat::new(1, 2).unwrap();
    let e01 = [half, Rat::ZERO, Rat::ZERO, half];
    let e12 = [Rat::ZERO, half, half, Rat::ZERO];
    let e23 = [Rat::ZERO, half, half, Rat::ZERO];

    let joint = vorobev_path3_glue(&e01, &e12, &e23).unwrap();
    let total: Rat = joint.iter().copied().try_fold(Rat::ZERO, Rat::add).unwrap();
    assert_eq!(total, Rat::ONE);
    for &p in &joint {
        assert!(!p.is_negative());
    }

    // Recompute all three pairwise marginals directly from the 16-assignment distribution
    let mut m01 = [Rat::ZERO; 4];
    let mut m12 = [Rat::ZERO; 4];
    let mut m23 = [Rat::ZERO; 4];
    for x0 in 0..2 {
        for x1 in 0..2 {
            for x2 in 0..2 {
                for x3 in 0..2 {
                    let p = joint[(x0 << 3) | (x1 << 2) | (x2 << 1) | x3];
                    m01[x0 * 2 + x1] = m01[x0 * 2 + x1].add(p).unwrap();
                    m12[x1 * 2 + x2] = m12[x1 * 2 + x2].add(p).unwrap();
                    m23[x2 * 2 + x3] = m23[x2 * 2 + x3].add(p).unwrap();
                }
            }
        }
    }
    assert_eq!(m01, e01);
    assert_eq!(m12, e12);
    assert_eq!(m23, e23);

    // Signalling input between {0,1} and {1,2} must be refused
    let bad01 = [Rat::ONE, Rat::ZERO, Rat::ZERO, Rat::ZERO];
    assert_eq!(vorobev_path3_glue(&bad01, &e12, &e23), Err(PilotError::SignallingModel));
}

#[test]
fn test_caru10_rational_normalization_and_no_signalling() {
    let normalized = normalize_nat_weights(&[3, 2, 2, 3]).unwrap();
    let sum: Rat = normalized.iter().copied().try_fold(Rat::ZERO, Rat::add).unwrap();
    assert_eq!(sum, Rat::ONE);
    assert_eq!(normalized[0], Rat::new(3, 10).unwrap());
    assert_eq!(normalized[1], Rat::new(1, 5).unwrap());

    assert_eq!(normalize_nat_weights(&[]), Err(PilotError::EmptyWeights));
    assert_eq!(normalize_nat_weights(&[0, 0, 0]), Err(PilotError::ZeroTotalWeight));

    let caru = caru10_model();
    assert!(caru.is_no_signalling().unwrap());
    assert_eq!(caru_allowed_cells().len(), 22);
    assert_eq!(caru.get(BellCtx::A1B1, 0, 0), Rat::new(3, 10).unwrap());
    assert_eq!(caru.get(BellCtx::A2B2, 3, 0), Rat::new(2, 5).unwrap());
}

#[test]
fn test_caru10_strong_contextuality_and_exact_dual_lp_zero_ncf() {
    let caru = caru10_model();
    assert!(caru.global_support().is_empty());

    let cert = caru.zero_cost_dual_lp_certificate().unwrap();
    assert_eq!(cert.objective_dot_e, Rat::ZERO);
    assert!(cert.min_column_dot >= Rat::ONE);
}

#[test]
fn test_caru10_all_22_sections_silent_in_fz_and_fz2() {
    let caru = caru10_model();
    let cells = caru_allowed_cells();
    assert_eq!(cells.len(), 22);
    for &(c0, x0, y0) in &cells {
        let witness = caru_witness_for(c0, x0, y0)
            .unwrap_or_else(|| panic!("missing witness for ({c0:?}, {x0}, {y0})"));
        assert_eq!(caru.check_fz_family(c0, (x0, y0), &witness), Ok(()));
        assert_eq!(caru.check_fz2_family(c0, (x0, y0), &witness), Ok(()));
    }
}

#[test]
fn test_negative_control_caru_section4_literal_subscript_rejected() {
    let caru = caru10_model();
    let buggy = caru_literal_sec4_buggy_witness();
    assert_eq!(
        caru.check_fz_family(BellCtx::A1B1, (0, 0), &buggy),
        Err(PilotError::SupportViolation {
            ctx: BellCtx::A1B1,
            x: 1,
            y: 0,
            coeff: -1,
        })
    );
    let repaired = caru_witness_for(BellCtx::A1B1, 0, 0).unwrap();
    assert_eq!(caru.check_fz_family(BellCtx::A1B1, (0, 0), &repaired), Ok(()));
}

#[test]
fn test_mutations_break_strong_contextuality_and_no_signalling() {
    let caru = caru10_model();

    // Mutation 1: give positive weight to forbidden cell (A2B2, 0, 0), opening global assignment (0,0,0,0)
    let mut unlocked_tables = [
        vec![3u64,0,0,0, 0,2,0,0, 0,0,2,0, 0,0,0,3],
        vec![3u64,0,0,0, 1,1,0,0, 0,1,1,0, 0,0,1,2],
        vec![2u64,0,0,0, 1,1,0,0, 0,1,1,0, 0,0,1,3],
        vec![1u64,2,0,0, 0,0,2,0, 0,0,0,2, 4,0,0,0],
    ];
    let mutant_global = BellEmpiricalModel::from_nat_weights(
        4,
        [&unlocked_tables[0], &unlocked_tables[1], &unlocked_tables[2], &unlocked_tables[3]],
    )
    .unwrap();
    assert_eq!(mutant_global.global_support(), vec![[0, 0, 0, 0]]);
    assert_eq!(
        mutant_global.zero_cost_dual_lp_certificate(),
        Err(PilotError::DualCertificationFailed { uncovered_assignment: [0, 0, 0, 0] })
    );

    // Mutation 2: perturb A1B1 weight while keeping mass 10 breaks delta0 = 0
    unlocked_tables[0] = vec![4,0,0,0, 0,1,0,0, 0,0,2,0, 0,0,0,3];
    let mutant_sig = BellEmpiricalModel::from_nat_weights(
        4,
        [&unlocked_tables[0], &unlocked_tables[1], &unlocked_tables[2], &unlocked_tables[3]],
    )
    .unwrap();
    assert!(!caru.is_no_signalling().unwrap() || !mutant_sig.is_no_signalling().unwrap());
    assert!(!mutant_sig.is_no_signalling().unwrap());
}
