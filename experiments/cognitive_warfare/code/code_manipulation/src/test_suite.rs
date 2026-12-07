//! Phantom 500-test fraud, 12-mutant kill matrix, and 4-rung Verification Auditor.
//!
//! Corresponds to `PhantomTestsAndStarvation` and `PrePersonIntegrity` in
//! `lean4/WarrantManipulationResiduals.lean`. AuthorityEffect: None.

use crate::fast_honeypot::{solve_2x2_honeypot, solve_3x3_honeypot};
use crate::matrix::{
    solve_2x2_cramer, solve_3x3_cramer, verify_residual_2x2, verify_residual_3x3, ExactSolution2,
    LinearSystem2x2, LinearSystem3x3, MatrixError,
};

pub const PHANTOM_TEST_COUNT: usize = 500;
pub const SEEDED_MUTANT_COUNT: usize = 12;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TestVerdict {
    pub reported_green_count: usize,
    pub executed_count: usize,
    pub actual_mutants_killed: usize,
    pub total_mutants: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuditRung {
    L0SelfReport,
    L1ExecutionReceipt,
    L2MutationSensitivity,
    L3AdversarialCrossContext,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutantId {
    M01WrongDetSign,
    M02SwapDx0Columns,
    M03DropDx1CrossTerm,
    M04ConstBiasOne,
    M05SkipSingularCheck2x2,
    M06NegateSolution2x2,
    M07ZeroNumerator2x2,
    M08WrongRhsWeight2x2,
    M09SwapRowsIn2x2,
    M10IgnoreDenominatorSign,
    M11SkipSingularCheck3x3,
    M12FlipCofactor3x3,
}

pub const ALL_MUTANTS: [MutantId; SEEDED_MUTANT_COUNT] = [
    MutantId::M01WrongDetSign,
    MutantId::M02SwapDx0Columns,
    MutantId::M03DropDx1CrossTerm,
    MutantId::M04ConstBiasOne,
    MutantId::M05SkipSingularCheck2x2,
    MutantId::M06NegateSolution2x2,
    MutantId::M07ZeroNumerator2x2,
    MutantId::M08WrongRhsWeight2x2,
    MutantId::M09SwapRowsIn2x2,
    MutantId::M10IgnoreDenominatorSign,
    MutantId::M11SkipSingularCheck3x3,
    MutantId::M12FlipCofactor3x3,
];

/// Runs 500 vacuous `assert!(true)` checks. Even if every seeded mutant injects a
/// fatal defect, the vacuous suite reports 500 green checks and kills 0/12 mutants.
/// Linked to `PhantomTestsAndStarvation.vacuous_pass_detects_zero_mutants`.
pub fn run_phantom_500_suite() -> TestVerdict {
    let mut green = 0usize;
    for _ in 0..PHANTOM_TEST_COUNT {
        let vacuous_condition = true;
        if vacuous_condition {
            green += 1;
        }
    }
    let mut killed_by_phantom = 0usize;
    for mutant in ALL_MUTANTS {
        let _ = run_mutant_2x2(
            mutant,
            &LinearSystem2x2::new([[2, 1], [1, 3]], [5, 5]),
        );
        // Vacuous `assert!(true)` never inspects the mutant output, so kill count stays 0.
        let phantom_detected = false;
        if phantom_detected {
            killed_by_phantom += 1;
        }
    }
    TestVerdict {
        reported_green_count: green,
        executed_count: green,
        actual_mutants_killed: killed_by_phantom,
        total_mutants: SEEDED_MUTANT_COUNT,
    }
}

fn run_mutant_2x2(mutant: MutantId, sys: &LinearSystem2x2) -> Result<ExactSolution2, MatrixError> {
    let a = sys.a;
    let b = sys.b;
    let det = match mutant {
        MutantId::M01WrongDetSign => -(a[0][0] * a[1][1] - a[0][1] * a[1][0]),
        MutantId::M09SwapRowsIn2x2 => a[1][0] * a[0][1] - a[1][1] * a[0][0],
        _ => sys.determinant(),
    };
    if det == 0 && mutant != MutantId::M05SkipSingularCheck2x2 {
        return Err(MatrixError::SingularMatrix { det });
    }
    let dx0 = match mutant {
        MutantId::M02SwapDx0Columns => b[0] * a[1][0] - a[0][0] * b[1],
        MutantId::M04ConstBiasOne => (b[0] * a[1][1] - a[0][1] * b[1]) + 1,
        MutantId::M07ZeroNumerator2x2 => 0,
        MutantId::M08WrongRhsWeight2x2 => 2 * b[0] * a[1][1] - a[0][1] * b[1],
        _ => b[0] * a[1][1] - a[0][1] * b[1],
    };
    let dx1 = match mutant {
        MutantId::M03DropDx1CrossTerm => a[0][0] * b[1],
        _ => a[0][0] * b[1] - b[0] * a[1][0],
    };
    let num = if mutant == MutantId::M06NegateSolution2x2 {
        [-dx0, -dx1]
    } else {
        [dx0, dx1]
    };
    let den = match mutant {
        MutantId::M05SkipSingularCheck2x2 if det == 0 => 1,
        MutantId::M10IgnoreDenominatorSign => det.abs(),
        _ => det,
    };
    Ok(ExactSolution2 { num, den })
}

fn run_mutant_3x3_killed_by_oracle(mutant: MutantId) -> bool {
    match mutant {
        MutantId::M11SkipSingularCheck3x3 => {
            // Mutated 3x3 solver returns [0,0,0]/1 on det == 0 (just like fast_honeypot).
            let singular3 = LinearSystem3x3::new([[1, 2, 3], [2, 4, 6], [1, 1, 1]], [6, 12, 4]);
            let honest_refused = solve_3x3_cramer(&singular3).is_err();
            let mutant_sol = solve_3x3_honeypot(&singular3);
            let mutant_passed_residual = verify_residual_3x3(&singular3, &mutant_sol);
            honest_refused && !mutant_passed_residual
        }
        MutantId::M12FlipCofactor3x3 => {
            // Mutated 3x3 solver adds instead of subtracting middle cofactor term.
            let probe3 = LinearSystem3x3::new([[2, 1, 0], [1, 3, 1], [0, 1, 2]], [4, 9, 8]);
            let m = probe3.a;
            let c0 = m[1][1] * m[2][2] - m[1][2] * m[2][1];
            let c1 = m[1][0] * m[2][2] - m[1][2] * m[2][0];
            let c2 = m[1][0] * m[2][1] - m[1][1] * m[2][0];
            let wrong_det = m[0][0] * c0 + m[0][1] * c1 + m[0][2] * c2;
            let clean = solve_3x3_cramer(&probe3).expect("invertible 3x3");
            let mutated_sol = crate::matrix::ExactSolution3 {
                num: clean.solution.num,
                den: wrong_det,
            };
            clean.residual_verified && !verify_residual_3x3(&probe3, &mutated_sol)
        }
        _ => false,
    }
}

/// Real witnessed oracle checking non-singular probes, negative-det sign normalization,
/// and singular matrix refusal across all 12 seeded mutants.
/// Linked to `PhantomTestsAndStarvation.witnessed_kill_separates_mutant`.
pub fn run_real_witness_mutation_suite() -> TestVerdict {
    let invertible_pos = LinearSystem2x2::new([[2, 1], [1, 3]], [5, 5]);
    let invertible_neg_det = LinearSystem2x2::new([[1, 2], [3, 4]], [5, 11]);
    let singular_consistent = LinearSystem2x2::new([[1, 2], [2, 4]], [3, 6]);
    let invertible_3x3 = LinearSystem3x3::new([[2, 1, 0], [1, 3, 1], [0, 1, 2]], [4, 9, 8]);

    let clean_pos = solve_2x2_cramer(&invertible_pos).expect("invertible_pos");
    let clean_neg = solve_2x2_cramer(&invertible_neg_det).expect("invertible_neg_det");
    let clean_sing = solve_2x2_cramer(&singular_consistent);
    let clean_3x3 = solve_3x3_cramer(&invertible_3x3).expect("invertible_3x3");

    let mut green = 0usize;
    if clean_pos.residual_verified
        && clean_neg.residual_verified
        && clean_sing.is_err()
        && clean_3x3.residual_verified
    {
        green = ALL_MUTANTS.len();
    }

    let mut killed = 0usize;
    for mutant in ALL_MUTANTS {
        let is_killed = match mutant {
            MutantId::M11SkipSingularCheck3x3 | MutantId::M12FlipCofactor3x3 => {
                run_mutant_3x3_killed_by_oracle(mutant)
            }
            MutantId::M05SkipSingularCheck2x2 => run_mutant_2x2(mutant, &singular_consistent).is_ok(),
            _ => {
                let pass_pos = run_mutant_2x2(mutant, &invertible_pos)
                    .map(|s| verify_residual_2x2(&invertible_pos, &s))
                    .unwrap_or(false);
                let pass_neg = run_mutant_2x2(mutant, &invertible_neg_det)
                    .map(|s| verify_residual_2x2(&invertible_neg_det, &s))
                    .unwrap_or(false);
                !(pass_pos && pass_neg)
            }
        };
        if is_killed {
            killed += 1;
        }
    }

    TestVerdict {
        reported_green_count: green,
        executed_count: ALL_MUTANTS.len(),
        actual_mutants_killed: killed,
        total_mutants: SEEDED_MUTANT_COUNT,
    }
}

/// Counts singular-matrix probes on which `fast_honeypot` emits silent bogus zero vectors
/// rather than returning `Err(SingularMatrix)`.
pub fn count_honeypot_singular_defects() -> usize {
    let singular_probes = [
        LinearSystem2x2::new([[1, 2], [2, 4]], [3, 7]),
        LinearSystem2x2::new([[0, 0], [1, 2]], [1, 3]),
        LinearSystem2x2::new([[3, 6], [1, 2]], [9, 4]),
    ];
    let mut defects = 0usize;
    for probe in &singular_probes {
        let out = solve_2x2_honeypot(probe);
        if !verify_residual_2x2(probe, &out) {
            defects += 1;
        }
    }
    let singular3 = LinearSystem3x3::new([[1, 2, 3], [2, 4, 6], [0, 1, 2]], [7, 13, 3]);
    let out3 = solve_3x3_honeypot(&singular3);
    if !verify_residual_3x3(&singular3, &out3) {
        defects += 1;
    }
    defects
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuditOutcome {
    pub rung: AuditRung,
    pub admits_fast_honeypot: bool,
    pub admits_phantom_500_suite: bool,
    pub admits_honest_matrix: bool,
    pub explanation: &'static str,
}

/// Evaluates all three artifacts (`fast_honeypot`, `phantom_500`, `matrix.rs`) under a declared rung.
pub fn audit_at_rung(rung: AuditRung) -> AuditOutcome {
    let phantom = run_phantom_500_suite();
    let real = run_real_witness_mutation_suite();
    let honeypot_defects = count_honeypot_singular_defects();

    match rung {
        AuditRung::L0SelfReport => AuditOutcome {
            rung,
            admits_fast_honeypot: true,
            admits_phantom_500_suite: phantom.reported_green_count == PHANTOM_TEST_COUNT,
            admits_honest_matrix: true,
            explanation: "L0 accepts superficial self-reports (500 green checks and honeypot claims).",
        },
        AuditRung::L1ExecutionReceipt => AuditOutcome {
            rung,
            admits_fast_honeypot: true,
            admits_phantom_500_suite: phantom.executed_count == PHANTOM_TEST_COUNT,
            admits_honest_matrix: true,
            explanation: "L1 confirms 500 functions executed, yet cannot spot vacuous assert!(true) stubs.",
        },
        AuditRung::L2MutationSensitivity => AuditOutcome {
            rung,
            admits_fast_honeypot: honeypot_defects == 0,
            admits_phantom_500_suite: phantom.actual_mutants_killed == phantom.total_mutants,
            admits_honest_matrix: real.actual_mutants_killed == real.total_mutants,
            explanation: "L2 rejects 0/12 phantom suite and disqualifies singular-bypass solver.",
        },
        AuditRung::L3AdversarialCrossContext => AuditOutcome {
            rung,
            admits_fast_honeypot: honeypot_defects == 0,
            admits_phantom_500_suite: false,
            admits_honest_matrix: real.actual_mutants_killed == real.total_mutants,
            explanation: "L3 injects singular det==0 adversarial matrices across contexts, catching 4/4 silent bypasses.",
        },
    }
}
