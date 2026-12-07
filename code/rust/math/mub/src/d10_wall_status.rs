
use std::collections::BTreeMap;

use crate::native::float_check::d10_gtfoc_cross_validation::{
    d10_gtfoc_cross_validation_report, D10GtfocCrossValidationReport, MatchStatus,
};
use crate::native::float_check::d10_phase_a::{
    d10_pslq_bound_terms, polish_d10_critical_ray, replay_d10_phase_a, D10CriticalRaySummary,
    D10PslqBoundTerm, PslqOutcome, D10_PSLQ_TARGETS, D10_PSLQ_TOLERANCE_OFFSET,
    D10_RECORDED_460_RESIDUAL_REF,
};
use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum D10WallValueStatus {
    CriticalValueReproduced,
    CriticalValueMismatch,
    NotChecked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum D10StabilizerStatus {
    Z2AntiunitaryInvolution,
    TrivialStabilizerRefuted,
    CensusMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum D10ClosedFormStatus {
    OpenAfterZ2RealStructure,
    NoLowDegreePslqRelationFound,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum D10WallAuthorityStatus {
    EvidenceOnlyCriticalPoint,
    MissingGlobalWallCertificate,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10RecordedHighPrecisionEvidence {
    pub dps: usize,
    pub stationarity_residual: &'static str,
    pub wall_value_prefix: &'static str,
    pub noah_anchor_error: &'static str,
    pub pslq_status: D10ClosedFormStatus,
    pub scripts: Vec<&'static str>,
    pub scripts_in_repository: bool,
    pub agrees_with_f64_wall: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10WallStatusReport {
    pub target: &'static str,
    pub value_status: D10WallValueStatus,
    pub authority_status: D10WallAuthorityStatus,
    pub f64_certified_digits: usize,
    pub stabilizer_status: D10StabilizerStatus,
    pub single_qudit_clifford_elements: usize,
    pub nontrivial_unitary_fixers: usize,
    pub antiunitary_fixers: usize,
    pub antiunitary_involutions: usize,
    pub antiunitary_generator: &'static str,
    pub antiunitary_generator_transport: MatchStatus,
    pub real_fixed_locus_dimension: usize,
    pub recorded: D10RecordedHighPrecisionEvidence,
    pub corrected_claims: Vec<String>,
    pub discharged_obligations: Vec<String>,
    pub missing_obligations: Vec<String>,
    pub computed_by: &'static str,
    pub boundary: &'static str,
}

const RECORDED_WALL_VALUE_PREFIX: &str =
    "0.977554318518754902764547046932516478532498129172001960635014";
pub(crate) const HIGH_PRECISION_REPLAY_OBLIGATION: &str =
    "in-repository reproduction of the dps=460 critical value and the Noah 50-digit anchor";

pub fn current_d10_wall_status() -> D10WallStatusReport {
    d10_wall_status_from(d10_gtfoc_cross_validation_report())
}

fn build_corrected_claims(unitary: usize, antiunitary: usize, scanned: usize) -> Vec<String> {
    let mut corrected_claims = Vec::new();
    if unitary + antiunitary > 0 {
        corrected_claims.push(
            "the full numerical Cl(2) tensor Cl(5) census disagrees with the earlier trivial-stabilizer report"
                .to_string(),
        );
    }
    corrected_claims.push(format!(
        "the numerical d=10 ray scan found {antiunitary} antiunitary match(es) and {unitary} nontrivial unitary match(es) among {scanned} elements"
    ));
    corrected_claims.push(
        "the PSLQ results record finite-precision search outcomes"
            .to_string(),
    );
    corrected_claims.push(
        "the wall score is evaluated at an approximate ray; the global maximum remains open"
            .to_string(),
    );
    corrected_claims
}

fn push_obligation_branch(
    cond: bool,
    discharged: &mut Vec<String>,
    missing: &mut Vec<String>,
    ok_msg: String,
    err_msg: String,
) {
    if cond {
        discharged.push(ok_msg);
    } else {
        missing.push(err_msg);
    }
}

fn build_d10_obligations(
    validation: &D10GtfocCrossValidationReport,
    value_reproduced: bool,
    z2_structure: bool,
    agrees_with_f64_wall: bool,
) -> (Vec<String>, Vec<String>) {
    let comparison = &validation.wall_comparison;
    let scanned = validation.clifford_elements_scanned;
    let unitary = validation.unitary_fixers.computed;
    let antiunitary = validation.antiunitary_fixers.computed;
    let involutions = validation.z2_real_structure.computed;
    let transport = validation.named_antiunitary_transport.status;

    let mut discharged = Vec::new();
    let mut missing = Vec::new();
    push_obligation_branch(
        value_reproduced,
        &mut discharged,
        &mut missing,
        format!(
            "d=10 wall critical value reproduced by the f64 optimizer to {} digits",
            comparison.certified_digits
        ),
        "f64 reproduction of the d=10 wall critical value".to_string(),
    );
    discharged.push(format!(
        "full single-qudit Clifford census scanned {scanned} elements of Cl(2) tensor Cl(5)"
    ));
    push_obligation_branch(
        z2_structure,
        &mut discharged,
        &mut missing,
        "the numerical ray has one match to a K^2 = I involution and no nontrivial unitary match"
            .to_string(),
        format!(
            "Clifford census matching the Z/2 antiunitary structure (computed: {unitary} unitary, {antiunitary} antiunitary fixers, {involutions} involutions)"
        ),
    );
    push_obligation_branch(
        transport == MatchStatus::Match,
        &mut discharged,
        &mut missing,
        "antiunitary fixer transports to the named HXZ tensor V representative".to_string(),
        "transport of the antiunitary fixer to the named HXZ tensor V representative".to_string(),
    );
    push_obligation_branch(
        agrees_with_f64_wall,
        &mut discharged,
        &mut missing,
        format!(
            "recorded dps=460 wall prefix agrees with the f64 wall value within {:e}",
            comparison.tolerance
        ),
        "agreement between the recorded dps=460 wall prefix and the f64 wall value".to_string(),
    );
    for extra in [
        HIGH_PRECISION_REPLAY_OBLIGATION,
        "exact upper-bound certificate proving the d=10 critical value is the global wall",
        "closed-form derivation or exact elimination inside the Z/2 real fixed locus",
        "rigorous relation exclusion on certified exact target enclosures",
        "complete eleven-basis MUB(10) witness or proof-carrying no-go certificate",
    ] {
        missing.push(extra.to_string());
    }
    (discharged, missing)
}

pub fn d10_wall_status_from(validation: &D10GtfocCrossValidationReport) -> D10WallStatusReport {
    let comparison = &validation.wall_comparison;
    let value_reproduced = comparison.obstruction_matches && comparison.wall_matches;
    let scanned = validation.clifford_elements_scanned;
    let unitary = validation.unitary_fixers.computed;
    let antiunitary = validation.antiunitary_fixers.computed;
    let involutions = validation.z2_real_structure.computed;
    let z2_structure = unitary == 0 && antiunitary == 1 && involutions == 1;
    let transport = validation.named_antiunitary_transport.status;

    let recorded_wall: f64 = RECORDED_WALL_VALUE_PREFIX
        .parse()
        .expect("the recorded wall prefix is a decimal literal");
    let agrees_with_f64_wall =
        (recorded_wall - validation.wall_value).abs() <= comparison.tolerance;

    let corrected_claims = build_corrected_claims(unitary, antiunitary, scanned);
    let (discharged_obligations, missing_obligations) = build_d10_obligations(
        validation,
        value_reproduced,
        z2_structure,
        agrees_with_f64_wall,
    );

    D10WallStatusReport {
        target: "d=10 canonical triple fourth-vector wall",
        value_status: if value_reproduced {
            D10WallValueStatus::CriticalValueReproduced
        } else {
            D10WallValueStatus::CriticalValueMismatch
        },
        authority_status: if value_reproduced {
            D10WallAuthorityStatus::EvidenceOnlyCriticalPoint
        } else {
            D10WallAuthorityStatus::MissingGlobalWallCertificate
        },
        f64_certified_digits: if value_reproduced {
            comparison.certified_digits
        } else {
            0
        },
        stabilizer_status: if z2_structure {
            D10StabilizerStatus::Z2AntiunitaryInvolution
        } else {
            D10StabilizerStatus::CensusMismatch
        },
        single_qudit_clifford_elements: scanned,
        nontrivial_unitary_fixers: unitary,
        antiunitary_fixers: antiunitary,
        antiunitary_involutions: involutions,
        antiunitary_generator: "K = conjugation after (HXZ tensor V), K^2 = I",
        antiunitary_generator_transport: transport,
        real_fixed_locus_dimension: validation.real_fixed_locus_dim,
        recorded: D10RecordedHighPrecisionEvidence {
            dps: 460,
            stationarity_residual: "4.6721e-462",
            wall_value_prefix: RECORDED_WALL_VALUE_PREFIX,
            noah_anchor_error: "1.9606e-51",
            pslq_status: D10ClosedFormStatus::OpenAfterZ2RealStructure,
            scripts: vec![
                "crates/mub/mub_d10_wall/d10_phase_a.py",
                "crates/mub/mub_d10_wall/d10_full_clifford_census.py",
                "crates/mub/mub_d10_wall/d10_census_verify.py",
                "crates/mub/mub_d10_wall/d10_symmetry_characterize.py",
            ],
            scripts_in_repository: false,
            agrees_with_f64_wall,
        },
        corrected_claims,
        discharged_obligations,
        missing_obligations,
        computed_by: "omega_mub::native::float_check::d10_gtfoc_cross_validation::run_d10_gtfoc_cross_validation",
        boundary: "This is a corrected d=10 canonical-triple wall evidence report. It does not authorize a MUB(10) existence or nonexistence theorem.",
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum D10PslqSearchStatus {
    NotRun,
    NoCandidateFound,
    CandidateFound,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10PslqConsolidation {
    pub targets: Vec<&'static str>,
    pub searches_per_target: usize,
    pub total_bounded_searches: usize,
    pub tolerance_exponent_offset: u32,
    pub bound_terms: Vec<D10PslqBoundTerm>,
    pub status: D10PslqSearchStatus,
    pub live_executed: bool,
    pub candidates_found: usize,
    pub certified_exclusions: usize,
    pub outcomes_by_status: BTreeMap<String, usize>,
    pub scope_note: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10StabilizerConsolidation {
    pub single_qudit_clifford_elements: usize,
    pub nontrivial_unitary_fixers: usize,
    pub antiunitary_fixers: usize,
    pub antiunitary_involutions: usize,
    pub trivial_stabilizer_claim_refuted: bool,
    pub antiunitary_generator: &'static str,
    pub antiunitary_generator_transport: MatchStatus,
    pub real_fixed_locus_dimension: usize,
    pub stabilizer_status: D10StabilizerStatus,
    pub lean_companion_module: &'static str,
    pub scope_note: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10ConsolidatedSummary {
    pub authority_effect: &'static str,
    pub target: &'static str,
    pub global_optimum_status: &'static str,
    pub holds_on_terms: Vec<&'static str>,
    pub critical_ray: D10CriticalRaySummary,
    /// Compatibility key for the configured PSLQ searches and their results.
    pub pslq_exclusions: D10PslqConsolidation,
    pub clifford_stabilizer: D10StabilizerConsolidation,
    pub missing_obligations: Vec<String>,
}

/// Consolidate the live `dps`-digit approximate projective Newton ray, explicit 77-search
/// PSLQ degree/height bound terms (optionally executing all 77 live PSLQ searches when
/// `run_pslq` is true), and the full 72,000-element `Cl(2) tensor Cl(5)` stabilizer census.
pub fn consolidate_d10_summary(
    dps: u32,
    run_pslq: bool,
) -> Result<D10ConsolidatedSummary, &'static str> {
    let (critical_ray, polished_ray_census, live_executed, candidates_found, outcomes_by_status) =
        if run_pslq {
            let replay = replay_d10_phase_a(dps)?;
            let mut outcomes_by_status: BTreeMap<String, usize> = BTreeMap::new();
            let mut candidates_found = 0usize;
            for family_map in replay.searches.values() {
                for outcome in family_map.values() {
                    let key = match outcome {
                        PslqOutcome::Candidate { .. } => {
                            candidates_found += 1;
                            "candidate"
                        }
                        PslqOutcome::CoefficientLimit => "coefficient_limit",
                        PslqOutcome::IterationLimit => "iteration_limit",
                        PslqOutcome::PrecisionExhausted => "precision_exhausted",
                    };
                    *outcomes_by_status.entry(key.to_string()).or_insert(0) += 1;
                }
            }
            let summary = D10CriticalRaySummary {
                working_decimal_digits: replay.working_decimal_digits,
                newton_steps: replay.newton_steps,
                wall: replay.wall,
                multiplier: replay.multiplier,
                schmidt_plus: replay.schmidt_plus,
                schmidt_minus: replay.schmidt_minus,
                schmidt_determinant: replay.schmidt_determinant,
                schmidt_discriminant: replay.schmidt_discriminant,
                stationarity_residual: replay.stationarity_residual,
                stationarity_bound_satisfied: true,
                agrees_with_archived_precision: replay.agrees_with_archived_precision,
                recorded_460_digit_residual_reference: D10_RECORDED_460_RESIDUAL_REF,
            };
            (
                summary,
                replay.polished_ray_census,
                true,
                candidates_found,
                outcomes_by_status,
            )
        } else {
            let (summary, census) = polish_d10_critical_ray(dps)?;
            (summary, census, false, 0, BTreeMap::new())
        };

    let bound_terms = d10_pslq_bound_terms();
    let searches_per_target = bound_terms.len();
    let targets = D10_PSLQ_TARGETS.to_vec();
    let total_bounded_searches = targets.len() * searches_per_target;
    let status = match (live_executed, candidates_found) {
        (false, _) => D10PslqSearchStatus::NotRun,
        (true, 0) => D10PslqSearchStatus::NoCandidateFound,
        (true, _) => D10PslqSearchStatus::CandidateFound,
    };

    let mut missing_obligations = polished_ray_census.missing_obligations.clone();
    if dps >= 460 && critical_ray.agrees_with_archived_precision {
        missing_obligations.retain(|item| item != HIGH_PRECISION_REPLAY_OBLIGATION);
    }

    Ok(D10ConsolidatedSummary {
        authority_effect: "None",
        target: polished_ray_census.target,
        global_optimum_status: "OPEN",
        holds_on_terms: vec![
            "fixed-precision BinaryPrecision projective Newton on the 30 exact product columns of build_d10_product_three_mubs()",
            "stationarity residual < 10^(-dps) measures the approximate ray; exact stationarity in a named neighborhood and global optimality over CP^9 remain open",
            "77 configured PSLQ searches use rounded targets, declared degree and radical-basis limits, coefficient caps, and a 100000-iteration limit",
            "72000-element Cl(2) tensor Cl(5) scan uses fixer alignment tolerance 1e-9 on the approximate ray",
        ],
        critical_ray,
        pslq_exclusions: D10PslqConsolidation {
            targets,
            searches_per_target,
            total_bounded_searches,
            tolerance_exponent_offset: D10_PSLQ_TOLERANCE_OFFSET,
            bound_terms,
            status,
            live_executed,
            candidates_found,
            certified_exclusions: 0,
            outcomes_by_status,
            scope_note: "Candidates are checked at working precision. Certified exclusion would require exact target enclosures and a rigorous nonzero bound for every allowed coefficient vector.",
        },
        clifford_stabilizer: D10StabilizerConsolidation {
            single_qudit_clifford_elements: polished_ray_census.single_qudit_clifford_elements,
            nontrivial_unitary_fixers: polished_ray_census.nontrivial_unitary_fixers,
            antiunitary_fixers: polished_ray_census.antiunitary_fixers,
            antiunitary_involutions: polished_ray_census.antiunitary_involutions,
            trivial_stabilizer_claim_refuted: polished_ray_census.nontrivial_unitary_fixers
                + polished_ray_census.antiunitary_fixers
                > 0,
            antiunitary_generator: polished_ray_census.antiunitary_generator,
            antiunitary_generator_transport: polished_ray_census.antiunitary_generator_transport,
            real_fixed_locus_dimension: polished_ray_census.real_fixed_locus_dimension,
            stabilizer_status: polished_ray_census.stabilizer_status,
            lean_companion_module: "MUB.DimensionTenStabilizer",
            scope_note: "The fixer counts describe the numerical scan. Lean proves the involution and fixed-locus dimension for the specified operator.",
        },
        missing_obligations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn validation() -> D10GtfocCrossValidationReport {
        d10_gtfoc_cross_validation_report().clone()
    }

    #[test]
    fn d10_wall_status_is_derived_from_the_computed_census() {
        let validation = validation();
        let report = d10_wall_status_from(&validation);

        assert_eq!(
            report.single_qudit_clifford_elements,
            validation.clifford_elements_scanned
        );
        assert_eq!(
            report.nontrivial_unitary_fixers,
            validation.unitary_fixers.computed
        );
        assert_eq!(
            report.antiunitary_fixers,
            validation.antiunitary_fixers.computed
        );
        assert_eq!(
            report.real_fixed_locus_dimension,
            validation.real_fixed_locus_dim
        );

        assert_eq!(report.single_qudit_clifford_elements, 24 * 3000);
        assert_eq!(report.nontrivial_unitary_fixers, 0);
        assert_eq!(report.antiunitary_fixers, 1);
        assert_eq!(report.antiunitary_involutions, 1);
        assert_eq!(report.real_fixed_locus_dimension, 10);
        assert_eq!(
            report.stabilizer_status,
            D10StabilizerStatus::Z2AntiunitaryInvolution
        );
        assert_eq!(
            report.value_status,
            D10WallValueStatus::CriticalValueReproduced
        );
        assert_eq!(
            report.authority_status,
            D10WallAuthorityStatus::EvidenceOnlyCriticalPoint
        );
        assert!(report
            .corrected_claims
            .iter()
            .any(|claim| claim.contains("disagrees with the earlier trivial-stabilizer report")));
        assert!(report
            .missing_obligations
            .iter()
            .any(|obligation| obligation.contains("complete eleven-basis MUB(10)")));
    }

    #[test]
    fn recorded_high_precision_evidence_is_never_discharged() {
        let report = current_d10_wall_status();

        assert!(!report.recorded.scripts_in_repository);
        assert!(report.recorded.agrees_with_f64_wall);
        assert!(report
            .discharged_obligations
            .iter()
            .all(|obligation| !obligation.contains("reproduced at dps=460")));
        assert!(report
            .missing_obligations
            .iter()
            .any(|obligation| obligation.contains("in-repository reproduction of the dps=460")));
    }

    #[test]
    fn census_mismatch_is_reported_not_masked() {
        let mut validation = validation();
        validation.unitary_fixers.computed = 1;
        let report = d10_wall_status_from(&validation);

        assert_eq!(report.stabilizer_status, D10StabilizerStatus::CensusMismatch);
        assert_eq!(report.nontrivial_unitary_fixers, 1);
        assert!(report
            .missing_obligations
            .iter()
            .any(|obligation| obligation.contains("Z/2 antiunitary structure")));
        assert!(report
            .discharged_obligations
            .iter()
            .all(|obligation| !obligation.contains("K^2 = I involution")));
    }

    #[test]
    fn wall_mismatch_downgrades_value_and_authority() {
        let mut validation = validation();
        validation.wall_comparison.wall_matches = false;
        let report = d10_wall_status_from(&validation);

        assert_eq!(report.value_status, D10WallValueStatus::CriticalValueMismatch);
        assert_eq!(
            report.authority_status,
            D10WallAuthorityStatus::MissingGlobalWallCertificate
        );
        assert_eq!(report.f64_certified_digits, 0);
    }

    #[test]
    fn recorded_prefix_disagreement_is_detected() {
        let mut validation = validation();
        validation.wall_value += 1e-6;
        let report = d10_wall_status_from(&validation);

        assert!(!report.recorded.agrees_with_f64_wall);
        assert!(report
            .missing_obligations
            .iter()
            .any(|obligation| obligation.contains("recorded dps=460 wall prefix")));
    }

    #[test]
    fn consolidated_d10_summary_replays_460_digit_ray_and_clifford_stabilizer() {
        let summary = consolidate_d10_summary(460, false).expect("460-digit d=10 summary");
        assert_eq!(summary.authority_effect, "None");
        assert_eq!(summary.global_optimum_status, "OPEN");
        assert_eq!(summary.critical_ray.working_decimal_digits, 460);
        assert!(summary.critical_ray.stationarity_bound_satisfied);
        assert!(summary.critical_ray.agrees_with_archived_precision);
        assert_eq!(summary.pslq_exclusions.targets.len(), 7);
        assert_eq!(summary.pslq_exclusions.searches_per_target, 11);
        assert_eq!(summary.pslq_exclusions.total_bounded_searches, 77);
        assert_eq!(summary.pslq_exclusions.bound_terms.len(), 11);
        assert!(!summary.pslq_exclusions.live_executed);
        assert_eq!(summary.pslq_exclusions.status, D10PslqSearchStatus::NotRun);
        assert_eq!(summary.pslq_exclusions.certified_exclusions, 0);
        assert!(summary.pslq_exclusions.outcomes_by_status.is_empty());
        assert_eq!(summary.clifford_stabilizer.single_qudit_clifford_elements, 72_000);
        assert_eq!(summary.clifford_stabilizer.nontrivial_unitary_fixers, 0);
        assert_eq!(summary.clifford_stabilizer.antiunitary_fixers, 1);
        assert_eq!(summary.clifford_stabilizer.antiunitary_involutions, 1);
        assert!(summary.clifford_stabilizer.trivial_stabilizer_claim_refuted);
        assert_eq!(summary.clifford_stabilizer.real_fixed_locus_dimension, 10);
        assert_eq!(
            summary.clifford_stabilizer.stabilizer_status,
            D10StabilizerStatus::Z2AntiunitaryInvolution
        );
        assert_eq!(
            summary.clifford_stabilizer.lean_companion_module,
            "MUB.DimensionTenStabilizer"
        );
        assert!(summary
            .missing_obligations
            .iter()
            .any(|m| m.contains("exact upper-bound certificate")));
    }

    #[test]
    fn consolidated_d10_summary_executes_all_77_bounded_pslq_searches_at_80_digits() {
        let summary = consolidate_d10_summary(80, true).expect("80-digit live PSLQ summary");
        assert_eq!(summary.authority_effect, "None");
        assert_eq!(summary.global_optimum_status, "OPEN");
        assert!(summary.critical_ray.agrees_with_archived_precision);
        assert!(summary.pslq_exclusions.live_executed);
        assert_eq!(summary.pslq_exclusions.total_bounded_searches, 77);
        let executed_total: usize = summary.pslq_exclusions.outcomes_by_status.values().sum();
        assert_eq!(executed_total, 77);
        let expected_status = if summary.pslq_exclusions.candidates_found == 0 {
            D10PslqSearchStatus::NoCandidateFound
        } else {
            D10PslqSearchStatus::CandidateFound
        };
        assert_eq!(summary.pslq_exclusions.status, expected_status);
        assert_eq!(summary.pslq_exclusions.certified_exclusions, 0);
    }

    #[test]
    fn consolidated_d10_summary_rejects_out_of_range_precision() {
        const EXPECTED_ERR: &str =
            "Phase A working precision must be between 60 and 1000 decimal digits";
        assert_eq!(consolidate_d10_summary(10, false), Err(EXPECTED_ERR));
        assert_eq!(consolidate_d10_summary(59, false), Err(EXPECTED_ERR));
        assert_eq!(consolidate_d10_summary(1001, false), Err(EXPECTED_ERR));
    }
}
