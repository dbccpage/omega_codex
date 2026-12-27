//! Finite inquiry fixtures. Callers supply the comparison criteria, reports,
//! bridge candidates and question grammar used by these examples.

pub mod adaptive_queries;
pub mod archived_lean;
pub mod archived_born_support;
pub mod assertion_audit;
pub mod binary_cycle_feasibility;
pub mod blind_source;
pub mod bounded_loss;
pub mod certified_guarded_transition_planner;
pub mod checked_archive;
pub mod cochain_exactness;
pub mod constraint_triangle;
pub mod context_graph_boundary;
pub mod deficiency_lp;
pub mod economics_benchmark;
pub mod epistemic_witnesses;
pub mod fiber_minimax;
pub mod finite_decisions;
pub mod finite_support_gluing;
pub mod guarded_updates;
pub mod institution;
pub mod institutional_correction;
pub mod institutional_dark_age;
pub mod intervention_planning;
pub mod joint_report_stopping;
pub mod latency_endpoints;
pub mod longitudinal;
pub mod memory_updates;
pub mod minimum_rsi;
pub mod odd_cycle_repair;
pub mod one_click_gluing;
pub mod papers_009_011;
pub mod prefix_budget;
pub(crate) mod process_clock;
pub mod proof_obligations;
pub mod py;
pub mod ranking_campaign;
pub mod ranking_tasks;
pub mod ranking_trial;
pub mod ranking_worker;
pub mod rational_chsh_gluing;
pub(crate) mod recorded_random;
pub mod report_fibers;
pub mod report_grounded_ranking;
pub mod shared_report_ranking;
pub mod situated_inquiry;
pub mod whole_fiber;
pub mod identity_across_presentations;
pub mod witness_independence;

use std::collections::{hash_map::Entry, HashMap, HashSet};
use std::fmt;
use std::hash::Hash;

pub use num_bigint::BigInt;
use num_bigint::Sign;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Accepted,
    Rejected,
    Unresolved,
    NoComparison,
    Insufficient,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Accepted => "accepted_under_criterion",
            Self::Rejected => "rejected_under_criterion",
            Self::Unresolved => "unresolved",
            Self::NoComparison => "no_admitted_comparison",
            Self::Insufficient => "insufficient_evidence",
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct Evaluation {
    pub evaluator: String,
    pub criterion: String,
    pub scope: String,
    pub verdict: Verdict,
    pub stop_reason: &'static str,
    pub source_roots: Vec<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InquiryError {
    InvalidComparison,
    NegativeTolerance,
    OutsideOldGrammar,
}

impl fmt::Display for InquiryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidComparison => "Nonnegative tolerance, evaluator and scope are required",
            Self::NegativeTolerance => "Negative tolerance",
            Self::OutsideOldGrammar => "Question outside the admitted old grammar",
        })
    }
}

impl std::error::Error for InquiryError {}

fn within_tolerance(left: &BigInt, right: &BigInt, tolerance: &BigInt) -> bool {
    (left - right).magnitude() <= tolerance.magnitude()
}

/// One-step integer discrepancy under a caller-supplied criterion.
pub fn compare(
    left: Option<&BigInt>,
    right: Option<&BigInt>,
    tolerance: &BigInt,
    evaluator: &str,
    scope: &str,
    source_roots: Vec<String>,
    bridge_admitted: bool,
) -> Result<Evaluation, InquiryError> {
    if tolerance.sign() == Sign::Minus || evaluator.is_empty() || scope.is_empty() {
        return Err(InquiryError::InvalidComparison);
    }

    let verdict = match (bridge_admitted, left, right) {
        (false, _, _) => Verdict::NoComparison,
        (true, Some(left), Some(right)) if within_tolerance(left, right, tolerance) => {
            Verdict::Accepted
        }
        (true, Some(_), Some(_)) => Verdict::Rejected,
        (true, _, _) => Verdict::Insufficient,
    };
    Ok(Evaluation {
        evaluator: evaluator.into(),
        criterion: format!("absolute_gap <= {tolerance}"),
        scope: scope.into(),
        verdict,
        stop_reason: "comparison_returned",
        source_roots,
    })
}

pub fn budget_stop(evaluator: &str, scope: &str) -> Evaluation {
    Evaluation {
        evaluator: evaluator.into(),
        criterion: "not_completed".into(),
        scope: scope.into(),
        verdict: Verdict::Unresolved,
        stop_reason: "budget_exhausted",
        source_roots: Vec::new(),
    }
}

/// The caller supplies validity for this mandate fixture.
#[derive(Debug, Eq, PartialEq)]
pub struct MandateFixture {
    pub scope: String,
    pub actions: HashSet<String>,
    pub valid: bool,
}

pub fn authorized(result: &Evaluation, action: &str, mandate: Option<&MandateFixture>) -> bool {
    result.verdict == Verdict::Accepted
        && mandate.is_some_and(|mandate| {
            mandate.valid && mandate.scope == result.scope && mandate.actions.contains(action)
        })
}

/// Build a partial table on observed labels. A collision has no decoder.
pub fn decoder<R: Eq + Hash, A: PartialEq>(
    pairs: impl IntoIterator<Item = (R, A)>,
) -> Option<HashMap<R, A>> {
    let mut table = HashMap::new();
    for (report, answer) in pairs {
        match table.entry(report) {
            Entry::Vacant(entry) => {
                entry.insert(answer);
            }
            Entry::Occupied(entry) if entry.get() != &answer => return None,
            Entry::Occupied(mut entry) => {
                entry.insert(answer);
            }
        }
    }
    Some(table)
}

/// Filter the two supplied Boolean bijections by aligned probes.
/// Each table's entries are the images of `false` and `true`, respectively.
pub fn compatible_bridges(observations: &[(bool, bool)]) -> Vec<[bool; 2]> {
    [[false, true], [true, false]]
        .into_iter()
        .filter(|table| {
            observations
                .iter()
                .all(|&(x, y)| table[usize::from(x)] == y)
        })
        .collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Question {
    Const(bool),
    First,
    Second,
    Neg(Box<Question>),
    Both(Box<Question>, Box<Question>),
}

pub fn eval_old(question: &Question, record: (bool, bool)) -> Result<bool, InquiryError> {
    match question {
        Question::Const(value) => Ok(*value),
        Question::First => Ok(record.0),
        Question::Second => Err(InquiryError::OutsideOldGrammar),
        Question::Neg(inner) => Ok(!eval_old(inner, record)?),
        Question::Both(left, right) => {
            // Check both operands even if the left operand is false.
            let left = eval_old(left, record)?;
            let right = eval_old(right, record)?;
            Ok(left && right)
        }
    }
}

/// The supplied expansion adds the second atom as a standalone question.
pub fn eval_expanded(question: &Question, record: (bool, bool)) -> Result<bool, InquiryError> {
    match question {
        Question::Second => Ok(record.1),
        other => eval_old(other, record),
    }
}

pub fn calibration(
    pairs: &[(BigInt, BigInt)],
    tolerance: &BigInt,
) -> Result<Verdict, InquiryError> {
    if tolerance.sign() == Sign::Minus {
        return Err(InquiryError::NegativeTolerance);
    }
    if pairs.is_empty() {
        return Ok(Verdict::Insufficient);
    }
    if pairs.iter().all(|(a, b)| within_tolerance(a, b, tolerance)) {
        Ok(Verdict::Accepted)
    } else {
        Ok(Verdict::Rejected)
    }
}

/// Exhaust the 16 masks of field presence for the terminalization condition.
pub fn terminal_contract_holds(mut decide: impl FnMut([bool; 4]) -> bool) -> bool {
    (0..16).all(|bits| {
        let mask = std::array::from_fn(|index| bits & (1 << (3 - index)) != 0);
        !decide(mask) || mask.into_iter().all(|present| present)
    })
}
