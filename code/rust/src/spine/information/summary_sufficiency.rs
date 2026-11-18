//! Summary sufficiency, answer preservation, and insufficient-summary refusal (`DER-13002`, Milestone 10.3).
//!
//! Mirrors `lean4/Reasoning/SummarySufficiency.lean`:
//! - a summary map `sigma : Raw -> Sum` is sufficient for `q : Raw -> Ans` iff `q` is constant on
//!   every fibre of `sigma` (`sigma(x) == sigma(y) => q(x) == q(y)`);
//! - when sufficient, a unique quotient evaluator `q_hat` on `Im(sigma)` satisfies `q_hat(sigma(x)) == q(x)`;
//! - when a fibre collision `sigma(x) == sigma(y)` with `q(x) != q(y)` exists, no summary-only
//!   evaluator agrees with `q` on both `x` and `y`, and `evaluate_from_summary` returns
//!   `Err(SummaryRefusal::InsufficientSummary { witness_left, witness_right })`.
//! Exact integer types only; zero floating point.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SummaryRefusal {
    /// Two raw logs collapse to the same summary while demanding distinct answers.
    InsufficientSummary {
        witness_left: usize,
        witness_right: usize,
    },
    /// Summary value does not arise from any raw state in the finite domain.
    UnknownSummary,
}

impl SummaryRefusal {
    pub fn code(self) -> &'static str {
        match self {
            SummaryRefusal::InsufficientSummary { .. } => "SUMMARY_INSUFFICIENT_FOR_QUERY",
            SummaryRefusal::UnknownSummary => "SUMMARY_OUTSIDE_DOMAIN",
        }
    }
}

/// Checks whether `sigma` is sufficient for `query` across `0..n_raw`.
/// Returns `Ok(())` when `sigma(x) == sigma(y) => query(x) == query(y)`, or the lexicographically
/// first collision witness `Err(InsufficientSummary { witness_left, witness_right })`.
pub fn check_sufficiency<S, Q, Sum, Ans>(
    n_raw: usize,
    sigma: S,
    query: Q,
) -> Result<(), SummaryRefusal>
where
    S: Fn(usize) -> Sum,
    Q: Fn(usize) -> Ans,
    Sum: Eq,
    Ans: Eq,
{
    for x in 0..n_raw {
        for y in (x + 1)..n_raw {
            if sigma(x) == sigma(y) && query(x) != query(y) {
                return Err(SummaryRefusal::InsufficientSummary {
                    witness_left: x,
                    witness_right: y,
                });
            }
        }
    }
    Ok(())
}

/// Evaluates `query` through summary `s_val` ONLY after verifying `check_sufficiency` over `0..n_raw`.
/// Never fabricates a single answer when the summary loses query-relevant distinction.
pub fn evaluate_from_summary<S, Q, Sum, Ans>(
    n_raw: usize,
    sigma: S,
    query: Q,
    s_val: &Sum,
) -> Result<Ans, SummaryRefusal>
where
    S: Fn(usize) -> Sum,
    Q: Fn(usize) -> Ans,
    Sum: Eq,
    Ans: Eq,
{
    check_sufficiency(n_raw, &sigma, &query)?;
    for x in 0..n_raw {
        if &sigma(x) == s_val {
            return Ok(query(x));
        }
    }
    Err(SummaryRefusal::UnknownSummary)
}
