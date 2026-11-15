//! C06-C10 source correspondence through DER-208.
//! Checked i64 admission precedes the unchanged canonical history kernels.
//! Lean statements use unbounded Int; refusal here is a runtime domain limit.
use super::prefix_endpoint as canonical;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HistoryError {
    ArithmeticOverflow,
    StepCountOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistorySummary {
    pub signed: Vec<i64>,
    pub unsigned: Vec<i64>,
    pub sum: i64,
    pub displacement: i64,
    pub local: bool,
    pub endpoint: bool,
    pub prefix: bool,
    /// Zero-based state index, including baseline (unlike the streaming monitor).
    pub first_violation: Option<usize>,
}

pub fn summarize(
    h: &[i64],
    step_bound: i64,
    total_bound: i64,
) -> Result<HistorySummary, HistoryError> {
    use HistoryError::ArithmeticOverflow as Overflow;
    let mut sum = 0i64;
    for w in h.windows(2) {
        let delta = w[1].checked_sub(w[0]).ok_or(Overflow)?;
        delta.checked_abs().ok_or(Overflow)?;
        sum = sum.checked_add(delta).ok_or(Overflow)?;
    }
    if let Some(&start) = h.first() {
        for &x in h {
            x.checked_sub(start)
                .and_then(i64::checked_abs)
                .ok_or(Overflow)?;
        }
    }
    let displacement = if let Some(&start) = h.first() {
        canonical::endpoint(h).checked_sub(start).ok_or(Overflow)?
    } else {
        0
    };
    Ok(HistorySummary {
        signed: canonical::signed_report(h),
        unsigned: canonical::unsigned_report(h),
        sum,
        displacement,
        local: canonical::steps_bounded(step_bound, h),
        endpoint: canonical::endpoint_bounded(total_bound, h),
        prefix: canonical::prefix_bounded(total_bound, h),
        first_violation: h.iter().position(|&x| (x - h[0]).abs() > total_bound),
    })
}

/// Source-compatible post-step monitor: construction never checks the baseline.
/// For a nonempty state history, agreement with the full prefix predicate needs
/// a nonnegative budget. Once raised, the alert remains latched on extensions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrefixMonitor {
    bound: i64,
    cumulative: i64,
    steps: usize,
    first_alert: Option<usize>,
}

impl PrefixMonitor {
    pub fn new(bound: i64) -> Self {
        Self {
            bound,
            cumulative: 0,
            steps: 0,
            first_alert: None,
        }
    }
    /// Arithmetic refusal is atomic: no state is changed.
    pub fn step(&mut self, delta: i64) -> Result<bool, HistoryError> {
        let next = self
            .cumulative
            .checked_add(delta)
            .ok_or(HistoryError::ArithmeticOverflow)?;
        let magnitude = next.checked_abs().ok_or(HistoryError::ArithmeticOverflow)?;
        let steps = self
            .steps
            .checked_add(1)
            .ok_or(HistoryError::StepCountOverflow)?;
        self.cumulative = next;
        self.steps = steps;
        if self.first_alert.is_none() && magnitude > self.bound {
            self.first_alert = Some(steps);
        }
        Ok(self.first_alert.is_some())
    }
    pub fn cumulative(&self) -> i64 {
        self.cumulative
    }
    pub fn steps(&self) -> usize {
        self.steps
    }
    pub fn first_alert(&self) -> Option<usize> {
        self.first_alert
    }
}
