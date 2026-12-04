//! Numerical routines translated from the RH laboratory's Python reference.

pub mod schoenfeld;

pub mod dirichlet;

pub mod grh_contract;

use std::fmt;

/// Failure to select a panel count on the requested grid.
#[derive(Debug, PartialEq, Eq)]
pub enum PanelSearchError<'a> {
    InvalidBounds,
    EmptyGrid,
    Exhausted {
        label: &'a str,
        lower: u64,
        upper: u64,
        step: u64,
        last_checked: u64,
    },
}

impl fmt::Display for PanelSearchError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidBounds => write!(f, "positive nonempty panel interval and positive step required"),
            Self::EmptyGrid => write!(f, "declared interval contains no admissible panel count"),
            Self::Exhausted { label, lower, upper, step, last_checked } => write!(
                f, "{label}: EXHAUSTED within [{lower}, {upper}] step={step}; no feasible upper bracket at last_checked={last_checked}"
            ),
        }
    }
}

impl std::error::Error for PanelSearchError<'_> {}

/// Find the least feasible multiple of `step` in the inclusive interval.
///
/// `feasible` must be deterministic and monotone from false to true on that
/// grid. Like the Python reference, check the last grid point before searching
/// and recheck the selected point before returning. Bounds and counts fit in u64.
pub fn first_feasible_panel<'a>(
    lower: u64,
    upper: u64,
    step: u64,
    label: &'a str,
    mut feasible: impl FnMut(u64) -> bool,
) -> Result<u64, PanelSearchError<'a>> {
    if lower == 0 || upper < lower || step == 0 {
        return Err(PanelSearchError::InvalidBounds);
    }
    let mut lo = lower.div_ceil(step);
    let mut hi = upper / step;
    if lo > hi {
        return Err(PanelSearchError::EmptyGrid);
    }

    let exhausted = |last_checked| PanelSearchError::Exhausted {
        label,
        lower,
        upper,
        step,
        last_checked,
    };
    let last = hi * step;
    if !feasible(last) {
        return Err(exhausted(last));
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if feasible(mid * step) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let selected = lo * step;
    if !feasible(selected) {
        return Err(exhausted(selected));
    }
    Ok(selected)
}

/// Evaluate the centered cubic B-spline B₃, supported on [-2, 2].
pub fn cubic_bspline_centered(u: f64) -> f64 {
    let a = u.abs();
    if a >= 2.0 {
        return 0.0;
    }
    if a <= 1.0 {
        return (2.0 / 3.0) - a * a + 0.5 * a * a * a;
    }
    let t = 2.0 - a;
    (t * t * t) / 6.0
}
