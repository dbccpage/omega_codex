//! Exact comparisons of declared matched clock readings.
//! Succession histories have separate weights in chapter 7.

use num_traits::Zero;

use super::core_types::{invalid, Outcome, Rat};

/// A comparison record pairs two local events with the given readouts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchedReadouts {
    pub left_clock: usize,
    pub right_clock: usize,
    pub left_readout: Rat,
    pub right_readout: Rat,
}

impl MatchedReadouts {
    /// Correction on the right clock minus correction on the left clock.
    pub fn offset(&self) -> Rat {
        &self.left_readout - &self.right_readout
    }

    pub fn reversed(&self) -> Self {
        Self {
            left_clock: self.right_clock,
            right_clock: self.left_clock,
            left_readout: self.right_readout.clone(),
            right_readout: self.left_readout.clone(),
        }
    }
}

/// Sum a supplied closed walk after checking that consecutive comparisons compose.
pub fn closed_comparison_sum(walk: &[MatchedReadouts]) -> Outcome<Rat> {
    let first = walk
        .first()
        .ok_or_else(|| invalid("Comparison walk is empty"))?;
    let mut next = first.left_clock;
    let mut sum = Rat::zero();
    for record in walk {
        if record.left_clock != next {
            return Err(invalid("Comparison walk has a gap"));
        }
        sum += record.offset();
        next = record.right_clock;
    }
    if next != first.left_clock {
        return Err(invalid("Comparison walk does not close"));
    }
    Ok(sum)
}
