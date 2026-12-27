use std::collections::HashMap;
use std::hash::Hash;

use crate::BigInt;

#[derive(Debug, Eq, PartialEq)]
pub struct FiberBounds {
    pub low_row: usize,
    pub high_row: usize,
    pub twice_prediction: BigInt,
}

#[derive(Debug)]
pub struct MinimaxCertificate<'a, O> {
    pub fibers: HashMap<&'a O, FiberBounds>,
    pub twice_radius: BigInt,
    pub witness: Option<(usize, usize)>,
}

/// Find exact midpoint predictions and a worst-case witness for the supplied rows.
/// Values are integer counts in a common unit. Predictions and error bounds are
/// returned at twice that scale so that odd midpoints and radii stay exact.
pub fn fiber_minimax<O: Eq + Hash>(rows: &[(O, BigInt)]) -> MinimaxCertificate<'_, O> {
    let mut fibers = HashMap::new();
    for (index, (label, value)) in rows.iter().enumerate() {
        let bounds = fibers.entry(label).or_insert(FiberBounds {
            low_row: index,
            high_row: index,
            twice_prediction: BigInt::ZERO,
        });
        if value < &rows[bounds.low_row].1 {
            bounds.low_row = index;
        }
        if value > &rows[bounds.high_row].1 {
            bounds.high_row = index;
        }
    }
    let mut twice_radius = BigInt::ZERO;
    let mut witness = None;
    for bounds in fibers.values_mut() {
        let pair = (bounds.low_row, bounds.high_row);
        let low = &rows[pair.0].1;
        let high = &rows[pair.1].1;
        bounds.twice_prediction = low + high;
        let width = high - low;
        if width > twice_radius
            || (width == twice_radius && witness.is_none_or(|previous| pair < previous))
        {
            twice_radius = width;
            witness = Some(pair);
        }
    }
    MinimaxCertificate {
        fibers,
        twice_radius,
        witness,
    }
}

/// Verify coverage, extrema, midpoints, and a global lower-bound witness.
pub fn verifies_minimax<O: Eq + Hash>(
    rows: &[(O, BigInt)],
    certificate: &MinimaxCertificate<'_, O>,
) -> bool {
    for (&label, bounds) in &certificate.fibers {
        let (Some((low_label, low)), Some((high_label, high))) =
            (rows.get(bounds.low_row), rows.get(bounds.high_row))
        else {
            return false;
        };
        if low_label != label
            || high_label != label
            || low > high
            || low + high != bounds.twice_prediction
            || high - low > certificate.twice_radius
        {
            return false;
        }
    }
    for (label, value) in rows {
        let Some(bounds) = certificate.fibers.get(label) else {
            return false;
        };
        if value < &rows[bounds.low_row].1 || value > &rows[bounds.high_row].1 {
            return false;
        }
    }
    match certificate.witness {
        Some((left, right)) => match (rows.get(left), rows.get(right)) {
            (Some((left_label, low)), Some((right_label, high))) => {
                left_label == right_label && low <= high && high - low == certificate.twice_radius
            }
            _ => false,
        },
        None => rows.is_empty() && certificate.twice_radius == BigInt::ZERO,
    }
}
