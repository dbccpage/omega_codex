//! Exact tolerance implied by a supplied two-copy agreement lower bound.
//! Three equiprobable settings, six outcomes per setting, independent copies.

use num_rational::BigRational;
use num_traits::{One, Zero};

/// Largest collision rate compatible with all reported entries being within
/// `radius` of 1/6, given an additive per-probability calibration error.
///
/// Each true entry then differs by at most radius + calibration. Expanding
/// the three normalized rows around 1/6 gives C <= 1/6 + 6*(radius+calibration)^2.
pub fn flatness_ceiling(
    radius: &BigRational,
    calibration: &BigRational,
) -> Result<BigRational, &'static str> {
    if radius < &BigRational::zero() || calibration < &BigRational::zero() {
        return Err("radius and calibration must be nonnegative");
    }
    let six = BigRational::from_integer(6.into());
    let total = radius + calibration;
    Ok(BigRational::one() / &six + six * &total * total)
}

/// A strictly positive gap excludes the specified tolerance. A nonpositive
/// gap leaves the test inconclusive. The caller supplies the mathematical floor.
pub fn separation_gap(
    floor_lower_bound: &BigRational,
    radius: &BigRational,
    calibration: &BigRational,
) -> Result<BigRational, &'static str> {
    if floor_lower_bound < &BigRational::zero() || floor_lower_bound > &BigRational::one() {
        return Err("the supplied probability lower bound must lie in [0,1]");
    }
    Ok(floor_lower_bound - flatness_ceiling(radius, calibration)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weakest_floor_excludes_the_calibrated_tolerance() {
        let floor = BigRational::new(6_671_528_671_451_i64.into(), 39_062_500_000_000_i64.into());
        let radius = BigRational::new(1.into(), 40.into());
        let error = BigRational::new(1.into(), 1000.into());
        let ceiling = flatness_ceiling(&radius, &error).unwrap();
        assert_eq!(ceiling, BigRational::new(64021.into(), 375000.into()));
        assert_eq!(
            separation_gap(&floor, &radius, &error).unwrap(),
            BigRational::new(8_023_514_353_i64.into(), 117_187_500_000_000_i64.into())
        );
        assert!(separation_gap(&ceiling, &radius, &error).unwrap().is_zero());
        assert!(separation_gap(&floor, &radius, &-error).is_err());
    }
}
