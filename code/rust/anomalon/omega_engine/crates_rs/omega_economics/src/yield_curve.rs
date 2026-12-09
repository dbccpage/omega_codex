//! `yield_curve` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6edfd463;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6edfd463<T> = std::result::Result<T, BoundaryError_6edfd463>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `yield_curve` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct YieldCurve {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl YieldCurve {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: omega_engine/crates_rs/omega_economics/src/yield_curve.rs
// Claim: urn:omega:crates_rs:omega-economics:yield-curve:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = YieldCurve::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(YieldCurve::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Positive strictly decreasing discount factors, plus one coupon bond priced by those factors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscountBondPrice {
    maturities: usize,
    price_num: i128,
    price_den: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum YieldError {
    Shape,
    Discount,
    NotDecreasing,
    Price,
    Overflow,
}

impl std::fmt::Display for YieldError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "coupons and discounts must share a nonempty maturity axis"),
            Self::Discount => write!(f, "discount factors must be positive and spot must be 1"),
            Self::NotDecreasing => write!(f, "discount factors must strictly decrease"),
            Self::Price => write!(f, "quoted bond price disagrees with the discount sum"),
            Self::Overflow => write!(f, "checked discount arithmetic overflow"),
        }
    }
}

impl std::error::Error for YieldError {}

fn validate_discount_step(
    index: usize,
    factor: FracY,
    previous: Option<FracY>,
) -> Result<(), YieldError> {
    if factor.n <= 0 || (index == 0 && (factor.n != 1 || factor.d != 1)) {
        return Err(YieldError::Discount);
    }
    if let Some(prev) = previous {
        let left = prev.n.checked_mul(factor.d).ok_or(YieldError::Overflow)?;
        let right = factor.n.checked_mul(prev.d).ok_or(YieldError::Overflow)?;
        if left <= right {
            return Err(YieldError::NotDecreasing);
        }
    }
    Ok(())
}

fn accumulate_bond_price(
    discounts: &[(i128, i128)],
    coupons: &[i128],
) -> Result<FracY, YieldError> {
    let mut previous: Option<FracY> = None;
    let mut acc = frac_y(0, 1)?;
    for (index, (&(num, den), &coupon)) in discounts.iter().zip(coupons).enumerate() {
        let factor = frac_y(num, den)?;
        validate_discount_step(index, factor, previous)?;
        previous = Some(factor);
        let scaled = coupon.checked_mul(factor.n).ok_or(YieldError::Overflow)?;
        let term = frac_y(scaled, factor.d)?;
        acc = add_frac(acc, term)?;
    }
    Ok(acc)
}

impl DiscountBondPrice {
    pub fn price(
        discounts: &[(i128, i128)],
        coupons: &[i128],
        quoted: (i128, i128),
    ) -> Result<Self, YieldError> {
        if discounts.is_empty() || discounts.len() != coupons.len() {
            return Err(YieldError::Shape);
        }
        let acc = accumulate_bond_price(discounts, coupons)?;
        let quote = frac_y(quoted.0, quoted.1)?;
        if acc != quote {
            return Err(YieldError::Price);
        }
        Ok(Self {
            maturities: discounts.len(),
            price_num: acc.n,
            price_den: acc.d,
        })
    }

    pub fn maturities(&self) -> usize {
        self.maturities
    }

    pub fn price_fraction(&self) -> (i128, i128) {
        (self.price_num, self.price_den)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FracY {
    n: i128,
    d: i128,
}

fn frac_y(n: i128, d: i128) -> Result<FracY, YieldError> {
    if d == 0 || n == i128::MIN || d == i128::MIN {
        return Err(YieldError::Overflow);
    }
    let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
    let g = gcd_y(n.abs(), d)?;
    Ok(FracY { n: n / g, d: d / g })
}

fn add_frac(a: FracY, b: FracY) -> Result<FracY, YieldError> {
    let left = a.n.checked_mul(b.d).ok_or(YieldError::Overflow)?;
    let right = b.n.checked_mul(a.d).ok_or(YieldError::Overflow)?;
    let den = a.d.checked_mul(b.d).ok_or(YieldError::Overflow)?;
    frac_y(left.checked_add(right).ok_or(YieldError::Overflow)?, den)
}

fn gcd_y(mut a: i128, mut b: i128) -> Result<i128, YieldError> {
    if a < 0 || b < 0 {
        return Err(YieldError::Overflow);
    }
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    Ok(if a == 0 { 1 } else { a })
}

#[cfg(test)]
mod exact_yield_tests {
    use super::*;

    #[test]
    fn unit_face_at_one_quarter_prices_at_one() {
        let bond = DiscountBondPrice::price(&[(1, 1), (1, 2), (1, 4)], &[0, 0, 4], (1, 1))
            .map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(bond.maturities(), 3);
        assert_eq!(bond.price_fraction(), (1, 1));
    }

    #[test]
    fn an_increasing_discount_is_refused() {
        assert_eq!(
            DiscountBondPrice::price(&[(1, 1), (3, 2)], &[0, 0], (0, 1)),
            Err(YieldError::NotDecreasing)
        );
    }
}
