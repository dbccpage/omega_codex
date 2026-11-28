//! Declared admission domains for exact rational inputs.
//!
//! Canonical `p/q` text is exact, but a canonical-text check alone admits a
//! long decimal such as `0.33333333333333333333`, written
//! `33333333333333333333/100000000000000000000`, and the exact binary
//! expansion of an f64, such as `6004799503160661/18014398509481984`.
//!
//! Every rational input field therefore declares the denominators it admits,
//! like a SQL CHECK constraint on an input column, and anything outside is
//! refused by name; nothing is rounded or repaired.
//!
//! What this is, and what it is not:
//! - It is an input admission policy on the shape of a denominator. A
//!   denominator whose only prime factors are 2 and 5 and which is at least
//!   `10^7` is refused as *float-shaped*, unless the field allows it. No
//!   field allows it today.
//! - It is not evidence of provenance. The same rational can come from exact
//!   arithmetic, an f64 or a measured decimal, so no predicate on `p/q` can
//!   say how a value was produced: `1/2^24` is refused whether or not a float
//!   made it, and `1/3` is admitted whether or not a rounded conversion made
//!   it. Provenance needs evidence from a trusted producer.
//! - It is applied only where a value enters from outside (the context seam
//!   and the WDP host actions), never to an exact result. The domain is not
//!   closed under addition or scaling: `1/50331648` and `1/25165824` are each
//!   admitted, and their exact sum `1/16777216` is not. Exact results keep
//!   only the canonical-text contract of `Price::exact`.
//!
//! The declared domains are listed in [`DOMAINS`], which a test pins, so
//! widening one is a visible, reviewed change. AuthorityEffect: None.

use num_bigint::BigUint;
use num_traits::{One, Zero};

/// The smallest denominator that is refused as float-shaped: `10^7`. `2^24`
/// (an f32 mantissa) and every f64 binary expansion lie above it, and so does
/// any decimal with seven or more places.
pub const FLOAT_SHAPED_MIN_DENOMINATOR: u64 = 10_000_000;

/// The denominators one field accepts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DenominatorDomain {
    /// The field this domain governs, named in every refusal.
    pub field: &'static str,
    /// The largest denominator accepted.
    pub max_denominator: MaxDenominator,
    /// Whether a float-shaped denominator is accepted. False everywhere today.
    pub float_shaped_allowed: bool,
}

/// The size cap on a field's denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MaxDenominator {
    /// Integers only: the denominator must be 1.
    One,
    /// At most this many bits, the same cap the field's solver applies.
    Bits(u64),
}

impl std::fmt::Display for MaxDenominator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::One => f.write_str("1"),
            Self::Bits(b) => write!(f, "{b} bits"),
        }
    }
}

/// Why a rational was refused by its field's domain.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DomainError {
    #[error(
        "{field}: denominator {denominator} has only the prime factors 2 and 5 and is at least \
         10^7 (float-shaped); this input field does not admit it"
    )]
    FloatShaped {
        field: &'static str,
        denominator: String,
    },
    #[error("{field}: denominator {denominator} exceeds the declared maximum {max}")]
    OutOfDomain {
        field: &'static str,
        denominator: String,
        max: MaxDenominator,
    },
    #[error("{field}: the denominator is 0")]
    ZeroDenominator { field: &'static str },
    #[error("{field}: {text:?} is not canonical reduced p or p/q text")]
    NotCanonical { field: &'static str, text: String },
}

/// The largest text [`DenominatorDomain::check_text`] reads, the same cap
/// `Price::exact` applies.
pub const MAX_RATIONAL_TEXT: usize = 4096;

fn canonical_natural(text: &str) -> bool {
    text == "0"
        || (!text.is_empty() && !text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit()))
}

/// The numerator and denominator of canonical rational text: `p`, or `p/q`
/// with `p > 0`, `q > 1` and `gcd(p, q) = 1`, no sign, point or exponent.
/// `None` for anything else, including a zero denominator.
pub fn canonical_parts(text: &str) -> Option<(BigUint, BigUint)> {
    if text.len() > MAX_RATIONAL_TEXT {
        return None;
    }
    match text.split_once('/') {
        None if canonical_natural(text) => Some((text.parse().ok()?, BigUint::one())),
        Some((n, d))
            if canonical_natural(n) && canonical_natural(d) && n != "0" && d != "0" && d != "1" =>
        {
            let (n, d): (BigUint, BigUint) = (n.parse().ok()?, d.parse().ok()?);
            let normalized = num_rational::BigRational::new(n.clone().into(), d.clone().into());
            (normalized.numer().magnitude() == &n && normalized.denom().magnitude() == &d)
                .then_some((n, d))
        }
        _ => None,
    }
}

/// Instrument costs and other supplied price scales (`PriceUnit::InstrumentCost`).
/// The size cap is the pilot solver's existing 256-bit price cap; the new
/// constraint is the float-shape refusal.
pub const INSTRUMENT_COST: DenominatorDomain = DenominatorDomain {
    field: "instrument_cost",
    max_denominator: MaxDenominator::Bits(256),
    float_shaped_allowed: false,
};

/// Money in integer micro-USD: no fraction of a micro-dollar.
pub const MICROUSD: DenominatorDomain = DenominatorDomain {
    field: "microusd",
    max_denominator: MaxDenominator::One,
    float_shaped_allowed: false,
};

/// Declared work units: whole units only.
pub const WORK_UNITS: DenominatorDomain = DenominatorDomain {
    field: "work_units",
    max_denominator: MaxDenominator::One,
    float_shaped_allowed: false,
};

/// Every declared domain. Adding or widening one changes this list.
pub const DOMAINS: [DenominatorDomain; 3] = [INSTRUMENT_COST, MICROUSD, WORK_UNITS];

/// True when `denominator >= 10^7` and its only prime factors are 2 and 5.
pub fn float_shaped(denominator: &BigUint) -> bool {
    if *denominator < BigUint::from(FLOAT_SHAPED_MIN_DENOMINATOR) {
        return false;
    }
    let mut d = denominator.clone();
    for p in [2u8, 5u8] {
        let p = BigUint::from(p);
        while (&d % &p).is_zero() {
            d /= &p;
        }
    }
    d.is_one()
}

impl DenominatorDomain {
    /// Check one input denominator against this domain: zero first, then the
    /// size cap, and only a denominator within the cap is factored.
    pub fn check(&self, denominator: &BigUint) -> Result<(), DomainError> {
        if denominator.is_zero() {
            return Err(DomainError::ZeroDenominator { field: self.field });
        }
        let within = match self.max_denominator {
            MaxDenominator::One => denominator.is_one(),
            MaxDenominator::Bits(bits) => denominator.bits() <= bits,
        };
        if !within {
            return Err(DomainError::OutOfDomain {
                field: self.field,
                denominator: denominator.to_string(),
                max: self.max_denominator,
            });
        }
        if !self.float_shaped_allowed && float_shaped(denominator) {
            return Err(DomainError::FloatShaped {
                field: self.field,
                denominator: denominator.to_string(),
            });
        }
        Ok(())
    }

    /// Admit canonical `p` or `p/q` input text. Malformed or non-canonical
    /// text, including a zero denominator, is refused here, not left to the
    /// caller.
    pub fn check_text(&self, value: &str) -> Result<(), DomainError> {
        let (_, denominator) = canonical_parts(value).ok_or_else(|| DomainError::NotCanonical {
            field: self.field,
            text: value.chars().take(64).collect(),
        })?;
        self.check(&denominator)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn den(text: &str) -> BigUint {
        text.parse().unwrap()
    }

    #[test]
    fn float_shape_is_only_twos_and_fives_from_ten_to_the_seven() {
        assert!(float_shaped(&den("10000000")));
        assert!(float_shaped(&den("16777216"))); // 2^24
        assert!(float_shaped(&den("18014398509481984"))); // 2^54
        assert!(float_shaped(&den("100000000000000000000"))); // 10^20
        assert!(!float_shaped(&den("9999999")));
        assert!(!float_shaped(&den("1048576"))); // 2^20, below 10^7
        assert!(!float_shaped(&den("30000000"))); // has a factor 3
    }

    #[test]
    fn zero_malformed_and_oversized_denominators_are_refused_first() {
        assert_eq!(
            INSTRUMENT_COST.check(&den("0")),
            Err(DomainError::ZeroDenominator {
                field: "instrument_cost"
            })
        );
        for bad in [
            "1/0", "0/5", "2/4", "1/1", "01/3", "-1/3", "1.5", "1e3", "1/", "/3", "",
        ] {
            assert!(
                matches!(
                    INSTRUMENT_COST.check_text(bad),
                    Err(DomainError::NotCanonical { .. })
                ),
                "{bad}"
            );
        }
        // 2^300 is over the 256-bit cap: refused by size, before any factoring.
        let big = BigUint::one() << 300usize;
        assert!(matches!(
            INSTRUMENT_COST.check(&big),
            Err(DomainError::OutOfDomain { .. })
        ));
        assert!(INSTRUMENT_COST.check_text("7/3").is_ok());
        assert!(INSTRUMENT_COST.check_text("4").is_ok());
    }

    #[test]
    fn the_admission_domain_is_not_closed_under_addition() {
        use num_bigint::BigInt;
        use num_rational::BigRational;
        let r = |t: &str| {
            let (n, d) = canonical_parts(t).unwrap();
            BigRational::new(BigInt::from(n), BigInt::from(d))
        };
        // Two admitted inputs (each denominator carries a factor 3) ...
        assert!(INSTRUMENT_COST.check_text("1/50331648").is_ok());
        assert!(INSTRUMENT_COST.check_text("1/25165824").is_ok());
        // ... whose exact sum is 1/2^24, which the input policy refuses.
        let sum = r("1/50331648") + r("1/25165824");
        assert_eq!(sum, r("1/16777216"));
        assert!(matches!(
            INSTRUMENT_COST.check_text("1/16777216"),
            Err(DomainError::FloatShaped { .. })
        ));
        // Scaling an admitted input does the same: 3 * 1/50331648 = 1/16777216.
        assert_eq!(
            BigRational::from_integer(BigInt::from(3)) * r("1/50331648"),
            sum
        );
    }
}

#[cfg(test)]
mod rational_normalization_ownership {
    use super::*;

    #[test]
    fn canonical_text_keeps_original_parts_and_refuses_unreduced_pairs() {
        for (text, n, d) in [("0", 0u8, 1u8), ("17", 17, 1), ("7/3", 7, 3), ("3/7", 3, 7)] {
            assert_eq!(
                canonical_parts(text),
                Some((BigUint::from(n), BigUint::from(d)))
            );
        }
        for bad in [
            "2/4", "3/3", "0/7", "1/1", "1/0", "-1/3", "1/-3", "01/3", "1/03", "1/3/5", " 1/3",
            "1.5", "1e3", "１/3",
        ] {
            assert_eq!(canonical_parts(bad), None, "{bad}");
        }
        let huge = BigUint::one() << 300usize;
        assert_eq!(
            canonical_parts(&format!("{}/{}", &huge * 3u8, &huge * 7u8)),
            None
        );
        let numerator = &huge + 1u8;
        let text = format!("{numerator}/{huge}");
        assert_eq!(canonical_parts(&text), Some((numerator, huge)));
    }

    #[test]
    fn byte_cap_and_input_domain_refusal_order_stay_distinct() {
        assert!(canonical_parts(&"9".repeat(MAX_RATIONAL_TEXT)).is_some());
        assert_eq!(canonical_parts(&"9".repeat(MAX_RATIONAL_TEXT + 1)), None);
        assert!(matches!(
            INSTRUMENT_COST.check_text("2/4"),
            Err(DomainError::NotCanonical { .. })
        ));
        assert!(matches!(
            INSTRUMENT_COST.check_text("1/16777216"),
            Err(DomainError::FloatShaped { .. })
        ));
        let text = format!("1/{}", BigUint::one() << 300usize);
        assert!(matches!(
            INSTRUMENT_COST.check_text(&text),
            Err(DomainError::OutOfDomain { .. })
        ));
    }
}
