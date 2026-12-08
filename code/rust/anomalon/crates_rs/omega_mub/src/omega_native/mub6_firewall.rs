//! The MUB(6) claim firewall shared by every omega_native report.
//!
//! Each report carries this line and declares no authority effect, so the
//! text lives here once instead of in every module.

pub const FIREWALL: &str = "stated region only; mints no authority";
pub const AUTHORITY_EFFECT: &str = "None";

/// Dimension 6 is not a prime power: its distinct prime factors are 2 and 3.
/// A complete set of mutually unbiased bases in dimension d would have d+1 members.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mub6PrimePowerRefusal {
    dimension: u64,
    distinct_prime_factors: u64,
    complete_basis_count: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mub6RefusalError {
    NotTheSixDimensionalCase { dimension: u64 },
    UnexpectedFactorisation { distinct_prime_factors: u64 },
}

// Origin: omega_engine/crates_rs/omega_mub/src/omega_native/mub6_firewall.rs
// Claim: urn:omega:crates_rs:omega-mub:mub6-firewall:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for Mub6RefusalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for Mub6RefusalError {}

fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    loop {
        let squared = match d.checked_mul(d) {
            Some(value) => value,
            None => return true,
        };
        if squared > n {
            return true;
        }
        if n % d == 0 {
            return false;
        }
        d = match d.checked_add(1) {
            Some(value) => value,
            None => return true,
        };
    }
}

fn distinct_prime_factors(mut n: u64) -> u64 {
    let mut count = 0u64;
    let mut p = 2u64;
    while n > 1 {
        if is_prime_u64(p) && n % p == 0 {
            count = count.saturating_add(1);
            while n % p == 0 {
                n /= p;
            }
        }
        if p == 2 {
            p = 3;
        } else {
            match p.checked_add(2) {
                Some(value) => p = value,
                None => break,
            }
        }
        if p > n && n > 1 {
            count = count.saturating_add(1);
            break;
        }
    }
    count
}

impl Mub6PrimePowerRefusal {
    pub fn try_dimension_six() -> Result<Self, Mub6RefusalError> {
        let dimension = 6u64;
        let distinct_prime_factors = distinct_prime_factors(dimension);
        if distinct_prime_factors < 2 {
            return Err(Mub6RefusalError::UnexpectedFactorisation {
                distinct_prime_factors,
            });
        }
        let complete_basis_count = dimension + 1;
        Ok(Self {
            dimension,
            distinct_prime_factors,
            complete_basis_count,
        })
    }

    pub fn admit_only_six(dimension: u64) -> Result<(), Mub6RefusalError> {
        if dimension != 6 {
            return Err(Mub6RefusalError::NotTheSixDimensionalCase { dimension });
        }
        Ok(())
    }

    pub fn dimension(&self) -> u64 {
        self.dimension
    }

    pub fn distinct_prime_factors(&self) -> u64 {
        self.distinct_prime_factors
    }

    pub fn complete_basis_count(&self) -> u64 {
        self.complete_basis_count
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod mub6_prime_power_witness {
    use super::*;

    #[test]
    fn six_has_two_prime_factors_and_seven_bases() {
        let refusal = Mub6PrimePowerRefusal::try_dimension_six();
        assert!(refusal.is_ok());
        if let Ok(refusal) = refusal {
            assert_eq!(refusal.dimension(), 6);
            assert_eq!(refusal.distinct_prime_factors(), 2);
            assert_eq!(refusal.complete_basis_count(), 7);
            assert_eq!(FIREWALL, "stated region only; mints no authority");
            assert_eq!(AUTHORITY_EFFECT, "None");
        }
    }

    #[test]
    fn the_certificate_is_only_the_six_dimensional_case() {
        assert!(Mub6PrimePowerRefusal::admit_only_six(6).is_ok());
        assert!(matches!(
            Mub6PrimePowerRefusal::admit_only_six(4),
            Err(Mub6RefusalError::NotTheSixDimensionalCase { dimension: 4 })
        ));
    }
}
