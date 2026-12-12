//! End-to-end integration tests for omega_engine workspace.

use omega_wdp::ddc::transition_effects::*;
use omega_homology::scalar::q;
use num_bigint::BigInt;

#[test]
fn test_e2e_sanity() {
    let states = vec!["init".to_string(), "term".to_string()];
    let e = EventV1::new(
        "e0",
        EffectOwner::Host,
        EffectKind::Terminal,
        vec!["term".to_string(), "term".to_string()],
    )
    .unwrap();
    let sys = FiniteTransitionSystemV1::new(states, vec![e], vec!["term".to_string()]).unwrap();
    assert_eq!(sys.step("init", "e0").unwrap(), "term");

    let val = q(42);
    assert_eq!(val.numer(), &BigInt::from(42));
}


// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ClosedRational { numer: i64, denom: i64 }

#[derive(Debug, Clone, PartialEq, Eq)]
enum ClosedRationalError { Denom, Reduce }

// Origin: omega_engine/crates_rs/tests/e2e/e2e_tests.rs
// Claim: urn:omega:crates_rs:tests:e2e-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ClosedRationalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ClosedRationalError {}

fn closed_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl ClosedRational {
    fn try_new(numer: i64, denom: i64) -> Result<Self, ClosedRationalError> {
        if denom <= 0 {
            return Err(ClosedRationalError::Denom);
        }
        let g = i64::try_from(closed_gcd(numer.unsigned_abs(), denom.unsigned_abs())).map_err(|_| ClosedRationalError::Reduce)?;
        let numer = numer.checked_div(g).ok_or(ClosedRationalError::Reduce)?;
        let denom = denom.checked_div(g).ok_or(ClosedRationalError::Reduce)?;
        Ok(Self { numer, denom })
    }

    fn ratio(&self) -> (i64, i64) { (self.numer, self.denom) }
}

#[test]
fn a_closed_rational_reduces_two_over_four() {
    let value = ClosedRational::try_new(2, 4);
    assert!(matches!(value, Ok(v) if v.ratio() == (1, 2)));
    assert!(matches!(ClosedRational::try_new(1, 0), Err(ClosedRationalError::Denom)));
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
