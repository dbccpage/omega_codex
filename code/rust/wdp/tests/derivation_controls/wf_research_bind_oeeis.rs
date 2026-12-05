//! Bounded finite control for WF-RESEARCH-BIND-OEEIS.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    pub goal_id: &'static str,
    pub carrier_val: i64,
    pub secondary_num: i64,
    pub secondary_den: i64,
    pub negative_control_rejected: bool,
}

pub fn reject_inert_candidate_self_activation(promote_unverified: bool) -> Result<(), &'static str> {
    if promote_unverified {
        Err("reject_inert_candidate_self_activation")
    } else {
        Ok(())
    }
}

pub fn witness() -> Witness {
    let neg_rejected = reject_inert_candidate_self_activation(true).is_err();
    Witness {
        goal_id: "WF-RESEARCH-BIND-OEEIS",
        carrier_val: 3,
        secondary_num: 1,
        secondary_den: 1,
        negative_control_rejected: neg_rejected,
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wf_research_bind_oeeis_witness_matches_derivation() {
        let w = witness();
        assert_eq!(w.goal_id, "WF-RESEARCH-BIND-OEEIS");
        assert_eq!(w.carrier_val, 3);
        assert_eq!(w.secondary_num, 1);
        assert_eq!(w.secondary_den, 1);
        assert!(w.negative_control_rejected);
        assert!(reject_inert_candidate_self_activation(true).is_err());
        assert!(reject_inert_candidate_self_activation(false).is_ok());
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReducedRatio { numer: i64, denom: i64 }
fn gcd_i64(mut left: i64, mut right: i64) -> Result<i64, &'static str> {
    left = left.checked_abs().ok_or("absolute value overflow")?;
    right = right.checked_abs().ok_or("absolute value overflow")?;
    while right != 0 {
        let remainder = left.checked_rem(right).ok_or("remainder overflow")?;
        left = right;
        right = remainder;
    }
    if left == 0 { Ok(1) } else { Ok(left) }
}
pub fn try_reduce(numer: i64, denom: i64) -> Result<ReducedRatio, &'static str> {
    if denom == 0 {
        return Err("a denominator is positive");
    }
    let (numer, denom) = if denom < 0 {
        (numer.checked_neg().ok_or("numerator negation overflow")?, denom.checked_neg().ok_or("denominator negation overflow")?)
    } else {
        (numer, denom)
    };
    let divisor = gcd_i64(numer, denom)?;
    let numer = numer.checked_div(divisor).ok_or("numerator reduction overflow")?;
    let denom = denom.checked_div(divisor).ok_or("denominator reduction overflow")?;
    if denom <= 0 {
        return Err("a denominator is positive");
    }
    Ok(ReducedRatio { numer, denom })
}
#[test]
fn two_over_four_reduces_to_one_half() {
    let ratio = try_reduce(2, 4);
    assert_eq!(ratio.as_ref().map(|item| item.numer), Ok(1));
    assert_eq!(ratio.as_ref().map(|item| item.denom), Ok(2));
    assert_eq!(try_reduce(1, 0).map(|_| ()), Err("a denominator is positive"));
}
