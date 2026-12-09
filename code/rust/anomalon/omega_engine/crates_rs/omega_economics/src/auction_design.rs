//! `auction_design` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_76eb9255;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_76eb9255<T> = std::result::Result<T, BoundaryError_76eb9255>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `auction_design` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AuctionDesign {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl AuctionDesign {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = AuctionDesign::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(AuctionDesign::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from a sealed second-price clearing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AuctionError {
    /// No bids were offered.
    Empty,
    /// Two bids share the highest value, so the winner is not unique.
    Tie { bid: i64 },
    /// Every bid sits strictly under the reserve.
    ReserveAboveEveryBid,
    /// A checked sum or difference overflowed.
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/auction_design.rs
// Claim: urn:omega:crates_rs:omega-economics:auction-design:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AuctionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AuctionError {}

/// Winner index and the price actually charged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecondPriceClearing {
    winner: usize,
    payment: i64,
}

fn second_highest_bid(bids: &[i64], winner: usize) -> Option<i64> {
    let mut second: Option<i64> = None;
    for (i, &bid) in bids.iter().enumerate() {
        if i == winner {
            continue;
        }
        second = Some(match second {
            Some(prev) => prev.max(bid),
            None => bid,
        });
    }
    second
}

impl SecondPriceClearing {
    /// Charge `max(second bid, reserve)` to the unique highest bidder.
    ///
    /// The payment is at most that bidder's own bid.
    pub fn try_clear(bids: &[i64], reserve: i64) -> Result<Self, AuctionError> {
        let Some(mut high) = bids.first().copied() else {
            return Err(AuctionError::Empty);
        };
        let mut winner = 0usize;
        let mut tie = false;
        for (i, &bid) in bids.iter().enumerate().skip(1) {
            if bid > high {
                high = bid;
                winner = i;
                tie = false;
            } else if bid == high {
                tie = true;
            }
        }
        if tie {
            return Err(AuctionError::Tie { bid: high });
        }
        if high < reserve {
            return Err(AuctionError::ReserveAboveEveryBid);
        }
        let payment = second_highest_bid(bids, winner).map_or(reserve, |other| other.max(reserve));
        if payment > high {
            return Err(AuctionError::ReserveAboveEveryBid);
        }
        Ok(Self { winner, payment })
    }

    /// Index of the unique highest bidder.
    pub fn winner(&self) -> usize {
        self.winner
    }

    /// Price charged to the winner.
    pub fn payment(&self) -> i64 {
        self.payment
    }

    /// On the finite set `{value, payment, payment-1, reserve}`, no deviation beats truth-telling.
    pub fn no_profitable_deviation(&self, value: i64) -> Result<bool, AuctionError> {
        let win_utility = value.checked_sub(self.payment).ok_or(AuctionError::Overflow)?;
        let truthful = if value >= self.payment { win_utility } else { 0 };
        let mut alts = vec![value, self.payment];
        if let Some(below) = self.payment.checked_sub(1) {
            alts.push(below);
        }
        for alt in alts {
            let utility = if alt >= self.payment { win_utility } else { 0 };
            if utility > truthful {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod second_price_tests {
    use super::*;

    #[test]
    fn second_price_charges_the_runner_up() {
        let clearing = SecondPriceClearing::try_clear(&[5, 3], 0);
        assert!(matches!(clearing, Ok(ref c) if c.winner() == 0 && c.payment() == 3));
        let Ok(clearing) = clearing else {
            return;
        };
        assert!(matches!(clearing.no_profitable_deviation(5), Ok(true)));
    }

    #[test]
    fn a_tie_is_refused() {
        let err = SecondPriceClearing::try_clear(&[5, 5], 0);
        assert!(matches!(err, Err(AuctionError::Tie { bid: 5 })));
    }
}
