//! Separates two existing sign-packet routes from a Kitaev bond-list audit.
//!
//! AuthorityEffect: None. `route_packet` is not reimplemented. A positive closure
//! defect is not sufficient for `OpenSignObstruction` on every packet: the
//! disjoint-support branch is checked first.

use num_bigint::BigInt;
use num_rational::BigRational;

use crate::bqnf::{route_packet, SignPacketMetrics, TerminalRoute};
use crate::gin::audit_kitaev_chain_majorana;

fn packet(disjoint: bool, defect: i64) -> SignPacketMetrics {
    SignPacketMetrics::new(
        true,
        disjoint,
        BigRational::from(BigInt::from(defect)),
        BigRational::from(BigInt::from(0)),
        true,
    )
}

/// Recomputes the bond-list isolation flag from the receipt sets.
/// `L < 2` is the function's own refusal, not a device bound.
pub fn bond_list_flag_matches_sets(chain_length: usize) -> Result<bool, &'static str> {
    let receipt = audit_kitaev_chain_majorana(chain_length)?;
    let isolated = receipt
        .unpaired_zero_modes
        .iter()
        .all(|edge| !receipt.bulk_bonded_modes.contains(edge));
    Ok(receipt.is_boundary_isolated == isolated)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closure_defect_is_not_sufficient_for_every_packet() {
        assert_eq!(route_packet(&packet(false, 0)), TerminalRoute::ExactRepair);
        assert_eq!(
            route_packet(&packet(false, 1)),
            TerminalRoute::OpenSignObstruction
        );
        assert_eq!(
            route_packet(&packet(true, 0)),
            TerminalRoute::SplitBrainRefusal
        );
        assert_eq!(
            route_packet(&packet(true, 1)),
            TerminalRoute::SplitBrainRefusal
        );
        assert_ne!(
            route_packet(&packet(true, 0)),
            TerminalRoute::OpenSignObstruction
        );
    }

    #[test]
    fn kitaev_bond_list_isolation_is_recomputed_from_the_receipt() {
        assert_eq!(
            bond_list_flag_matches_sets(0).expect_err("L = 0 is below the audit site floor"),
            audit_kitaev_chain_majorana(0).expect_err("L = 0 is below the audit site floor")
        );
        assert_eq!(
            bond_list_flag_matches_sets(1).expect_err("L = 1 is below the audit site floor"),
            audit_kitaev_chain_majorana(1).expect_err("L = 1 is below the audit site floor")
        );
        assert_eq!(
            bond_list_flag_matches_sets(2).expect("L = 2 is inside the audit site floor"),
            true
        );
        let receipt = audit_kitaev_chain_majorana(2).expect("L = 2 is inside the audit site floor");
        let isolated = receipt
            .unpaired_zero_modes
            .iter()
            .all(|edge| !receipt.bulk_bonded_modes.contains(edge));
        assert_eq!(receipt.is_boundary_isolated, isolated);
        assert_eq!(
            receipt.total_modes_audited,
            receipt.chain_length_l.saturating_mul(2)
        );
    }
}
