//! Separates two existing sign-packet routes from a Kitaev bond-list audit.
//!
//! AuthorityEffect: None. `route_packet` is not reimplemented. A positive closure
//! defect is not sufficient for `OpenSignObstruction` on every packet: the
//! disjoint-support branch is checked first.

use num_bigint::BigInt;
use num_rational::BigRational;

use crate::bqnf::{route_packet, SignPacketMetrics};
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

pub fn defect_changes_non_disjoint_route() -> bool {
    route_packet(&packet(false, 0)) != route_packet(&packet(false, 1))
}

pub fn disjoint_route_ignores_this_defect() -> bool {
    route_packet(&packet(true, 0)) == route_packet(&packet(true, 1))
}

pub fn open_route_differs_from_disjoint_route() -> bool {
    route_packet(&packet(false, 1)) != route_packet(&packet(true, 1))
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
        assert_ne!(
            route_packet(&packet(false, 0)),
            route_packet(&packet(false, 1))
        );
        assert_eq!(
            route_packet(&packet(true, 0)),
            route_packet(&packet(true, 1))
        );
        assert_ne!(
            route_packet(&packet(false, 1)),
            route_packet(&packet(true, 1))
        );
        assert!(defect_changes_non_disjoint_route());
        assert!(disjoint_route_ignores_this_defect());
        assert!(open_route_differs_from_disjoint_route());
    }

    #[test]
    fn kitaev_bond_list_isolation_is_recomputed_from_the_receipt() {
        assert!(audit_kitaev_chain_majorana(1).is_err());
        let receipt = audit_kitaev_chain_majorana(2).unwrap();
        let isolated = receipt
            .unpaired_zero_modes
            .iter()
            .all(|edge| !receipt.bulk_bonded_modes.contains(edge));
        assert_eq!(receipt.is_boundary_isolated, isolated);
        assert_eq!(
            bond_list_flag_matches_sets(2),
            Ok(receipt.is_boundary_isolated == isolated)
        );
        assert_eq!(
            receipt.total_modes_audited,
            receipt.chain_length_l.saturating_mul(2)
        );
        assert_ne!(
            isolated,
            route_packet(&packet(false, 0)) == route_packet(&packet(false, 1))
        );
    }
}
