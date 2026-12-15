//! AdS/CFT correspondence (structural stub)

use super::marker::{ResearchAlgebra, UnverifiedStructure};

pub trait AdSCFTCorrespondence: ResearchAlgebra + UnverifiedStructure {
    type Bulk;
    type Boundary;

    fn bulk_to_boundary(&self, bulk: &Self::Bulk) -> Self::Boundary;
    fn boundary_to_bulk(&self, boundary: &Self::Boundary) -> Self::Bulk;
}
