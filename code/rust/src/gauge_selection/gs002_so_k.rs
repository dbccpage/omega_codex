//! GS-002: the cycle closed form `(min_e w_e)^2 ||sum_e v_e||_2^2` and a
//! weighted sum of squared stalk norms.
//!
//! Ported from `code/python/src/gauge_selection/gs002_so_k.py` (omega_codex,
//! 2026-11-12). Reconstructed; no legacy Rust matched.
//!
//! [`so_k_cycle_obstruction_norm`] evaluates the formula; it does not solve a
//! minimisation. (For a consistently oriented simple cycle the formula is the
//! square of `min sum_e w_e ||r_e||_2` over gauge changes, by the triangle
//! inequality; that argument is not checked here.) The port requires one
//! weight per edge vector; the Python took the minimum over any weight list.
//!
//! [`mixed_l2_l1_norm`] returns `sum_e w_e ||v_e||_2^2`, a weighted sum of
//! squared norms. The Python called it an outer l1 of inner l2 norms; it is
//! not that norm (there is no square root). The name is kept for traceability.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::Zero;

use crate::po::core_types::{Outcome, Refused};

/// `(min_e w_e)^2 * ||sum_e v_e||_2^2`. Refuses empty weights, a weight count
/// different from the edge count, or edge vectors of unequal length.
pub fn so_k_cycle_obstruction_norm(edges: &[Vec<BigRational>], weights: &[BigRational]) -> Outcome<BigRational> {
    let min_w = weights
        .iter()
        .min()
        .ok_or_else(|| Refused::invalid("weights cannot be empty"))?;
    if weights.len() != edges.len() {
        return Err(Refused::invalid("Edge count does not match weights count"));
    }
    let k = edges.first().map_or(0, Vec::len);
    let mut total = vec![BigRational::zero(); k];
    for v in edges {
        if v.len() != k {
            return Err(Refused::invalid(
                "All cycle edge vectors must have identical dimension k",
            ));
        }
        for (t, x) in total.iter_mut().zip(v) {
            *t += x;
        }
    }
    let norm_sq: BigRational = total.iter().map(|c| c * c).sum();
    Ok(min_w * min_w * norm_sq)
}

/// `sum_e w_e ||v_e||_2^2`; refuses a count mismatch.
pub fn mixed_l2_l1_norm(edges: &[Vec<BigRational>], weights: &[BigRational]) -> Outcome<BigRational> {
    if edges.len() != weights.len() {
        return Err(Refused::invalid("Edge count does not match weights count"));
    }
    Ok(edges
        .iter()
        .zip(weights)
        .map(|(v, w)| w * v.iter().map(|c| c * c).sum::<BigRational>())
        .sum())
}
