//! GS-000: fixed-vector probes of coordinate-additivity properties, and the
//! (weighted) l1 norm.
//!
//! Ported from `code/python/src/gauge_selection/gs000_coord_additivity.py`
//! (omega_codex, 2026-11-12). Reconstructed. anomalon
//! `omega_engine/crates_rs/omega_linear_algebra/src/linear_algebra/l1_additivity.rs`
//! (anomalon cdbd787a9f) states related checks but uses floats, so it was not
//! reused.
//!
//! Dropped from the Python result: `H3_graph_invariance`, which was the
//! literal `True` with no test behind it. The probe below leaves it out rather
//! than present it as checked.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{Signed, Zero};

use crate::po::core_types::{q, Outcome, Refused};

/// Result of each probe. Each field is the result on one or two fixed test
/// vectors, not a proof for all vectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoordAdditivityProbe {
    /// `gauge(3x) == 3 gauge(x)` for `x = (1, 2, ..., dim)`.
    pub h4_homogeneity: bool,
    /// `gauge(2e_0 + 5e_1) == gauge(2e_0) + gauge(5e_1)` (true when `dim < 2`).
    pub h1_disjoint_additivity: bool,
    /// `gauge(e_0) == gauge(e_1)` (true when `dim < 2`).
    pub h2_permutation_symmetry: bool,
    /// `gauge(x) > 0` for the H4 vector and `gauge(0) == 0`.
    pub h5_positivity: bool,
}

impl CoordAdditivityProbe {
    pub fn all(&self) -> bool {
        self.h1_disjoint_additivity && self.h2_permutation_symmetry && self.h4_homogeneity && self.h5_positivity
    }
}

/// Run the probes on a gauge over vectors of length `dim >= 1`.
pub fn check_coord_additivity_axioms<F>(gauge: F, dim: usize) -> Outcome<CoordAdditivityProbe>
where
    F: Fn(&[BigRational]) -> BigRational,
{
    if dim < 1 {
        return Err(Refused::invalid(format!("Dimension must be positive: {dim}")));
    }
    let x: Vec<BigRational> = (1..=dim as i64).map(q).collect();
    let c = q(3);
    let cx: Vec<BigRational> = x.iter().map(|v| &c * v).collect();
    let h4 = gauge(&cx) == &c * gauge(&x);
    let zero = vec![BigRational::zero(); dim];
    let (h1, h2) = if dim >= 2 {
        let mut xd = zero.clone();
        let mut yd = zero.clone();
        xd[0] = q(2);
        yd[1] = q(5);
        let sum: Vec<BigRational> = xd.iter().zip(&yd).map(|(a, b)| a + b).collect();
        let h1 = gauge(&sum) == gauge(&xd) + gauge(&yd);
        let mut p1 = zero.clone();
        let mut p2 = zero.clone();
        p1[0] = q(1);
        p2[1] = q(1);
        (h1, gauge(&p1) == gauge(&p2))
    } else {
        (true, true)
    };
    let h5 = gauge(&x).is_positive() && gauge(&zero).is_zero();
    Ok(CoordAdditivityProbe {
        h4_homogeneity: h4,
        h1_disjoint_additivity: h1,
        h2_permutation_symmetry: h2,
        h5_positivity: h5,
    })
}

/// `sum_i |x_i|`.
pub fn l1_norm(v: &[BigRational]) -> BigRational {
    crate::po::core_types::abs_sum(v)
}

/// `sum_i w_i |x_i|`; refuses a length mismatch. Weights are not checked for
/// sign, as in the Python.
pub fn weighted_l1_norm(v: &[BigRational], w: &[BigRational]) -> Outcome<BigRational> {
    if v.len() != w.len() {
        return Err(Refused::invalid("Vector and weights length mismatch"));
    }
    Ok(v.iter().zip(w).map(|(x, wi)| wi * x.abs()).sum())
}
