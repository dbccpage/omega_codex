// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__counterexample.rs bytes=4036 sha256=19d8a297368b9ad6a03b3495e8829005764ca75bc76c982cb42d00082e4d9d7e
//! L112 — Counterexample Generator
//!
//! **Operator:** Generates boundary-case counterexamples for conjectures.
//!
//! Given a predicate P(x) and a domain D, systematically generates
//! test points from boundary regions of D to find x where P(x) fails.
//!
//! ```text
//! generate: (Predicate, Domain) → Option<Counterexample>
//! ```

use serde::{Deserialize, Serialize};

/// A counterexample to a predicate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Counterexample {
    /// The input that violates the predicate.
    pub witness: Vec<f64>,
    /// The predicate value at the witness.
    pub predicate_value: f64,
    /// How far from a boundary the witness is.
    pub boundary_distance: f64,
}

/// A domain with boundaries for systematic search.
#[derive(Debug, Clone)]
pub struct SearchDomain {
    /// Lower bounds per dimension.
    pub lo: Vec<f64>,
    /// Upper bounds per dimension.
    pub hi: Vec<f64>,
    /// Number of sample points per dimension.
    pub resolution: usize,
}

/// Search for a counterexample where predicate returns negative.
///
/// Systematically samples the boundary region: for each dimension,
/// samples near lo and hi, plus the midpoint.
pub fn find_counterexample<F>(domain: &SearchDomain, predicate: F) -> Option<Counterexample>
where
    F: Fn(&[f64]) -> f64,
{
    let dim = domain.lo.len();
    if dim == 0 {
        return None;
    }

    // Generate boundary points (corners, edge midpoints, center)
    let n = domain.resolution.max(3);
    let mut best: Option<Counterexample> = None;

    // For 1D, sample linearly
    if dim == 1 {
        for i in 0..n {
            let t = i as f64 / (n - 1).max(1) as f64;
            let x = domain.lo[0] + t * (domain.hi[0] - domain.lo[0]);
            let val = predicate(&[x]);
            let bd = (x - domain.lo[0]).min(domain.hi[0] - x);

            if val < 0.0 {
                let candidate = Counterexample {
                    witness: vec![x],
                    predicate_value: val,
                    boundary_distance: bd,
                };
                if best.as_ref().map_or(true, |b| val < b.predicate_value) {
                    best = Some(candidate);
                }
            }
        }
        return best;
    }

    // For multi-D, sample corners
    let corners = 1usize << dim;
    for c in 0..corners.min(256) {
        let point: Vec<f64> = (0..dim)
            .map(|d| {
                if (c >> d) & 1 == 0 {
                    domain.lo[d]
                } else {
                    domain.hi[d]
                }
            })
            .collect();
        let val = predicate(&point);
        if val < 0.0 {
            let bd = point
                .iter()
                .enumerate()
                .map(|(d, &x)| (x - domain.lo[d]).min(domain.hi[d] - x))
                .fold(f64::INFINITY, f64::min);
            let candidate = Counterexample {
                witness: point,
                predicate_value: val,
                boundary_distance: bd,
            };
            if best.as_ref().map_or(true, |b| val < b.predicate_value) {
                best = Some(candidate);
            }
        }
    }

    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_finds_obvious_counterexample() {
        let domain = SearchDomain {
            lo: vec![-2.0],
            hi: vec![2.0],
            resolution: 10,
        };
        let ce = find_counterexample(&domain, |x| x[0] - 1.0);
        assert!(ce.is_some());
        assert!(ce.unwrap().witness[0] < 1.0);
    }

    #[test]
    fn test_no_counterexample_for_true_predicate() {
        let domain = SearchDomain {
            lo: vec![1.0],
            hi: vec![10.0],
            resolution: 10,
        };
        let ce = find_counterexample(&domain, |x| x[0]); // always positive
        assert!(ce.is_none());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__counterexample.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__counterexample.rs bytes=3002 sha256=82b0cce5b9460f7e0d4be0bada7d84928c9edf2bfcacc8d80fb236701945381f

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Counterexample {
    pub witness: Vec<f64>,
    pub predicate_value: f64,
    pub boundary_distance: f64,
}

#[derive(Debug, Clone)]
pub struct SearchDomain {
    pub lo: Vec<f64>,
    pub hi: Vec<f64>,
    pub resolution: usize,
}

pub fn find_counterexample<F>(domain: &SearchDomain, predicate: F) -> Option<Counterexample>
where
    F: Fn(&[f64]) -> f64,
{
    let dim = domain.lo.len();
    if dim == 0 {
        return None;
    }

    let n = domain.resolution.max(3);
    let mut best: Option<Counterexample> = None;

    if dim == 1 {
        for i in 0..n {
            let t = i as f64 / (n - 1).max(1) as f64;
            let x = domain.lo[0] + t * (domain.hi[0] - domain.lo[0]);
            let val = predicate(&[x]);
            let bd = (x - domain.lo[0]).min(domain.hi[0] - x);

            if val < 0.0 {
                let candidate = Counterexample {
                    witness: vec![x],
                    predicate_value: val,
                    boundary_distance: bd,
                };
                if best.as_ref().map_or(true, |b| val < b.predicate_value) {
                    best = Some(candidate);
                }
            }
        }
        return best;
    }

    let corners = 1usize << dim;
    for c in 0..corners.min(256) {
        let point: Vec<f64> = (0..dim)
            .map(|d| {
                if (c >> d) & 1 == 0 {
                    domain.lo[d]
                } else {
                    domain.hi[d]
                }
            })
            .collect();
        let val = predicate(&point);
        if val < 0.0 {
            let bd = point
                .iter()
                .enumerate()
                .map(|(d, &x)| (x - domain.lo[d]).min(domain.hi[d] - x))
                .fold(f64::INFINITY, f64::min);
            let candidate = Counterexample {
                witness: point,
                predicate_value: val,
                boundary_distance: bd,
            };
            if best.as_ref().map_or(true, |b| val < b.predicate_value) {
                best = Some(candidate);
            }
        }
    }

    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_finds_obvious_counterexample() {
        let domain = SearchDomain {
            lo: vec![-2.0],
            hi: vec![2.0],
            resolution: 10,
        };
        let ce = find_counterexample(&domain, |x| x[0] - 1.0);
        assert!(ce.is_some());
        assert!(ce.unwrap().witness[0] < 1.0);
    }

    #[test]
    fn test_no_counterexample_for_true_predicate() {
        let domain = SearchDomain {
            lo: vec![1.0],
            hi: vec![10.0],
            resolution: 10,
        };
        let ce = find_counterexample(&domain, |x| x[0]); // always positive
        assert!(ce.is_none());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__counterexample.rs
