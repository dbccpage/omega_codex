//! GS-003: trace distance of diagonal density matrices and the triangle
//! benchmark.
//!
//! Ported from `code/python/src/gauge_selection/gs003_observer_geometries.py`
//! (omega_codex, 2026-11-12). Reconstructed; no legacy Rust matched.
//!
//! For diagonal (commuting) states the trace distance is the total-variation
//! distance of the diagonals. The benchmark's `phi_1_1` is computed by the
//! exact LP in `po::dual_certifier`; its `phi_2_1_sq` is the GS-002 closed form
//! evaluated, not an optimisation. The Python field
//! `linear_separation_bound = (1 + D)/2` is renamed
//! [`TriangleObserverBenchmark::equal_prior_success_probability`]: for two
//! commuting states with equal priors `(1 + D)/2` is the optimal
//! discrimination success probability, and the old name described nothing the
//! code computes.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Signed};

use super::gs002_so_k::so_k_cycle_obstruction_norm;
use crate::po::core_types::{q, qr, qv, Outcome, RationalMatrix, Refused};
use crate::po::dual_certifier::solve_projection_obstruction;

/// `(1/2) sum_i |p_i - r_i|` for two diagonals of equal length `>= 2` with
/// non-negative entries summing to 1 (refused otherwise).
pub fn helstrom_trace_distance(rho0: &[BigRational], rho1: &[BigRational]) -> Outcome<BigRational> {
    if rho0.len() != rho1.len() {
        return Err(Refused::invalid(format!(
            "Density matrices dimension mismatch: {} != {}",
            rho0.len(),
            rho1.len()
        )));
    }
    if rho0.len() < 2 {
        return Err(Refused::invalid("Density matrices must have dimension >= 2"));
    }
    if rho0.iter().chain(rho1).any(Signed::is_negative) {
        return Err(Refused::invalid(
            "Density matrix diagonal entries must be non-negative",
        ));
    }
    let s0: BigRational = rho0.iter().sum();
    let s1: BigRational = rho1.iter().sum();
    if !s0.is_one() || !s1.is_one() {
        return Err(Refused::invalid("Density matrices must have unit trace"));
    }
    let diff: BigRational = rho0.iter().zip(rho1).map(|(a, b)| (a - b).abs()).sum();
    Ok(diff / q(2))
}

/// Qubit case: both diagonals of length 2.
pub fn helstrom_trace_distance_qubit(rho0: &[BigRational], rho1: &[BigRational]) -> Outcome<BigRational> {
    if rho0.len() != 2 || rho1.len() != 2 {
        return Err(Refused::invalid("Qubit states must have 2 diagonal entries"));
    }
    helstrom_trace_distance(rho0, rho1)
}

/// `(Phi_{1,1}, Phi_{2,1}^2)` on the directed 3-cycle: `Phi_{1,1}` is the sum
/// of the exact l1 distances of the x-channel cochain `(1,0,0)` and the
/// y-channel cochain `(0,1,0)` to coboundaries; `Phi_{2,1}^2` is the GS-002
/// closed form on edge vectors `(1,0), (0,1), (0,0)` with unit weights.
pub fn triangle_separation_benchmark() -> Outcome<(BigRational, BigRational)> {
    let d0 = RationalMatrix::from_i64(&[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]);
    let x = solve_projection_obstruction(&d0, &qv(&[1, 0, 0]), None)?;
    let y = solve_projection_obstruction(&d0, &qv(&[0, 1, 0]), None)?;
    let phi_1_1 = x.primal_value + y.primal_value;
    let edges = vec![qv(&[1, 0]), qv(&[0, 1]), qv(&[0, 0])];
    let phi_2_1_sq = so_k_cycle_obstruction_norm(&edges, &qv(&[1, 1, 1]))?;
    Ok((phi_1_1, phi_2_1_sq))
}

/// Benchmark values; see the module documentation for the renamed field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TriangleObserverBenchmark {
    pub phi_1_1: BigRational,
    pub phi_2_1_sq: BigRational,
    pub helstrom_trace_distance: BigRational,
    pub equal_prior_success_probability: BigRational,
}

/// [`triangle_separation_benchmark`] plus the trace distance `D` of
/// `diag(1,0,0)` and `diag(0,1,0)` and `(1 + D)/2`.
pub fn compute_triangle_observer_benchmark() -> Outcome<TriangleObserverBenchmark> {
    let (phi_1_1, phi_2_1_sq) = triangle_separation_benchmark()?;
    let d = helstrom_trace_distance(&qv(&[1, 0, 0]), &qv(&[0, 1, 0]))?;
    let p = qr(1, 2) * (BigRational::one() + &d);
    Ok(TriangleObserverBenchmark {
        phi_1_1,
        phi_2_1_sq,
        helstrom_trace_distance: d,
        equal_prior_success_probability: p,
    })
}
