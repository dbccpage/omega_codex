// ═══════════════════════════════════════════════════════════════════
// Lambda L024 — Riemannian Geometry
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: metric_construction
// Semantic roles: [measures_distances, computes_curvature]
// Example operators: [metric_tensor, ricci_flow, sectional_curvature, geodesic]
// Domain span: [riemannian_geometry, general_relativity, geometric_analysis]
//
// Builds on L023 (connections) to provide metric-level operations:
// geodesic ODE integration, sectional curvature, discrete Ricci flow,
// and geodesic distance computation.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// Re-use the Metric type from L023
use super::lambda_differential_geometry::Metric;

// ─── Geodesic Equation ─────────────────────────────────────────

/// State for geodesic integration: position x^i and velocity dx^i/ds.
#[derive(Debug, Clone)]
pub struct GeodesicState {
    pub x: Vec<f64>,
    pub v: Vec<f64>,
    pub s: f64,
}

/// Integrate the geodesic equation:
///   d²x^k/ds² + Γ^k_{ij} (dx^i/ds)(dx^j/ds) = 0
///
/// Accepts a function that computes Christoffel symbols at a point.
/// Uses explicit Euler (suitable for short arcs / diagnostics).
pub fn geodesic_integrate<F>(
    initial: GeodesicState,
    christoffel_at: &F,
    ds: f64,
    n_steps: usize,
) -> Vec<GeodesicState>
where
    F: Fn(&[f64]) -> Vec<f64>, // returns Γ^k_{ij} as flat vec of dim³
{
    let n = initial.x.len();
    let mut trajectory = vec![initial.clone()];
    let mut state = initial;

    for _ in 0..n_steps {
        let gamma = christoffel_at(&state.x);

        // Acceleration: a^k = -Γ^k_{ij} v^i v^j
        let mut accel = vec![0.0; n];
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    accel[k] -= gamma[k * n * n + i * n + j] * state.v[i] * state.v[j];
                }
            }
        }

        // Update
        for k in 0..n {
            state.x[k] += ds * state.v[k];
            state.v[k] += ds * accel[k];
        }
        state.s += ds;

        trajectory.push(state.clone());
    }

    trajectory
}

// ─── Sectional Curvature ───────────────────────────────────────

/// Compute the sectional curvature K(u, v) for two tangent vectors
/// at a point, given the Riemann tensor (lowered: R_{ijkl}) and metric.
///
/// K(u,v) = R_{ijkl} u^i v^j u^k v^l / (g(u,u) g(v,v) - g(u,v)²)
pub fn sectional_curvature(
    riemann_lower: &[f64], // R_{ijkl}, n⁴ entries
    g: &Metric,
    u: &[f64],
    v: &[f64],
) -> f64 {
    let n = g.dim;

    // Numerator: R_{ijkl} u^i v^j u^k v^l
    let mut num = 0.0;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                for l in 0..n {
                    num += riemann_lower[i * n * n * n + j * n * n + k * n + l]
                        * u[i]
                        * v[j]
                        * u[k]
                        * v[l];
                }
            }
        }
    }

    // Denominator: g(u,u) g(v,v) - g(u,v)²
    let guu: f64 = (0..n)
        .flat_map(|i| (0..n).map(move |j| g.get(i, j) * u[i] * u[j]))
        .sum();
    let gvv: f64 = (0..n)
        .flat_map(|i| (0..n).map(move |j| g.get(i, j) * v[i] * v[j]))
        .sum();
    let guv: f64 = (0..n)
        .flat_map(|i| (0..n).map(move |j| g.get(i, j) * u[i] * v[j]))
        .sum();
    let denom = guu * gvv - guv * guv;

    if denom.abs() < 1e-30 {
        return 0.0; // degenerate plane
    }
    num / denom
}

// ─── Discrete Ricci Flow ───────────────────────────────────────

/// One step of discrete Ricci flow: g_{ij}(t + dt) = g_{ij}(t) - 2 R_{ij} dt.
///
/// Takes the metric and its Ricci tensor, returns the evolved metric.
pub fn ricci_flow_step(g: &Metric, ricci: &[f64], dt: f64) -> Metric {
    let n = g.dim;
    let mut new_components = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            new_components[i * n + j] = g.get(i, j) - 2.0 * ricci[i * n + j] * dt;
        }
    }
    Metric {
        dim: n,
        components: new_components,
    }
}

/// Run discrete Ricci flow for multiple steps and return the metric
/// trace (determinant at each step) for convergence monitoring.
pub fn ricci_flow_trace(
    initial_g: &Metric,
    ricci_fn: &dyn Fn(&Metric) -> Vec<f64>,
    dt: f64,
    n_steps: usize,
) -> Vec<f64> {
    let mut g = initial_g.clone();
    let mut det_trace = vec![metric_det(&g)];

    for _ in 0..n_steps {
        let ric = ricci_fn(&g);
        g = ricci_flow_step(&g, &ric, dt);
        det_trace.push(metric_det(&g));
    }

    det_trace
}

/// Determinant of a 2×2 or 3×3 metric (closed-form).
fn metric_det(g: &Metric) -> f64 {
    match g.dim {
        1 => g.get(0, 0),
        2 => g.get(0, 0) * g.get(1, 1) - g.get(0, 1) * g.get(1, 0),
        3 => {
            g.get(0, 0) * (g.get(1, 1) * g.get(2, 2) - g.get(1, 2) * g.get(2, 1))
                - g.get(0, 1) * (g.get(1, 0) * g.get(2, 2) - g.get(1, 2) * g.get(2, 0))
                + g.get(0, 2) * (g.get(1, 0) * g.get(2, 1) - g.get(1, 1) * g.get(2, 0))
        }
        _ => 1.0, // fallback for higher dims
    }
}

// ─── Geodesic Distance ─────────────────────────────────────────

/// Approximate geodesic distance between two points by integrating
/// ds² = g_{ij} dx^i dx^j along the straight-line path (chord approximation).
pub fn geodesic_distance_chord(g: &Metric, p: &[f64], q: &[f64]) -> f64 {
    let n = g.dim;
    let mut ds2 = 0.0;
    for i in 0..n {
        for j in 0..n {
            ds2 += g.get(i, j) * (q[i] - p[i]) * (q[j] - p[j]);
        }
    }
    ds2.max(0.0).sqrt()
}

// ─── Lambda Trait Implementation ───────────────────────────────

pub struct RiemannianGeometryLambda;

impl super::LambdaOp for RiemannianGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_riemannian_geometry"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let _text = input.as_str();

        // Demo: geodesic in flat 2D, should be a straight line
        let initial = GeodesicState {
            x: vec![0.0, 0.0],
            v: vec![1.0, 0.5],
            s: 0.0,
        };
        // Flat space: all Christoffel symbols zero
        let flat_christoffel = |_x: &[f64]| vec![0.0; 8]; // 2³ = 8

        let trajectory = geodesic_integrate(initial, &flat_christoffel, 0.01, 100);
        let endpoint = trajectory.last().unwrap();

        Ok(NemotronValue::Text(format!(
            "geodesic_endpoint=({:.4}, {:.4}), steps={}",
            endpoint.x[0],
            endpoint.x[1],
            trajectory.len()
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn geodesic_flat_is_straight_line() {
        let initial = GeodesicState {
            x: vec![0.0, 0.0],
            v: vec![1.0, 2.0],
            s: 0.0,
        };
        let flat = |_x: &[f64]| vec![0.0; 8];
        let traj = geodesic_integrate(initial, &flat, 0.01, 100);
        let end = traj.last().unwrap();
        // x(1.0) = 1.0, y(1.0) = 2.0
        assert!((end.x[0] - 1.0).abs() < 1e-6, "x={}", end.x[0]);
        assert!((end.x[1] - 2.0).abs() < 1e-6, "y={}", end.x[1]);
    }

    #[test]
    fn sectional_curvature_flat_is_zero() {
        // Flat R_{ijkl} = 0
        let riemann_lower = vec![0.0; 16]; // 2⁴
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let u = vec![1.0, 0.0];
        let v = vec![0.0, 1.0];
        let k = sectional_curvature(&riemann_lower, &g, &u, &v);
        assert!(k.abs() < 1e-14, "K = {k}");
    }

    #[test]
    fn ricci_flow_flat_unchanged() {
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let zero_ricci = vec![0.0; 4];
        let g2 = ricci_flow_step(&g, &zero_ricci, 0.1);
        for i in 0..4 {
            assert!(
                (g2.components[i] - g.components[i]).abs() < 1e-14,
                "Ricci flow should not change flat metric"
            );
        }
    }

    #[test]
    fn geodesic_distance_euclidean() {
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let p = vec![0.0, 0.0];
        let q = vec![3.0, 4.0];
        let d = geodesic_distance_chord(&g, &p, &q);
        assert!(
            (d - 5.0).abs() < 1e-10,
            "Euclidean distance should be 5, got {d}"
        );
    }

    #[test]
    fn ricci_flow_trace_monotone_for_positive_curvature() {
        // Simulate: metric with positive Ricci → should shrink
        let g = Metric {
            dim: 2,
            components: vec![2.0, 0.0, 0.0, 2.0],
        };
        let positive_ricci = |_g: &Metric| vec![0.1, 0.0, 0.0, 0.1];
        let trace = ricci_flow_trace(&g, &positive_ricci, 0.1, 10);
        // Determinant should decrease
        assert!(
            trace.last().unwrap() < trace.first().unwrap(),
            "Positive Ricci flow should shrink the metric"
        );
    }

    #[test]
    fn apply_via_trait() {
        let op = RiemannianGeometryLambda;
        let input = NemotronValue::Text("geodesic".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("geodesic_endpoint="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for RiemannianGeometryLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for RiemannianGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_riemannian_geometry"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for RiemannianGeometryLambda {}
