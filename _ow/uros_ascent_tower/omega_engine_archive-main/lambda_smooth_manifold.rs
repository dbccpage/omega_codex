// ═══════════════════════════════════════════════════════════════════
// Lambda L022 — Smooth Manifolds
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: chart_construction
// Semantic roles: [builds_atlases, computes_tangent_spaces]
// Example operators: [coordinate_chart, transition_map, tangent_bundle]
// Domain span: [differential_geometry, topology, physics]
//
// Provides smooth manifold diagnostics for finite-dimensional
// manifold structures: builds coordinate charts, verifies smooth
// transition map compatibility, and computes tangent vectors via
// the Jacobian of transition maps.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ───────────────────────────────────────────────────────────────────
// Core types
// ───────────────────────────────────────────────────────────────────

/// A coordinate chart (Uα, φα) on a manifold piece.
///
/// The chart maps a subset of points (indexed 0..n) into ℝ^d via
/// an explicit coordinate table. This is the finite/discrete
/// approximation used for reasoning-trace manifolds.
#[derive(Debug, Clone)]
pub struct CoordinateChart {
    /// Human-readable label for this chart.
    pub label: String,
    /// Dimension of the target Euclidean space.
    pub dim: usize,
    /// Domain: which point indices are covered by this chart.
    pub domain: Vec<usize>,
    /// Coordinate values: `coords[i]` is the ℝ^d image of `domain[i]`.
    pub coords: Vec<Vec<f64>>,
}

/// A transition map φβ ∘ φα⁻¹ between two overlapping charts.
#[derive(Debug, Clone)]
pub struct TransitionMap {
    /// Source chart label.
    pub from: String,
    /// Target chart label.
    pub to: String,
    /// Points in the overlap (by index).
    pub overlap: Vec<usize>,
    /// Jacobian matrix at each overlap point (row-major, dim × dim).
    /// `jacobians[i]` is the Jacobian at `overlap[i]`.
    pub jacobians: Vec<Vec<f64>>,
}

/// A tangent vector at a point on the manifold.
#[derive(Debug, Clone)]
pub struct TangentVector {
    /// Point index.
    pub base_point: usize,
    /// Chart label in which the vector is expressed.
    pub chart: String,
    /// Components in the chart's coordinate basis.
    pub components: Vec<f64>,
}

/// Result of atlas compatibility analysis.
#[derive(Debug, Clone)]
pub struct AtlasDiagnostic {
    /// Number of charts in the atlas.
    pub num_charts: usize,
    /// Total manifold dimension (from charts).
    pub manifold_dim: usize,
    /// Do all charts cover the full point set?
    pub covers_manifold: bool,
    /// Are all transition maps smooth-compatible (invertible Jacobian)?
    pub is_smooth_compatible: bool,
    /// Are all transition maps orientation-preserving (det J > 0)?
    pub is_orientable: bool,
    /// Per-transition diagnostics.
    pub transition_diagnostics: Vec<TransitionDiagnostic>,
}

/// Per-transition map diagnostic.
#[derive(Debug, Clone)]
pub struct TransitionDiagnostic {
    pub from: String,
    pub to: String,
    pub overlap_size: usize,
    pub min_jacobian_det: f64,
    pub max_jacobian_det: f64,
    pub is_invertible: bool,
    pub is_orientation_preserving: bool,
}

// ───────────────────────────────────────────────────────────────────
// Chart construction
// ───────────────────────────────────────────────────────────────────

impl CoordinateChart {
    /// Build a chart from a label, dimension, domain indices, and coordinate values.
    pub fn new(
        label: impl Into<String>,
        dim: usize,
        domain: Vec<usize>,
        coords: Vec<Vec<f64>>,
    ) -> Result<Self, String> {
        if domain.len() != coords.len() {
            return Err(format!(
                "Domain has {} points but {} coordinate vectors",
                domain.len(),
                coords.len()
            ));
        }
        for (i, c) in coords.iter().enumerate() {
            if c.len() != dim {
                return Err(format!(
                    "Coordinate vector {} has dimension {} (expected {})",
                    i,
                    c.len(),
                    dim
                ));
            }
            if c.iter().any(|v| !v.is_finite()) {
                return Err(format!("Non-finite coordinate at point {i}"));
            }
        }
        Ok(Self {
            label: label.into(),
            dim,
            domain,
            coords,
        })
    }

    /// Get the coordinates of a point index, if it is in this chart's domain.
    pub fn coords_of(&self, point: usize) -> Option<&[f64]> {
        self.domain
            .iter()
            .position(|&p| p == point)
            .map(|i| self.coords[i].as_slice())
    }
}

// ───────────────────────────────────────────────────────────────────
// Transition maps
// ───────────────────────────────────────────────────────────────────

/// Compute the transition map between two overlapping charts.
///
/// For each point in the overlap, the Jacobian is estimated via
/// finite differences of the coordinate transformation.
pub fn compute_transition_map(
    from: &CoordinateChart,
    to: &CoordinateChart,
) -> Result<TransitionMap, String> {
    if from.dim != to.dim {
        return Err(format!(
            "Dimension mismatch: {} ({}) vs {} ({})",
            from.label, from.dim, to.label, to.dim
        ));
    }

    let dim = from.dim;

    // Find overlap: points in both domains
    let overlap: Vec<usize> = from
        .domain
        .iter()
        .filter(|p| to.domain.contains(p))
        .copied()
        .collect();

    if overlap.is_empty() {
        return Err(format!(
            "Charts {} and {} have empty overlap",
            from.label, to.label
        ));
    }

    // Compute Jacobian at each overlap point via finite differences
    let h = 1e-6;
    let mut jacobians = Vec::new();

    for &pt in &overlap {
        let x = from.coords_of(pt).unwrap();
        let y = to.coords_of(pt).unwrap();

        let mut jac = vec![0.0; dim * dim];

        // For each coordinate direction e_j in the source chart,
        // find the nearest neighbor in direction e_j and estimate ∂φβ_i/∂φα_j
        for j in 0..dim {
            // Perturbed source coordinates
            let mut x_plus = x.to_vec();
            x_plus[j] += h;

            // Find the nearest overlap point in the perturbed direction
            // (finite approximation of the directional derivative)
            let mut best_idx = None;
            let mut best_dist = f64::MAX;
            for &other in &overlap {
                if other == pt {
                    continue;
                }
                let ox = from.coords_of(other).unwrap();
                let dist: f64 = ox.iter().zip(x.iter()).map(|(a, b)| (a - b).powi(2)).sum();
                if dist < best_dist {
                    best_dist = dist;
                    best_idx = Some(other);
                }
            }

            if let Some(neighbor) = best_idx {
                let nx = from.coords_of(neighbor).unwrap();
                let ny = to.coords_of(neighbor).unwrap();
                let dx_j = nx[j] - x[j];
                if dx_j.abs() > 1e-15 {
                    for i in 0..dim {
                        jac[i * dim + j] = (ny[i] - y[i]) / dx_j;
                    }
                } else {
                    // Degenerate: use identity
                    jac[j * dim + j] = 1.0;
                }
            } else {
                // Single point overlap: use identity Jacobian
                jac[j * dim + j] = 1.0;
            }
        }

        jacobians.push(jac);
    }

    Ok(TransitionMap {
        from: from.label.clone(),
        to: to.label.clone(),
        overlap,
        jacobians,
    })
}

/// Compute the determinant of a dim×dim matrix in row-major order.
pub fn determinant(mat: &[f64], dim: usize) -> f64 {
    match dim {
        1 => mat[0],
        2 => mat[0] * mat[3] - mat[1] * mat[2],
        3 => {
            mat[0] * (mat[4] * mat[8] - mat[5] * mat[7])
                - mat[1] * (mat[3] * mat[8] - mat[5] * mat[6])
                + mat[2] * (mat[3] * mat[7] - mat[4] * mat[6])
        }
        _ => {
            // LU decomposition for larger matrices
            let mut lu = mat.to_vec();
            let mut det = 1.0;
            for col in 0..dim {
                // Partial pivoting
                let mut max_row = col;
                let mut max_val = lu[col * dim + col].abs();
                for row in (col + 1)..dim {
                    let val = lu[row * dim + col].abs();
                    if val > max_val {
                        max_val = val;
                        max_row = row;
                    }
                }
                if max_row != col {
                    for k in 0..dim {
                        lu.swap(col * dim + k, max_row * dim + k);
                    }
                    det = -det;
                }
                let pivot = lu[col * dim + col];
                if pivot.abs() < 1e-15 {
                    return 0.0;
                }
                det *= pivot;
                for row in (col + 1)..dim {
                    let factor = lu[row * dim + col] / pivot;
                    for k in col..dim {
                        lu[row * dim + k] -= factor * lu[col * dim + k];
                    }
                }
            }
            det
        }
    }
}

// ───────────────────────────────────────────────────────────────────
// Tangent space computation
// ───────────────────────────────────────────────────────────────────

/// Transform a tangent vector from one chart to another using the
/// Jacobian of the transition map.
pub fn push_forward(
    vector: &TangentVector,
    transition: &TransitionMap,
) -> Result<TangentVector, String> {
    let dim = vector.components.len();

    // Find the Jacobian at the base point
    let jac_idx = transition
        .overlap
        .iter()
        .position(|&p| p == vector.base_point)
        .ok_or_else(|| format!("Point {} not in transition overlap", vector.base_point))?;

    let jac = &transition.jacobians[jac_idx];

    // w_i = Σ_j J_{ij} v_j
    let mut result = vec![0.0; dim];
    for i in 0..dim {
        for j in 0..dim {
            result[i] += jac[i * dim + j] * vector.components[j];
        }
    }

    Ok(TangentVector {
        base_point: vector.base_point,
        chart: transition.to.clone(),
        components: result,
    })
}

// ───────────────────────────────────────────────────────────────────
// Atlas analysis
// ───────────────────────────────────────────────────────────────────

/// Build an atlas diagnostic from a collection of charts.
pub fn analyze_atlas(
    charts: &[CoordinateChart],
    total_points: usize,
) -> Result<AtlasDiagnostic, String> {
    if charts.is_empty() {
        return Err("Empty atlas".into());
    }

    let dim = charts[0].dim;
    if charts.iter().any(|c| c.dim != dim) {
        return Err("Inconsistent chart dimensions".into());
    }

    // Check coverage
    let mut covered = vec![false; total_points];
    for chart in charts {
        for &p in &chart.domain {
            if p < total_points {
                covered[p] = true;
            }
        }
    }
    let covers_manifold = covered.iter().all(|&c| c);

    // Compute transitions between overlapping chart pairs
    let mut transition_diagnostics = Vec::new();
    let mut all_invertible = true;
    let mut all_orientation = true;

    for i in 0..charts.len() {
        for j in (i + 1)..charts.len() {
            let overlap: Vec<usize> = charts[i]
                .domain
                .iter()
                .filter(|p| charts[j].domain.contains(p))
                .copied()
                .collect();

            if overlap.is_empty() {
                continue;
            }

            match compute_transition_map(&charts[i], &charts[j]) {
                Ok(tm) => {
                    let dets: Vec<f64> = tm
                        .jacobians
                        .iter()
                        .map(|jac| determinant(jac, dim))
                        .collect();

                    let min_det = dets.iter().copied().fold(f64::INFINITY, f64::min);
                    let max_det = dets.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                    let invertible = dets.iter().all(|d| d.abs() > 1e-10);
                    let orient = dets.iter().all(|d| *d > 0.0);

                    if !invertible {
                        all_invertible = false;
                    }
                    if !orient {
                        all_orientation = false;
                    }

                    transition_diagnostics.push(TransitionDiagnostic {
                        from: charts[i].label.clone(),
                        to: charts[j].label.clone(),
                        overlap_size: overlap.len(),
                        min_jacobian_det: min_det,
                        max_jacobian_det: max_det,
                        is_invertible: invertible,
                        is_orientation_preserving: orient,
                    });
                }
                Err(_) => {
                    all_invertible = false;
                    all_orientation = false;
                }
            }
        }
    }

    Ok(AtlasDiagnostic {
        num_charts: charts.len(),
        manifold_dim: dim,
        covers_manifold,
        is_smooth_compatible: all_invertible,
        is_orientable: all_orientation,
        transition_diagnostics,
    })
}

// ───────────────────────────────────────────────────────────────────
// Lambda trait impl
// ───────────────────────────────────────────────────────────────────

pub struct SmoothManifoldLambda;

impl super::LambdaOp for SmoothManifoldLambda {
    fn name(&self) -> &'static str {
        "lambda_smooth_manifold"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let (charts, total_points) = parse_atlas(text)?;
        let diag = analyze_atlas(&charts, total_points)
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;
        Ok(NemotronValue::Text(format!(
            "charts={}, dim={}, covers={}, smooth={}, orientable={}",
            diag.num_charts,
            diag.manifold_dim,
            diag.covers_manifold,
            diag.is_smooth_compatible,
            diag.is_orientable,
        )))
    }
}

/// Parse atlas from text format:
/// ```text
/// points=4 dim=2
/// chart:alpha domain=0,1,2 coords=0.0,0.0;1.0,0.0;0.5,0.87
/// chart:beta domain=1,2,3 coords=0.0,0.0;-0.5,0.87;1.0,0.0
/// ```
fn parse_atlas(text: &str) -> Result<(Vec<CoordinateChart>, usize), LambdaFailure> {
    let lines: Vec<&str> = text
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .collect();
    if lines.is_empty() {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    // First line: points=N dim=D
    let header = lines[0];
    let total_points: usize = header
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix("points=")?.parse().ok())
        .ok_or(LambdaFailure::UndefinedTransformation)?;
    let dim: usize = header
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix("dim=")?.parse().ok())
        .ok_or(LambdaFailure::UndefinedTransformation)?;

    let mut charts = Vec::new();
    for line in &lines[1..] {
        if !line.starts_with("chart:") {
            continue;
        }
        let parts: Vec<&str> = line.splitn(2, ' ').collect();
        let label = parts[0].strip_prefix("chart:").unwrap_or("unknown");
        let rest = if parts.len() > 1 { parts[1] } else { "" };

        let domain_str = rest
            .split_whitespace()
            .find_map(|tok| tok.strip_prefix("domain="))
            .ok_or(LambdaFailure::UndefinedTransformation)?;
        let domain: Vec<usize> = domain_str
            .split(',')
            .filter_map(|s| s.trim().parse().ok())
            .collect();

        let coords_str = rest
            .split_whitespace()
            .find_map(|tok| tok.strip_prefix("coords="))
            .ok_or(LambdaFailure::UndefinedTransformation)?;
        let coords: Vec<Vec<f64>> = coords_str
            .split(';')
            .map(|point| {
                point
                    .split(',')
                    .filter_map(|s| s.trim().parse().ok())
                    .collect()
            })
            .collect();

        let chart = CoordinateChart::new(label, dim, domain, coords)
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;
        charts.push(chart);
    }

    Ok((charts, total_points))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn single_chart_atlas() {
        let chart = CoordinateChart::new(
            "alpha",
            2,
            vec![0, 1, 2],
            vec![vec![0.0, 0.0], vec![1.0, 0.0], vec![0.5, 0.87]],
        )
        .unwrap();
        let diag = analyze_atlas(&[chart], 3).unwrap();
        assert_eq!(diag.num_charts, 1);
        assert_eq!(diag.manifold_dim, 2);
        assert!(diag.covers_manifold);
        assert!(diag.is_smooth_compatible);
    }

    #[test]
    fn two_chart_atlas_with_overlap() {
        let c1 = CoordinateChart::new(
            "alpha",
            1,
            vec![0, 1, 2],
            vec![vec![0.0], vec![1.0], vec![2.0]],
        )
        .unwrap();
        let c2 = CoordinateChart::new(
            "beta",
            1,
            vec![1, 2, 3],
            vec![vec![0.0], vec![1.0], vec![2.0]],
        )
        .unwrap();
        let diag = analyze_atlas(&[c1, c2], 4).unwrap();
        assert_eq!(diag.num_charts, 2);
        assert!(diag.covers_manifold);
        assert_eq!(diag.transition_diagnostics.len(), 1);
        assert_eq!(diag.transition_diagnostics[0].overlap_size, 2);
    }

    #[test]
    fn chart_dimension_mismatch_rejected() {
        let c1 = CoordinateChart::new("a", 2, vec![0], vec![vec![0.0, 0.0]]).unwrap();
        let c2 = CoordinateChart::new("b", 3, vec![0], vec![vec![0.0, 0.0, 0.0]]).unwrap();
        assert!(analyze_atlas(&[c1, c2], 1).is_err());
    }

    #[test]
    fn push_forward_via_identity_transition() {
        let chart =
            CoordinateChart::new("alpha", 2, vec![0, 1], vec![vec![0.0, 0.0], vec![1.0, 0.0]])
                .unwrap();

        // Identity transition: same chart
        let tm = TransitionMap {
            from: "alpha".into(),
            to: "beta".into(),
            overlap: vec![0, 1],
            jacobians: vec![
                vec![1.0, 0.0, 0.0, 1.0], // identity at point 0
                vec![1.0, 0.0, 0.0, 1.0], // identity at point 1
            ],
        };

        let v = TangentVector {
            base_point: 0,
            chart: "alpha".into(),
            components: vec![3.0, 4.0],
        };

        let w = push_forward(&v, &tm).unwrap();
        assert_eq!(w.chart, "beta");
        assert!((w.components[0] - 3.0).abs() < 1e-10);
        assert!((w.components[1] - 4.0).abs() < 1e-10);
    }

    #[test]
    fn determinant_2x2() {
        let mat = vec![2.0, 3.0, 1.0, 4.0];
        let det = determinant(&mat, 2);
        assert!((det - 5.0).abs() < 1e-10);
    }

    #[test]
    fn determinant_3x3() {
        let mat = vec![1.0, 2.0, 3.0, 0.0, 4.0, 5.0, 1.0, 0.0, 6.0];
        let det = determinant(&mat, 3);
        // det = 1*(24-0) - 2*(0-5) + 3*(0-4) = 24 + 10 - 12 = 22
        assert!((det - 22.0).abs() < 1e-10);
    }

    #[test]
    fn apply_via_trait() {
        let op = SmoothManifoldLambda;
        let input = NemotronValue::Text(
            "points=3 dim=1\nchart:alpha domain=0,1,2 coords=0.0;1.0;2.0".into(),
        );
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("charts=1"));
    }

    #[test]
    fn non_finite_coords_rejected() {
        let result = CoordinateChart::new("bad", 2, vec![0], vec![vec![f64::NAN, 0.0]]);
        assert!(result.is_err());
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SmoothManifoldLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for SmoothManifoldLambda {
    fn name(&self) -> &'static str {
        "lambda_smooth_manifold"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for SmoothManifoldLambda {}
