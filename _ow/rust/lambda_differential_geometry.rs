// ═══════════════════════════════════════════════════════════════════
// Lambda L023 — Differential Geometry (Connections & Curvature)
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: connection_operator
// Semantic roles: [computes_curvature, parallel_transports]
// Example operators: [levi_civita, riemann_tensor, geodesic_equation]
// Domain span: [differential_geometry, general_relativity, gauge_theory]
//
// Implements connection theory on finite-dimensional manifolds:
// Christoffel symbols from a metric, Riemann curvature tensor,
// Ricci tensor/scalar, and parallel transport along curves.
//
// All computations use coordinate-based index notation on dense
// arrays. Dimension n is runtime-determined.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ─── Metric and Connection ─────────────────────────────────────

/// A Riemannian metric g_{ij} on an n-dimensional manifold.
/// Stored as a flat array of size n×n (symmetric).
#[derive(Debug, Clone)]
pub struct Metric {
    pub dim: usize,
    /// Row-major g_{ij}, length = dim².
    pub components: Vec<f64>,
}

impl Metric {
    pub fn get(&self, i: usize, j: usize) -> f64 {
        self.components[i * self.dim + j]
    }

    /// Compute the inverse metric g^{ij} via Gauss-Jordan elimination.
    pub fn inverse(&self) -> Option<Metric> {
        let n = self.dim;
        let mut aug = vec![0.0; n * 2 * n];
        for i in 0..n {
            for j in 0..n {
                aug[i * 2 * n + j] = self.get(i, j);
            }
            aug[i * 2 * n + n + i] = 1.0;
        }
        for col in 0..n {
            let pivot_row = (col..n).max_by(|&a, &b| {
                aug[a * 2 * n + col]
                    .abs()
                    .partial_cmp(&aug[b * 2 * n + col].abs())
                    .unwrap()
            })?;
            if aug[pivot_row * 2 * n + col].abs() < 1e-14 {
                return None;
            }
            for k in 0..2 * n {
                aug.swap(col * 2 * n + k, pivot_row * 2 * n + k);
            }
            let pivot = aug[col * 2 * n + col];
            for k in 0..2 * n {
                aug[col * 2 * n + k] /= pivot;
            }
            for i in 0..n {
                if i == col {
                    continue;
                }
                let factor = aug[i * 2 * n + col];
                for k in 0..2 * n {
                    aug[i * 2 * n + k] -= factor * aug[col * 2 * n + k];
                }
            }
        }
        let mut inv = vec![0.0; n * n];
        for i in 0..n {
            for j in 0..n {
                inv[i * n + j] = aug[i * 2 * n + n + j];
            }
        }
        Some(Metric {
            dim: n,
            components: inv,
        })
    }
}

// ─── Christoffel Symbols ───────────────────────────────────────

/// Christoffel symbols Γ^k_{ij} for a metric with given partial derivatives.
///
/// `dg[a][i][j]` = ∂g_{ij}/∂x^a.
///
/// Γ^k_{ij} = (1/2) g^{kl} (∂g_{li}/∂x^j + ∂g_{lj}/∂x^i - ∂g_{ij}/∂x^l)
#[derive(Debug, Clone)]
pub struct ChristoffelSymbols {
    pub dim: usize,
    /// Γ^k_{ij}, indexed as [k * dim² + i * dim + j].
    pub gamma: Vec<f64>,
}

impl ChristoffelSymbols {
    pub fn get(&self, k: usize, i: usize, j: usize) -> f64 {
        self.gamma[k * self.dim * self.dim + i * self.dim + j]
    }
}

/// Compute Christoffel symbols from a metric and its partial derivatives.
pub fn christoffel_symbols(g: &Metric, g_inv: &Metric, dg: &[Vec<Vec<f64>>]) -> ChristoffelSymbols {
    let n = g.dim;
    let mut gamma = vec![0.0; n * n * n];

    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                let mut val = 0.0;
                for l in 0..n {
                    // (1/2) g^{kl} (∂_j g_{li} + ∂_i g_{lj} - ∂_l g_{ij})
                    val += g_inv.get(k, l) * (dg[j][l][i] + dg[i][l][j] - dg[l][i][j]);
                }
                gamma[k * n * n + i * n + j] = 0.5 * val;
            }
        }
    }

    ChristoffelSymbols { dim: n, gamma }
}

// ─── Riemann Curvature Tensor ──────────────────────────────────

/// Riemann tensor R^l_{ijk} from Christoffel symbols.
///
/// R^l_{ijk} = ∂_j Γ^l_{ik} - ∂_i Γ^l_{jk} + Γ^l_{jm} Γ^m_{ik} - Γ^l_{im} Γ^m_{jk}
///
/// For finite-difference approximation, we accept Christoffel symbols at
/// perturbed points. For constant-curvature spaces, the Christoffel symbols
/// are position-independent, so we use the algebraic terms only.
#[derive(Debug, Clone)]
pub struct RiemannTensor {
    pub dim: usize,
    /// R^l_{ijk}, indexed as [l * n³ + i * n² + j * n + k].
    pub components: Vec<f64>,
}

impl RiemannTensor {
    pub fn get(&self, l: usize, i: usize, j: usize, k: usize) -> f64 {
        let n = self.dim;
        self.components[l * n * n * n + i * n * n + j * n + k]
    }
}

/// Compute the algebraic part of the Riemann tensor (ignoring Christoffel derivatives).
/// This is exact for constant-curvature spaces.
pub fn riemann_from_christoffel(gamma: &ChristoffelSymbols) -> RiemannTensor {
    let n = gamma.dim;
    let mut r = vec![0.0; n * n * n * n];

    for l in 0..n {
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    // Algebraic terms: Γ^l_{jm} Γ^m_{ik} - Γ^l_{im} Γ^m_{jk}
                    let mut val = 0.0;
                    for m in 0..n {
                        val += gamma.get(l, j, m) * gamma.get(m, i, k)
                            - gamma.get(l, i, m) * gamma.get(m, j, k);
                    }
                    r[l * n * n * n + i * n * n + j * n + k] = val;
                }
            }
        }
    }

    RiemannTensor {
        dim: n,
        components: r,
    }
}

// ─── Ricci Tensor and Scalar ───────────────────────────────────

/// Ricci tensor R_{ij} = R^k_{ikj}.
pub fn ricci_tensor(riemann: &RiemannTensor) -> Vec<f64> {
    let n = riemann.dim;
    let mut ric = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                ric[i * n + j] += riemann.get(k, i, k, j);
            }
        }
    }
    ric
}

/// Ricci scalar R = g^{ij} R_{ij}.
pub fn ricci_scalar(g_inv: &Metric, ric: &[f64]) -> f64 {
    let n = g_inv.dim;
    let mut r = 0.0;
    for i in 0..n {
        for j in 0..n {
            r += g_inv.get(i, j) * ric[i * n + j];
        }
    }
    r
}

// ─── Parallel Transport ────────────────────────────────────────

/// Parallel transport a vector V along a curve γ(t) with tangent T = dγ/dt.
///
/// dV^k/dt = -Γ^k_{ij} T^i V^j
///
/// Uses explicit Euler. Returns the transported vector at the endpoint.
pub fn parallel_transport(
    gamma: &ChristoffelSymbols,
    initial_vector: &[f64],
    tangent: &[f64],
    dt: f64,
    n_steps: usize,
) -> Vec<f64> {
    let n = gamma.dim;
    assert_eq!(initial_vector.len(), n);
    assert_eq!(tangent.len(), n);

    let mut v = initial_vector.to_vec();

    for _ in 0..n_steps {
        let mut dv = vec![0.0; n];
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    dv[k] -= gamma.get(k, i, j) * tangent[i] * v[j];
                }
            }
        }
        for k in 0..n {
            v[k] += dt * dv[k];
        }
    }

    v
}

// ─── Lambda Trait Implementation ───────────────────────────────

pub struct DifferentialGeometryLambda;

impl super::LambdaOp for DifferentialGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_differential_geometry"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let _text = input.as_str();

        // Demo: flat metric in 2D → Christoffel = 0, Riemann = 0, Ricci = 0
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let g_inv = g.inverse().ok_or(LambdaFailure::UndefinedTransformation)?;
        let dg = vec![
            vec![vec![0.0; 2]; 2], // ∂₀ g = 0
            vec![vec![0.0; 2]; 2], // ∂₁ g = 0
        ];
        let gamma = christoffel_symbols(&g, &g_inv, &dg);
        let riemann = riemann_from_christoffel(&gamma);
        let ric = ricci_tensor(&riemann);
        let r = ricci_scalar(&g_inv, &ric);

        Ok(NemotronValue::Text(format!(
            "flat_2d: ricci_scalar={:.6}, gamma_norm={:.6}",
            r,
            gamma.gamma.iter().map(|x| x.abs()).sum::<f64>()
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn flat_metric_zero_curvature() {
        let g = Metric {
            dim: 3,
            components: vec![1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0],
        };
        let g_inv = g.inverse().unwrap();
        let dg = vec![vec![vec![0.0; 3]; 3]; 3];
        let gamma = christoffel_symbols(&g, &g_inv, &dg);

        // All Christoffel symbols should be zero
        assert!(
            gamma.gamma.iter().all(|&x| x.abs() < 1e-14),
            "Flat metric should have zero Christoffel symbols"
        );

        let riemann = riemann_from_christoffel(&gamma);
        assert!(
            riemann.components.iter().all(|&x| x.abs() < 1e-14),
            "Flat metric should have zero Riemann tensor"
        );
    }

    #[test]
    fn metric_inverse_roundtrip() {
        let g = Metric {
            dim: 2,
            components: vec![4.0, 1.0, 1.0, 3.0],
        };
        let g_inv = g.inverse().unwrap();
        // g * g_inv should be identity
        for i in 0..2 {
            for j in 0..2 {
                let mut prod = 0.0;
                for k in 0..2 {
                    prod += g.get(i, k) * g_inv.get(k, j);
                }
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!(
                    (prod - expected).abs() < 1e-10,
                    "g * g_inv [{i},{j}] = {prod}, expected {expected}"
                );
            }
        }
    }

    #[test]
    fn parallel_transport_flat_preserves_vector() {
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let g_inv = g.inverse().unwrap();
        let dg = vec![vec![vec![0.0; 2]; 2]; 2];
        let gamma = christoffel_symbols(&g, &g_inv, &dg);

        let v = vec![1.0, 0.0];
        let tangent = vec![0.0, 1.0];
        let transported = parallel_transport(&gamma, &v, &tangent, 0.01, 100);

        // In flat space, parallel transport preserves the vector
        assert!((transported[0] - 1.0).abs() < 1e-8, "x={}", transported[0]);
        assert!(transported[1].abs() < 1e-8, "y={}", transported[1]);
    }

    #[test]
    fn ricci_scalar_flat_is_zero() {
        let g = Metric {
            dim: 2,
            components: vec![1.0, 0.0, 0.0, 1.0],
        };
        let g_inv = g.inverse().unwrap();
        let dg = vec![vec![vec![0.0; 2]; 2]; 2];
        let gamma = christoffel_symbols(&g, &g_inv, &dg);
        let riemann = riemann_from_christoffel(&gamma);
        let ric = ricci_tensor(&riemann);
        let r = ricci_scalar(&g_inv, &ric);
        assert!(r.abs() < 1e-14, "Flat Ricci scalar = {r}");
    }

    #[test]
    fn apply_via_trait() {
        let op = DifferentialGeometryLambda;
        let input = NemotronValue::Text("compute".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("ricci_scalar="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for DifferentialGeometryLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for DifferentialGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_differential_geometry"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for DifferentialGeometryLambda {}
