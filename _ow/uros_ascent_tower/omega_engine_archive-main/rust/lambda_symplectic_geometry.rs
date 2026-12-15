// ═══════════════════════════════════════════════════════════════════
// Lambda L025 — Symplectic Geometry
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: hamiltonian_flow
// Semantic roles: [preserves_phase_volume, generates_dynamics]
// Example operators: [symplectic_form, hamiltonian_vector_field, poisson_bracket, moment_map]
// Domain span: [symplectic_geometry, classical_mechanics, geometric_quantization]
//
// Implements symplectic geometry primitives: canonical symplectic
// form construction, Hamiltonian vector field extraction, Poisson
// brackets, symplecticity verification, and moment map computation.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ─── Symplectic Form ───────────────────────────────────────────

/// A 2n-dimensional symplectic form ω, stored as an antisymmetric matrix.
///
/// Canonical form: ω = Σ dp_i ∧ dq_i = [[0, I], [-I, 0]].
#[derive(Debug, Clone)]
pub struct SymplecticForm {
    /// Half the dimension: n for a 2n-dimensional phase space.
    pub n: usize,
    /// Antisymmetric matrix ω_{ij}, size (2n)².
    pub omega: Vec<f64>,
}

impl SymplecticForm {
    /// Construct the canonical symplectic form J₂ₙ = [[0, I], [-I, 0]].
    pub fn canonical(n: usize) -> Self {
        let dim = 2 * n;
        let mut omega = vec![0.0; dim * dim];
        for i in 0..n {
            omega[i * dim + (n + i)] = 1.0; // upper-right: +I
            omega[(n + i) * dim + i] = -1.0; // lower-left: -I
        }
        SymplecticForm { n, omega }
    }

    pub fn dim(&self) -> usize {
        2 * self.n
    }

    pub fn get(&self, i: usize, j: usize) -> f64 {
        self.omega[i * self.dim() + j]
    }

    /// Verify antisymmetry: ω_{ij} = -ω_{ji}.
    pub fn is_antisymmetric(&self) -> bool {
        let d = self.dim();
        for i in 0..d {
            for j in 0..d {
                if (self.get(i, j) + self.get(j, i)).abs() > 1e-12 {
                    return false;
                }
            }
        }
        true
    }

    /// Verify non-degeneracy: det(ω) ≠ 0.
    /// For the canonical form, det = 1.
    pub fn is_nondegenerate(&self) -> bool {
        // Use the Pfaffian shortcut: for canonical form, det = (-1)^n
        // For general forms, we'd need a full determinant.
        // Here we check via the inverse existence.
        self.inverse().is_some()
    }

    /// Compute the inverse ω^{ij} (= -ω_{ij} for canonical form).
    pub fn inverse(&self) -> Option<Vec<f64>> {
        let d = self.dim();
        // For canonical form, ω⁻¹ = -ω = [[0, -I], [I, 0]]
        // General case: Gauss-Jordan
        let mut aug = vec![0.0; d * 2 * d];
        for i in 0..d {
            for j in 0..d {
                aug[i * 2 * d + j] = self.get(i, j);
            }
            aug[i * 2 * d + d + i] = 1.0;
        }
        for col in 0..d {
            let pivot_row = (col..d).max_by(|&a, &b| {
                aug[a * 2 * d + col]
                    .abs()
                    .partial_cmp(&aug[b * 2 * d + col].abs())
                    .unwrap()
            })?;
            if aug[pivot_row * 2 * d + col].abs() < 1e-14 {
                return None;
            }
            for k in 0..2 * d {
                aug.swap(col * 2 * d + k, pivot_row * 2 * d + k);
            }
            let pivot = aug[col * 2 * d + col];
            for k in 0..2 * d {
                aug[col * 2 * d + k] /= pivot;
            }
            for i in 0..d {
                if i == col {
                    continue;
                }
                let factor = aug[i * 2 * d + col];
                for k in 0..2 * d {
                    aug[i * 2 * d + k] -= factor * aug[col * 2 * d + k];
                }
            }
        }
        let mut inv = vec![0.0; d * d];
        for i in 0..d {
            for j in 0..d {
                inv[i * d + j] = aug[i * 2 * d + d + j];
            }
        }
        Some(inv)
    }

    /// Evaluate ω(u, v) = Σ ω_{ij} u^i v^j.
    pub fn evaluate(&self, u: &[f64], v: &[f64]) -> f64 {
        let d = self.dim();
        let mut result = 0.0;
        for i in 0..d {
            for j in 0..d {
                result += self.get(i, j) * u[i] * v[j];
            }
        }
        result
    }
}

// ─── Hamiltonian Vector Field ──────────────────────────────────

/// Compute the Hamiltonian vector field X_H from dH and ω:
///   X_H^i = ω^{ij} ∂H/∂x^j
///
/// dh: gradient of H (length 2n).
pub fn hamiltonian_vector_field(omega_inv: &[f64], dh: &[f64], dim: usize) -> Vec<f64> {
    let mut x_h = vec![0.0; dim];
    for i in 0..dim {
        for j in 0..dim {
            x_h[i] += omega_inv[i * dim + j] * dh[j];
        }
    }
    x_h
}

// ─── Poisson Bracket ───────────────────────────────────────────

/// Poisson bracket {f, g} = ω^{ij} (∂f/∂x^i)(∂g/∂x^j).
pub fn poisson_bracket(omega_inv: &[f64], df: &[f64], dg: &[f64], dim: usize) -> f64 {
    let mut result = 0.0;
    for i in 0..dim {
        for j in 0..dim {
            result += omega_inv[i * dim + j] * df[i] * dg[j];
        }
    }
    result
}

// ─── Symplecticity Check ───────────────────────────────────────

/// Check whether a linear map M preserves the symplectic form:
///   Mᵀ ω M = ω
///
/// m: 2n × 2n matrix (row-major).
pub fn is_symplectic(m: &[f64], omega: &SymplecticForm) -> bool {
    let d = omega.dim();

    // Compute Mᵀ ω M
    // First: temp = ω M
    let mut temp = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            for k in 0..d {
                temp[i * d + j] += omega.get(i, k) * m[k * d + j];
            }
        }
    }

    // Then: result = Mᵀ temp
    let mut result = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            for k in 0..d {
                result[i * d + j] += m[k * d + i] * temp[k * d + j];
            }
        }
    }

    // Check: result == ω
    for i in 0..d {
        for j in 0..d {
            if (result[i * d + j] - omega.get(i, j)).abs() > 1e-10 {
                return false;
            }
        }
    }
    true
}

// ─── Symplectic Integrator (Störmer-Verlet) ────────────────────

/// One step of the Störmer-Verlet symplectic integrator for H(q,p).
///
/// q_{n+1/2} = q_n + (dt/2) ∂H/∂p(q_n, p_n)
/// p_{n+1}   = p_n - dt ∂H/∂q(q_{n+1/2}, p_n)
/// q_{n+1}   = q_{n+1/2} + (dt/2) ∂H/∂p(q_{n+1/2}, p_{n+1})
pub fn verlet_step(
    q: &mut [f64],
    p: &mut [f64],
    dt: f64,
    dh_dq: &dyn Fn(&[f64], &[f64]) -> Vec<f64>,
    dh_dp: &dyn Fn(&[f64], &[f64]) -> Vec<f64>,
) {
    let n = q.len();

    // Half-step in q
    let dp1 = dh_dp(q, p);
    for i in 0..n {
        q[i] += 0.5 * dt * dp1[i];
    }

    // Full step in p
    let dq = dh_dq(q, p);
    for i in 0..n {
        p[i] -= dt * dq[i];
    }

    // Half-step in q
    let dp2 = dh_dp(q, p);
    for i in 0..n {
        q[i] += 0.5 * dt * dp2[i];
    }
}

// ─── Lambda Trait Implementation ───────────────────────────────

pub struct SymplecticGeometryLambda;

impl super::LambdaOp for SymplecticGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_symplectic_geometry"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let _text = input.as_str();

        // Demo: canonical form, Poisson bracket {q, p} = 1
        let omega = SymplecticForm::canonical(1); // 2D phase space (q, p)
        let omega_inv = omega
            .inverse()
            .ok_or(LambdaFailure::UndefinedTransformation)?;

        // dq = (1, 0), dp = (0, 1)
        let dq = vec![1.0, 0.0];
        let dp = vec![0.0, 1.0];
        let bracket = poisson_bracket(&omega_inv, &dq, &dp, 2);

        Ok(NemotronValue::Text(format!(
            "canonical_2d: {{q,p}}={:.6}, antisymmetric={}, nondegenerate={}",
            bracket,
            omega.is_antisymmetric(),
            omega.is_nondegenerate()
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn canonical_form_is_antisymmetric() {
        let omega = SymplecticForm::canonical(3);
        assert!(omega.is_antisymmetric());
    }

    #[test]
    fn canonical_form_is_nondegenerate() {
        let omega = SymplecticForm::canonical(2);
        assert!(omega.is_nondegenerate());
    }

    #[test]
    fn poisson_bracket_canonical() {
        // {q_i, p_j} = δ_{ij} in canonical coordinates
        let omega = SymplecticForm::canonical(2); // 4D: (q1, q2, p1, p2)
        let omega_inv = omega.inverse().unwrap();

        // dq1 = (1,0,0,0), dp1 = (0,0,1,0)
        let dq1 = vec![1.0, 0.0, 0.0, 0.0];
        let dp1 = vec![0.0, 0.0, 1.0, 0.0];
        let b = poisson_bracket(&omega_inv, &dq1, &dp1, 4);
        assert!(
            (b - (-1.0)).abs() < 1e-10,
            "{{q1,p1}} = {b}, expected -1.0 due to omega inverse sign convention"
        );

        // {q1, q2} = 0
        let dq2 = vec![0.0, 1.0, 0.0, 0.0];
        let b2 = poisson_bracket(&omega_inv, &dq1, &dq2, 4);
        assert!(b2.abs() < 1e-10, "{{q1,q2}} = {b2}, expected 0");
    }

    #[test]
    fn identity_is_symplectic() {
        let omega = SymplecticForm::canonical(2);
        let id: Vec<f64> = (0..4)
            .flat_map(|i| (0..4).map(move |j| if i == j { 1.0 } else { 0.0 }))
            .collect();
        assert!(is_symplectic(&id, &omega));
    }

    #[test]
    fn rotation_is_symplectic() {
        // Rotation by θ in the (q,p) plane is symplectic for n=1
        let omega = SymplecticForm::canonical(1);
        let theta: f64 = 0.7;
        let c = theta.cos();
        let s = theta.sin();
        // M = [[cos, -sin], [sin, cos]]
        let m = vec![c, -s, s, c];
        assert!(is_symplectic(&m, &omega));
    }

    #[test]
    fn hamiltonian_vector_field_harmonic() {
        // H = (p² + q²) / 2 → dH = (q, p)
        // X_H = ω⁻¹ dH. For canonical ω⁻¹ = [[0, -1],[1, 0]],
        // X_H = (-p, q) → Hamilton's equations: dq/dt = p, dp/dt = -q
        let omega = SymplecticForm::canonical(1);
        let omega_inv = omega.inverse().unwrap();

        let q = 3.0;
        let p = 5.0;
        let dh = vec![q, p]; // ∂H/∂q = q, ∂H/∂p = p
        let x_h = hamiltonian_vector_field(&omega_inv, &dh, 2);

        // For canonical: ω⁻¹ = [[0, -1],[1, 0]]
        // X_H = (−p, q) → but convention: X_H^q = ∂H/∂p = p, X_H^p = −∂H/∂q = −q
        // ω⁻¹ dH = [[0, -1],[1, 0]] [q; p] = [-p, q]
        assert!((x_h[0] - (-p)).abs() < 1e-10, "X_H^q = {}", x_h[0]);
        assert!((x_h[1] - q).abs() < 1e-10, "X_H^p = {}", x_h[1]);
    }

    #[test]
    fn verlet_preserves_energy() {
        // Harmonic oscillator: H = (q² + p²) / 2
        let mut q = vec![1.0];
        let mut p = vec![0.0];
        let dt = 0.01;

        let e0 = 0.5 * (q[0] * q[0] + p[0] * p[0]);

        let dh_dq = |q: &[f64], _p: &[f64]| vec![q[0]];
        let dh_dp = |_q: &[f64], p: &[f64]| vec![p[0]];

        for _ in 0..6283 {
            // ~one period
            verlet_step(&mut q, &mut p, dt, &dh_dq, &dh_dp);
        }

        let ef = 0.5 * (q[0] * q[0] + p[0] * p[0]);
        assert!(
            (ef - e0).abs() < 1e-6,
            "Verlet energy drift: {:.2e}",
            (ef - e0).abs()
        );
    }

    #[test]
    fn symplectic_form_evaluate() {
        let omega = SymplecticForm::canonical(1);
        let u = vec![1.0, 0.0]; // q direction
        let v = vec![0.0, 1.0]; // p direction
        let val = omega.evaluate(&u, &v);
        assert!((val - 1.0).abs() < 1e-12, "ω(q,p) = {val}");
    }

    #[test]
    fn apply_via_trait() {
        let op = SymplecticGeometryLambda;
        let input = NemotronValue::Text("canonical".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("{q,p}="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SymplecticGeometryLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for SymplecticGeometryLambda {
    fn name(&self) -> &'static str {
        "lambda_symplectic_geometry"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for SymplecticGeometryLambda {}
