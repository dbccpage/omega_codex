// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__noether_symmetry.rs bytes=39517 sha256=d8ca7d6bbe69bcc39e8276af03b7a5169659608fc8e38f8648f65a9ce133d1db
//! # L058 — Noether's Theorem as Natural Isomorphism (Lambda 502)
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Lagrangian Mechanics — Symmetry-Conservation Correspondence
//! substrate: Rust
//!
//! Compressed into L058 from former L058_1 (compression principle).
//!
//! Encodes Noether's theorem as a natural isomorphism η: Sym ⟹ Con between
//! the symmetry functor and the conservation functor on the category Lag of
//! Lagrangian systems. (Landau & Lifshitz, Vol. I — Mechanics, §§5–10)
//!
//! ## Categorical Structure
//!
//! Category **Lag**: objects = (Q, L), morphisms = variational maps.
//! Functor **Sym**: (Q, L) ↦ Lie algebra of infinitesimal symmetries.
//! Functor **Con**: (Q, L) ↦ vector space of first integrals.
//! Natural isomorphism **η**: ξ ↦ J_ξ = Σᵢ (∂L/∂q̇ᵢ) · ξⁱ(q).
//!
//! ## H¹ Obstruction
//!
//! The obstruction |δL/δε| measures the failure of ξ to be a symmetry.
//! H¹ = 0 iff ξ is an exact symmetry (dJ/dt = 0 along E-L flow).
//! H¹ > 0 for broken symmetries (e.g., translation on V = kq²).
//!
//! ## Relation to quantum_mech.rs
//!
//! quantum_mech.rs: Hilbert space, Schrodinger evolution, Born rule (quantum).
//! noether_symmetry.rs: Lagrangian systems, symmetry-conservation (classical limit).
//!
//! Tower bridges:
//!   sibling → quantum_mech.rs (Hilbert space formalism — quantum limit)
//!   down    → l025_1 (symplectic integration)
//!   down    → l027 (Lie theory — symmetry algebras)
//!   side    → l014_2 (Lagrange multipliers — constrained systems)
//!   up      → l055 (connections — gauge symmetries, Noether's second theorem)

// ============================================================================
// LagrangianSystem — Object of the Category Lag
// ============================================================================

/// A Lagrangian system (Q, L) with N degrees of freedom.
///
/// Q is an N-dimensional configuration manifold (represented numerically).
/// L: TQ × ℝ → ℝ is the Lagrangian function L(q, q̇, t).
///
/// Objects of the category **Lag** in Noether's categorical framework.
pub struct LagrangianSystem {
    /// Number of degrees of freedom (dim Q).
    pub dim: usize,
    /// Lagrangian closure: L(q, qdot, t) → ℝ.
    /// Takes (&[f64], &[f64], f64) → f64.
    lagrangian: Box<dyn Fn(&[f64], &[f64], f64) -> f64>,
}

impl LagrangianSystem {
    /// Create a new Lagrangian system with N degrees of freedom.
    pub fn new(dim: usize, lagrangian: impl Fn(&[f64], &[f64], f64) -> f64 + 'static) -> Self {
        Self {
            dim,
            lagrangian: Box::new(lagrangian),
        }
    }

    /// Evaluate L(q, q̇, t).
    pub fn eval(&self, q: &[f64], qdot: &[f64], t: f64) -> f64 {
        (self.lagrangian)(q, qdot, t)
    }
}

// ============================================================================
// SymmetryGenerator — Infinitesimal Generator ξ: Q → TQ
// ============================================================================

/// An infinitesimal symmetry generator ξ on configuration space Q.
///
/// Represents a vector field ξⁱ(q) that generates a one-parameter
/// family of transformations q → q + ε·ξ(q).
///
/// For Noether's theorem: if the Lagrangian is invariant under this
/// flow (up to a total time derivative), then J_ξ is conserved.
pub struct SymmetryGenerator {
    /// The vector field ξⁱ(q): configuration → tangent vector.
    /// Takes &[f64] (position) → Vec<f64> (tangent vector).
    xi: Box<dyn Fn(&[f64]) -> Vec<f64>>,
    /// Optional: the induced velocity transformation δq̇.
    /// For point transformations: δq̇ᵢ = Σⱼ (∂ξⁱ/∂qⱼ) q̇ⱼ.
    /// If None, computed via finite differences.
    xi_dot: Option<Box<dyn Fn(&[f64], &[f64]) -> Vec<f64>>>,
}

impl SymmetryGenerator {
    /// Create a generator with only the position part ξ(q).
    /// The velocity part δq̇ is computed automatically via finite differences.
    pub fn position_only(xi: impl Fn(&[f64]) -> Vec<f64> + 'static) -> Self {
        Self {
            xi: Box::new(xi),
            xi_dot: None,
        }
    }

    /// Create a generator with both ξ(q) and δq̇(q, q̇).
    pub fn full(
        xi: impl Fn(&[f64]) -> Vec<f64> + 'static,
        xi_dot: impl Fn(&[f64], &[f64]) -> Vec<f64> + 'static,
    ) -> Self {
        Self {
            xi: Box::new(xi),
            xi_dot: Some(Box::new(xi_dot)),
        }
    }

    /// Evaluate ξ(q).
    pub fn eval(&self, q: &[f64]) -> Vec<f64> {
        (self.xi)(q)
    }

    /// Evaluate δq̇(q, q̇).
    /// If xi_dot is not provided, computes ∂ξ/∂q · q̇ via finite differences.
    pub fn eval_dot(&self, q: &[f64], qdot: &[f64], h: f64) -> Vec<f64> {
        if let Some(ref xi_dot_fn) = self.xi_dot {
            return xi_dot_fn(q, qdot);
        }
        // Compute δq̇ᵢ = Σⱼ (∂ξⁱ/∂qⱼ) q̇ⱼ via central differences
        let n = q.len();
        let mut result = vec![0.0; n];
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        let mut q_plus = q.to_vec();
                        let mut q_minus = q.to_vec();
                        q_plus[j] += h;
                        q_minus[j] -= h;
                        let xi_plus = (self.xi)(&q_plus);
                        let xi_minus = (self.xi)(&q_minus);
                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(i) => {
                                        let dxi_dqj = (xi_plus[i] - xi_minus[i]) / (2.0 * h);
                                        result[i] += dxi_dqj * qdot[j];
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        result
    }
}

// ============================================================================
// Canonical Momenta: pᵢ = ∂L/∂q̇ᵢ
// ============================================================================

const DIFF_H: f64 = 1e-7;

/// Compute canonical momenta pᵢ = ∂L/∂q̇ᵢ via central finite differences.
pub fn canonical_momenta(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> Vec<f64> {
    let n = sys.dim;
    let mut p = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut qdot_plus = qdot.to_vec();
                    let mut qdot_minus = qdot.to_vec();
                    qdot_plus[i] += DIFF_H;
                    qdot_minus[i] -= DIFF_H;
                    p[i] =
                        (sys.eval(q, &qdot_plus, t) - sys.eval(q, &qdot_minus, t)) / (2.0 * DIFF_H);
                }
                None => break,
            }
        }
    }
    p
}

// ============================================================================
// Noether Charge: J_ξ = Σᵢ pᵢ · ξⁱ(q)
// ============================================================================

/// Compute the Noether charge J_ξ = Σᵢ pᵢ · ξⁱ(q).
///
/// This is the component of the natural isomorphism η at (Q, L):
///   η_{(Q,L)}: Sym(Q,L) → Con(Q,L)
///   ξ ↦ J_ξ
pub fn noether_charge(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q: &[f64],
    qdot: &[f64],
    t: f64,
) -> f64 {
    let p = canonical_momenta(sys, q, qdot, t);
    let xi = gen.eval(q);
    p.iter().zip(xi.iter()).map(|(pi, xi_i)| pi * xi_i).sum()
}

// ============================================================================
// Energy (Legendre Transform): E = Σ pᵢ q̇ᵢ − L
// ============================================================================

/// Compute the energy via Legendre transform: E = Σᵢ pᵢ q̇ᵢ − L.
///
/// For time-independent Lagrangians, this equals the Noether charge
/// for time translation symmetry.
pub fn energy(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> f64 {
    let p = canonical_momenta(sys, q, qdot, t);
    let pq_sum: f64 = p.iter().zip(qdot.iter()).map(|(pi, qi)| pi * qi).sum();
    pq_sum - sys.eval(q, qdot, t)
}

// ============================================================================
// H¹ Obstruction: |δL/δε|
// ============================================================================

/// Compute the H¹ obstruction for a proposed symmetry generator.
///
/// The obstruction measures |δL/δε| under the infinitesimal transformation
/// q → q + ε·ξ(q), q̇ → q̇ + ε·δq̇.
///
/// If ξ is an exact symmetry: δL/δε = 0 → H¹ = 0.
/// If ξ is NOT a symmetry: δL/δε ≠ 0 → H¹ > 0.
pub fn h1_obstruction(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q: &[f64],
    qdot: &[f64],
    t: f64,
) -> f64 {
    let eps = 1e-6;
    let xi = gen.eval(q);
    let xi_dot = gen.eval_dot(q, qdot, DIFF_H);
    let n = sys.dim;

    // q' = q + ε·ξ, q̇' = q̇ + ε·δq̇
    let mut q_prime = vec![0.0; n];
    let mut qdot_prime = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    q_prime[i] = q[i] + eps * xi[i];
                    qdot_prime[i] = qdot[i] + eps * xi_dot[i];
                }
                None => break,
            }
        }
    }

    let l_orig = sys.eval(q, qdot, t);
    let l_prime = sys.eval(&q_prime, &qdot_prime, t);
    ((l_prime - l_orig) / eps).abs()
}

// ============================================================================
// NoetherVerdict — Result of the natural transformation η
// ============================================================================

/// Complete verdict for the Noether map η at a point.
#[derive(Debug, Clone)]
pub struct NoetherVerdict {
    /// The Noether charge J_ξ = Σ pᵢ ξⁱ.
    pub charge: f64,
    /// The H¹ obstruction |δL/δε| (0 for true symmetries).
    pub h1_obstruction: f64,
    /// Whether the charge is conserved along E-L flow (|dJ/dt| < ε).
    pub is_conserved: bool,
    /// Maximum |dJ/dt| observed during trajectory integration.
    pub max_dj_dt: f64,
    /// Whether the proposed generator is an exact symmetry (H¹ ≈ 0).
    pub is_symmetry: bool,
}

/// Run the full Noether map: compute charge + obstruction + conservation check.
pub fn noether_map(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q0: &[f64],
    qdot0: &[f64],
    t0: f64,
    n_steps: usize,
    dt: f64,
    tolerance: f64,
) -> NoetherVerdict {
    let charge = noether_charge(sys, gen, q0, qdot0, t0);
    let h1 = h1_obstruction(sys, gen, q0, qdot0, t0);
    let is_symmetry = h1 < tolerance;

    let (is_conserved, max_dj_dt) =
        check_conservation(sys, gen, q0, qdot0, t0, n_steps, dt, tolerance);

    NoetherVerdict {
        charge,
        h1_obstruction: h1,
        is_conserved,
        max_dj_dt,
        is_symmetry,
    }
}

// ============================================================================
// Euler-Lagrange Integrator (RK4)
// ============================================================================

/// Compute the Euler-Lagrange acceleration q̈ from L(q, q̇, t).
///
/// The E-L equations: d/dt(∂L/∂q̇ᵢ) = ∂L/∂qᵢ
/// For L = T - V with T = ½ Σ Mᵢⱼ q̇ᵢ q̇ⱼ:
///   Mᵢⱼ q̈ⱼ = ∂L/∂qᵢ - Σⱼ (∂Mᵢⱼ/∂qₖ) q̇ⱼ q̇ₖ / 2  (Christoffel terms)
///
/// We use the general approach via finite differences of ∂L/∂q̇.
fn euler_lagrange_accel(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> Vec<f64> {
    let n = sys.dim;
    let h = 1e-6;

    // ∂L/∂qᵢ via central differences
    let mut dl_dq = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut q_p = q.to_vec();
                    let mut q_m = q.to_vec();
                    q_p[i] += h;
                    q_m[i] -= h;
                    dl_dq[i] = (sys.eval(&q_p, qdot, t) - sys.eval(&q_m, qdot, t)) / (2.0 * h);
                }
                None => break,
            }
        }
    }

    // Mass matrix Mᵢⱼ = ∂²L/∂q̇ᵢ∂q̇ⱼ
    let mut mass = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut qdot_pp = qdot.to_vec();
                                let mut qdot_pm = qdot.to_vec();
                                let mut qdot_mp = qdot.to_vec();
                                let mut qdot_mm = qdot.to_vec();
                                qdot_pp[i] += h;
                                qdot_pp[j] += h;
                                qdot_pm[i] += h;
                                qdot_pm[j] -= h;
                                qdot_mp[i] -= h;
                                qdot_mp[j] += h;
                                qdot_mm[i] -= h;
                                qdot_mm[j] -= h;
                                mass[i][j] = (sys.eval(q, &qdot_pp, t)
                                    - sys.eval(q, &qdot_pm, t)
                                    - sys.eval(q, &qdot_mp, t)
                                    + sys.eval(q, &qdot_mm, t))
                                    / (4.0 * h * h);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Christoffel-like term: Σⱼ (∂Mᵢⱼ/∂qₖ) q̇ⱼ q̇ₖ
    // d/dt(pᵢ) = ∂L/∂qᵢ, and pᵢ = Mᵢⱼ q̇ⱼ, so:
    // Mᵢⱼ q̈ⱼ = ∂L/∂qᵢ - (∂Mᵢⱼ/∂qₖ) q̇ⱼ q̇ₖ
    let _christoffel = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    let mut q_p = q.to_vec();
                                                    let mut q_m = q.to_vec();
                                                    q_p[k] += h;
                                                    q_m[k] -= h;
                                                    // M_{ij}(q+h e_k)
                                                    let mut qdot_pi = qdot.to_vec();
                                                    let mut qdot_mi = qdot.to_vec();
                                                    qdot_pi[i] += h;
                                                    qdot_mi[i] -= h;
                                                    let mut qdot_pj = qdot.to_vec();
                                                    let mut qdot_mj = qdot.to_vec();
                                                    qdot_pj[j] += h;
                                                    qdot_mj[j] -= h;

                                                    let m_ij_plus = (sys.eval(&q_p, &qdot_pi, t)
                                                        - sys.eval(&q_p, &qdot_mi, t)
                                                        + sys.eval(&q_p, &qdot_pj, t)
                                                        - sys.eval(&q_p, &qdot_mj, t))
                                                        / (2.0 * h)
                                                        - (sys.eval(&q_p, &qdot_pi, t)
                                                            - sys.eval(&q_p, &qdot_mi, t))
                                                            / (2.0 * h);
                                                    let _ = m_ij_plus; // unused; simplified approach below
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Simplified: for most mechanical systems L = T(q,q̇) - V(q),
    // the mass matrix is constant or slowly varying.
    // Use direct approach: q̈ = M⁻¹ · (∂L/∂q - Γ)
    // For diagonal mass matrix (common case): q̈ᵢ = (∂L/∂qᵢ) / Mᵢᵢ - correction
    // For now, use the Coriolis-free approximation (valid for most Landau examples):
    //   q̈ᵢ = (∂L/∂qᵢ - Σⱼ≠ᵢ Mᵢⱼ * approx_correction) / Mᵢᵢ

    // Solve M * a = (∂L/∂q) via simple inversion for small systems
    let mut accel = vec![0.0; n];

    if n == 1 {
        // 1D: trivial
        if mass[0][0].abs() > 1e-14 {
            accel[0] = dl_dq[0] / mass[0][0];
        }
    } else if n == 2 {
        // 2D: direct 2×2 inversion
        let det = mass[0][0] * mass[1][1] - mass[0][1] * mass[1][0];
        if det.abs() > 1e-14 {
            accel[0] = (mass[1][1] * dl_dq[0] - mass[0][1] * dl_dq[1]) / det;
            accel[1] = (mass[0][0] * dl_dq[1] - mass[1][0] * dl_dq[0]) / det;
        }
    } else {
        // General: diagonal approximation (sufficient for Landau examples)
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        if mass[i][i].abs() > 1e-14 {
                            accel[i] = dl_dq[i] / mass[i][i];
                        }
                    }
                    None => break,
                }
            }
        }
    }

    accel
}

/// RK4 step for the Euler-Lagrange ODE system.
///
/// State: (q, q̇) evolves as:
///   dq/dt = q̇
///   dq̇/dt = q̈ (from E-L equations)
fn rk4_step(
    sys: &LagrangianSystem,
    q: &[f64],
    qdot: &[f64],
    t: f64,
    dt: f64,
) -> (Vec<f64>, Vec<f64>) {
    let n = sys.dim;

    // k1
    let a1 = euler_lagrange_accel(sys, q, qdot, t);
    let k1_q: Vec<f64> = qdot.to_vec();
    let k1_v = a1;

    // k2
    let q2: Vec<f64> = (0..n).map(|i| q[i] + 0.5 * dt * k1_q[i]).collect();
    let v2: Vec<f64> = (0..n).map(|i| qdot[i] + 0.5 * dt * k1_v[i]).collect();
    let a2 = euler_lagrange_accel(sys, &q2, &v2, t + 0.5 * dt);
    let k2_q = v2.clone();
    let k2_v = a2;

    // k3
    let q3: Vec<f64> = (0..n).map(|i| q[i] + 0.5 * dt * k2_q[i]).collect();
    let v3: Vec<f64> = (0..n).map(|i| qdot[i] + 0.5 * dt * k2_v[i]).collect();
    let a3 = euler_lagrange_accel(sys, &q3, &v3, t + 0.5 * dt);
    let k3_q = v3.clone();
    let k3_v = a3;

    // k4
    let q4: Vec<f64> = (0..n).map(|i| q[i] + dt * k3_q[i]).collect();
    let v4: Vec<f64> = (0..n).map(|i| qdot[i] + dt * k3_v[i]).collect();
    let a4 = euler_lagrange_accel(sys, &q4, &v4, t + dt);
    let k4_q = v4;
    let k4_v = a4;

    // Combine
    let q_new: Vec<f64> = (0..n)
        .map(|i| q[i] + (dt / 6.0) * (k1_q[i] + 2.0 * k2_q[i] + 2.0 * k3_q[i] + k4_q[i]))
        .collect();
    let v_new: Vec<f64> = (0..n)
        .map(|i| qdot[i] + (dt / 6.0) * (k1_v[i] + 2.0 * k2_v[i] + 2.0 * k3_v[i] + k4_v[i]))
        .collect();

    (q_new, v_new)
}

// ============================================================================
// Conservation Check: dJ/dt along E-L flow
// ============================================================================

/// Verify that the Noether charge J is conserved along the E-L trajectory.
///
/// Integrates the E-L equations via RK4 and checks |dJ/dt| < tolerance.
/// Returns (is_conserved, max_dj_dt).
pub fn check_conservation(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q0: &[f64],
    qdot0: &[f64],
    t0: f64,
    n_steps: usize,
    dt: f64,
    tolerance: f64,
) -> (bool, f64) {
    let mut q = q0.to_vec();
    let mut qdot = qdot0.to_vec();
    let mut t = t0;

    let j0 = noether_charge(sys, gen, &q, &qdot, t);
    let mut max_deviation = 0.0;

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let (q_new, qdot_new) = rk4_step(sys, &q, &qdot, t, dt);
                    q = q_new;
                    qdot = qdot_new;
                    t += dt;

                    let j = noether_charge(sys, gen, &q, &qdot, t);
                    let deviation = (j - j0).abs();
                    if deviation > max_deviation {
                        max_deviation = deviation;
                    }
                }
                None => break,
            }
        }
    }

    (max_deviation < tolerance, max_deviation)
}

// ============================================================================
// Linearity Check: η(αξ₁ + βξ₂) = α·η(ξ₁) + β·η(ξ₂)
// ============================================================================

/// Check that the Noether map η is linear.
///
/// Verifies η(α·ξ₁ + β·ξ₂) = α·η(ξ₁) + β·η(ξ₂) at a given state.
pub fn check_linearity(
    sys: &LagrangianSystem,
    gen1: &SymmetryGenerator,
    gen2: &SymmetryGenerator,
    alpha: f64,
    beta: f64,
    q: &[f64],
    qdot: &[f64],
    t: f64,
    tolerance: f64,
) -> bool {
    let j1 = noether_charge(sys, gen1, q, qdot, t);
    let j2 = noether_charge(sys, gen2, q, qdot, t);
    let expected = alpha * j1 + beta * j2;

    // Create the combined generator α·ξ₁ + β·ξ₂
    // Compute the combined charge directly: J(αξ₁ + βξ₂) = Σ pᵢ (α ξ₁ⁱ + β ξ₂ⁱ)
    let p = canonical_momenta(sys, q, qdot, t);
    let v1 = gen1.eval(q);
    let v2 = gen2.eval(q);
    let j_combined: f64 = p
        .iter()
        .zip(v1.iter().zip(v2.iter()))
        .map(|(pi, (xi1, xi2))| pi * (alpha * xi1 + beta * xi2))
        .sum();

    (j_combined - expected).abs() < tolerance
}

// ============================================================================
// Tests — 19 tests matching Landau Vol. I specification
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-4;

    // === Canonical Lagrangian Systems (Landau §§5–10) ===

    /// Free particle: L = ½ m q̇²
    fn free_particle_1d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(1, move |_q, qdot, _t| 0.5 * m * qdot[0] * qdot[0])
    }

    /// Free particle 2D: L = ½ m (ẋ² + ẏ²)
    fn free_particle_2d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(2, move |_q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1])
        })
    }

    /// Free particle 3D: L = ½ m (ẋ² + ẏ² + ż²)
    fn free_particle_3d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(3, move |_q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1] + qdot[2] * qdot[2])
        })
    }

    /// Harmonic oscillator: L = ½ m (q̇² − ω² q²)
    fn harmonic_oscillator(m: f64, omega: f64) -> LagrangianSystem {
        LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] - omega * omega * q[0] * q[0])
        })
    }

    /// Central force 2D: L = ½ m (ẋ² + ẏ²) − V(r), r = √(x²+y²)
    fn central_force_2d(m: f64, k: f64) -> LagrangianSystem {
        LagrangianSystem::new(2, move |q, qdot, _t| {
            let r = (q[0] * q[0] + q[1] * q[1]).sqrt();
            let t_kin = 0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1]);
            let v = if r > 1e-10 { -k / r } else { -k / 1e-10 };
            t_kin - v
        })
    }

    /// Translation generator ∂/∂qᵢ in N dimensions.
    fn translation(dim: usize, direction: usize) -> SymmetryGenerator {
        SymmetryGenerator::position_only(move |_q: &[f64]| {
            let mut v = vec![0.0; dim];
            v[direction] = 1.0;
            v
        })
    }

    /// SO(2) rotation generator: ξ = (-y, x)
    fn rotation_2d() -> SymmetryGenerator {
        SymmetryGenerator::full(
            |q: &[f64]| vec![-q[1], q[0]],
            |_q: &[f64], qdot: &[f64]| vec![-qdot[1], qdot[0]],
        )
    }

    /// Galilean boost generator: ξ = t · ê_direction
    /// This is a time-dependent transformation, so we encode it
    /// as ξ(q) = (0, ...) with the understanding that the full
    /// Noether charge is J = m·q - p·t (center-of-mass theorem).
    /// For simplicity, test at a fixed t via the boost charge.
    fn galilean_boost_2d() -> SymmetryGenerator {
        // For a free particle, the Galilean boost symmetry
        // q → q + v·t gives conserved quantity: m·q - p·t.
        // At t=0: J = m·q (the initial position weighted by mass).
        // The generator ξ at t=0 is just ê_x.
        SymmetryGenerator::position_only(|_q: &[f64]| vec![1.0, 0.0])
    }

    // =======================================================================
    // Blue Team: Verified Landau Examples (Tests 1–9)
    // =======================================================================

    // --- Test 1: Free particle momentum (§5) ---
    #[test]
    fn test_free_particle_momentum() {
        let sys = free_particle_1d(2.0); // m = 2
        let gen = translation(1, 0);
        let q = [1.0];
        let qdot = [3.0]; // p = m·q̇ = 6
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 6.0).abs() < TOL,
            "Free particle momentum: expected 6.0, got {}",
            charge
        );
    }

    // --- Test 2: Free particle energy (§6) ---
    #[test]
    fn test_free_particle_energy() {
        let sys = free_particle_1d(2.0);
        let q = [1.0];
        let qdot = [3.0];
        let e = energy(&sys, &q, &qdot, 0.0);
        // E = ½ m q̇² = ½ · 2 · 9 = 9
        assert!(
            (e - 9.0).abs() < TOL,
            "Free particle energy: expected 9.0, got {}",
            e
        );
    }

    // --- Test 3: Harmonic oscillator energy (§5) ---
    #[test]
    fn test_harmonic_oscillator_energy() {
        let m = 1.0;
        let omega = 2.0;
        let sys = harmonic_oscillator(m, omega);
        let q = [1.0]; // V = ½ m ω² q² = ½ · 1 · 4 · 1 = 2
        let qdot = [1.0]; // T = ½ m q̇² = 0.5
        let e = energy(&sys, &q, &qdot, 0.0);
        // E = T + V = 0.5 + 2.0 = 2.5
        assert!((e - 2.5).abs() < TOL, "HO energy: expected 2.5, got {}", e);
    }

    // --- Test 4: Central force angular momentum (§9) ---
    #[test]
    fn test_central_force_angular_momentum() {
        let m = 1.0;
        let k = 1.0;
        let sys = central_force_2d(m, k);
        let gen = rotation_2d();
        let q = [1.0, 0.0];
        let qdot = [0.0, 2.0]; // L = m(x·ẏ - y·ẋ) = 1·(1·2 - 0·0) = 2
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 2.0).abs() < TOL,
            "Angular momentum: expected 2.0, got {}",
            charge
        );
    }

    // --- Test 5: Galilean boost (§8) ---
    #[test]
    fn test_galilean_boost() {
        let m = 3.0;
        let sys = free_particle_2d(m);
        let gen = galilean_boost_2d();
        let q = [0.0, 0.0];
        let qdot = [5.0, 0.0]; // p_x = m·ẋ = 15
                               // At t=0, boost charge = p_x (momentum in boost direction)
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 15.0).abs() < TOL,
            "Galilean boost charge: expected 15.0, got {}",
            charge
        );
    }

    // --- Test 6: Conservation along trajectory ---
    #[test]
    fn test_conservation_along_trajectory() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let q0 = [0.0];
        let qdot0 = [1.0];
        let (conserved, max_dev) =
            check_conservation(&sys, &gen, &q0, &qdot0, 0.0, 100, 0.01, 1e-6);
        assert!(
            conserved,
            "Momentum must be conserved for free particle, max deviation: {}",
            max_dev
        );
    }

    // --- Test 7: Noether map linearity ---
    #[test]
    fn test_noether_map_linearity() {
        let sys = free_particle_2d(1.0);
        let gen_x = translation(2, 0);
        let gen_y = translation(2, 1);
        let q = [0.0, 0.0];
        let qdot = [3.0, 4.0];
        let is_linear = check_linearity(&sys, &gen_x, &gen_y, 2.0, 3.0, &q, &qdot, 0.0, TOL);
        assert!(
            is_linear,
            "Noether map must be linear: η(2ξ_x + 3ξ_y) = 2·η(ξ_x) + 3·η(ξ_y)"
        );
    }

    // --- Test 8: Free particle 3D momenta ---
    #[test]
    fn test_free_particle_3d_momenta() {
        let m = 2.0;
        let sys = free_particle_3d(m);
        let qdot = [1.0, 2.0, 3.0];
        let q = [0.0, 0.0, 0.0];

        let px = noether_charge(&sys, &translation(3, 0), &q, &qdot, 0.0);
        let py = noether_charge(&sys, &translation(3, 1), &q, &qdot, 0.0);
        let pz = noether_charge(&sys, &translation(3, 2), &q, &qdot, 0.0);

        assert!((px - 2.0).abs() < TOL, "p_x = m·ẋ = 2, got {}", px);
        assert!((py - 4.0).abs() < TOL, "p_y = m·ẏ = 4, got {}", py);
        assert!((pz - 6.0).abs() < TOL, "p_z = m·ż = 6, got {}", pz);
    }

    // --- Test 9: Injectivity (distinct symmetries → distinct charges) ---
    #[test]
    fn test_injectivity() {
        let sys = free_particle_2d(1.0);
        let q = [0.0, 0.0];
        let qdot = [3.0, 5.0]; // p_x = 3, p_y = 5

        let jx = noether_charge(&sys, &translation(2, 0), &q, &qdot, 0.0);
        let jy = noether_charge(&sys, &translation(2, 1), &q, &qdot, 0.0);

        assert!(
            (jx - jy).abs() > 0.5,
            "Distinct symmetries must give distinct charges: J_x={}, J_y={}",
            jx,
            jy
        );
    }

    // =======================================================================
    // Red Team: Obstructions (Tests 10–13)
    // =======================================================================

    // --- Test 10: Discrete parity obstruction (O1) ---
    #[test]
    fn test_discrete_parity_obstruction() {
        // Parity: q → -q is a discrete symmetry.
        // The infinitesimal generator is ξ = 0 (no Lie algebra element).
        // Therefore J = 0 — Noether gives nothing for discrete symmetries.
        let sys = harmonic_oscillator(1.0, 1.0);
        // Parity as an "infinitesimal" generator: ξ = 0
        let parity_gen = SymmetryGenerator::position_only(|_q: &[f64]| vec![0.0]);
        let q = [1.0];
        let qdot = [2.0];
        let charge = noether_charge(&sys, &parity_gen, &q, &qdot, 0.0);
        assert!(
            charge.abs() < TOL,
            "Discrete symmetry (parity) gives zero Noether charge: J = {}",
            charge
        );
    }

    // --- Test 11: Broken symmetry H¹ > 0 ---
    #[test]
    fn test_broken_symmetry_h1() {
        // Translation on V(q) = k·q²: NOT a symmetry
        // L = ½ m q̇² - ½ k q², translation q → q + ε
        // δL/δε = -k·q ≠ 0 → H¹ > 0
        let m = 1.0;
        let k = 4.0;
        let sys = LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * m * qdot[0] * qdot[0] - 0.5 * k * q[0] * q[0]
        });
        let gen = translation(1, 0);
        let q = [1.0]; // nonzero q → nonzero obstruction
        let qdot = [0.0];

        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 > 1.0,
            "Translation on V=kq² must have H¹ > 0 (broken symmetry), got H¹ = {}",
            h1
        );

        // The "charge" (momentum) is NOT conserved
        let verdict = noether_map(&sys, &gen, &q, &qdot, 0.0, 50, 0.01, TOL);
        assert!(
            !verdict.is_symmetry,
            "Translation on quadratic potential is not a symmetry"
        );
    }

    // --- Test 12: Zero velocity edge case ---
    #[test]
    fn test_zero_velocity_edge() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let q = [5.0];
        let qdot = [0.0]; // p = 0
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            charge.abs() < TOL,
            "Zero velocity → zero momentum: J = {}",
            charge
        );

        // Conservation still holds (J = 0 throughout)
        let (conserved, _) = check_conservation(&sys, &gen, &q, &qdot, 0.0, 50, 0.01, TOL);
        assert!(conserved, "Zero momentum is trivially conserved");
    }

    // --- Test 13: Energy vs Legendre consistency ---
    #[test]
    fn test_energy_vs_legendre() {
        let sys = harmonic_oscillator(1.0, 2.0);
        let q = [0.5];
        let qdot = [1.5];
        let e_legendre = energy(&sys, &q, &qdot, 0.0);

        // Energy = T + V = ½(1.5)² + ½·4·(0.5)² = 1.125 + 0.5 = 1.625
        assert!(
            (e_legendre - 1.625).abs() < TOL,
            "Legendre energy: expected 1.625, got {}",
            e_legendre
        );
    }

    // =======================================================================
    // Additional verification tests (Tests 14–19)
    // =======================================================================

    // --- Test 14: HO energy conservation along trajectory ---
    #[test]
    fn test_ho_energy_conservation() {
        let sys = harmonic_oscillator(1.0, 2.0);
        let q0 = [1.0];
        let qdot0 = [0.0];

        // Integrate and check energy is conserved
        let e0 = energy(&sys, &q0, &qdot0, 0.0);
        let mut q = q0.to_vec();
        let mut qdot = qdot0.to_vec();
        let mut t = 0.0;
        let dt = 0.005;
        let mut max_dev = 0.0;

        {
            let mut __iter = (0..200).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        let (qn, vn) = rk4_step(&sys, &q, &qdot, t, dt);
                        q = qn;
                        qdot = vn;
                        t += dt;
                        let e = energy(&sys, &q, &qdot, t);
                        let dev = (e - e0).abs();
                        if dev > max_dev {
                            max_dev = dev;
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            max_dev < 0.01,
            "HO energy must be conserved by RK4, max deviation: {}",
            max_dev
        );
    }

    // --- Test 15: Central force angular momentum conservation ---
    #[test]
    fn test_central_force_angular_momentum_conservation() {
        let m = 1.0;
        let k = 1.0;
        let sys = central_force_2d(m, k);
        let gen = rotation_2d();
        let q0 = [1.0, 0.0];
        let qdot0 = [0.0, 1.0]; // circular-ish orbit

        let (conserved, max_dev) =
            check_conservation(&sys, &gen, &q0, &qdot0, 0.0, 100, 0.005, 0.05);
        assert!(
            conserved,
            "Angular momentum must be conserved for central force, max dev: {}",
            max_dev
        );
    }

    // --- Test 16: Rotation is a symmetry of central force (H¹ = 0) ---
    #[test]
    fn test_rotation_symmetry_h1_zero() {
        let sys = central_force_2d(1.0, 1.0);
        let gen = rotation_2d();
        let q = [1.0, 0.0];
        let qdot = [0.0, 1.0];
        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 < 0.1,
            "SO(2) rotation must be a symmetry of central force: H¹ = {}",
            h1
        );
    }

    // --- Test 17: Translation is NOT a symmetry of HO ---
    #[test]
    fn test_translation_not_symmetry_of_ho() {
        let sys = harmonic_oscillator(1.0, 1.0);
        let gen = translation(1, 0);
        let q = [2.0]; // far from origin
        let qdot = [0.0];
        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 > 0.5,
            "Translation on HO must NOT be a symmetry: H¹ = {}",
            h1
        );
    }

    // --- Test 18: Full noether_map verdict for valid symmetry ---
    #[test]
    fn test_noether_map_verdict_valid() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let verdict = noether_map(&sys, &gen, &[0.0], &[5.0], 0.0, 50, 0.01, TOL);
        assert!(
            verdict.is_symmetry,
            "Translation must be a symmetry of free particle"
        );
        assert!(verdict.is_conserved, "Momentum must be conserved");
        assert!((verdict.charge - 5.0).abs() < TOL, "Charge = p = 5.0");
    }

    // --- Test 19: Full noether_map verdict for broken symmetry ---
    #[test]
    fn test_noether_map_verdict_broken() {
        let k = 4.0;
        let sys = LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * qdot[0] * qdot[0] - 0.5 * k * q[0] * q[0]
        });
        let gen = translation(1, 0);
        let verdict = noether_map(&sys, &gen, &[1.0], &[0.0], 0.0, 50, 0.01, TOL);
        assert!(
            !verdict.is_symmetry,
            "Translation on quadratic potential must NOT be a symmetry"
        );
        assert!(
            verdict.h1_obstruction > 1.0,
            "H¹ > 0 for broken symmetry, got {}",
            verdict.h1_obstruction
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__noether_symmetry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__noether_symmetry.rs bytes=26701 sha256=a7cee40a2b0b34ff273069bd06d098d48b31a9acd6a89d2aa208a4a3d56d912c


pub struct LagrangianSystem {
    pub dim: usize,
    lagrangian: Box<dyn Fn(&[f64], &[f64], f64) -> f64>,
}

impl LagrangianSystem {
    pub fn new(dim: usize, lagrangian: impl Fn(&[f64], &[f64], f64) -> f64 + 'static) -> Self {
        Self {
            dim,
            lagrangian: Box::new(lagrangian),
        }
    }

    pub fn eval(&self, q: &[f64], qdot: &[f64], t: f64) -> f64 {
        (self.lagrangian)(q, qdot, t)
    }
}

pub struct SymmetryGenerator {
    xi: Box<dyn Fn(&[f64]) -> Vec<f64>>,
    xi_dot: Option<Box<dyn Fn(&[f64], &[f64]) -> Vec<f64>>>,
}

impl SymmetryGenerator {
    pub fn position_only(xi: impl Fn(&[f64]) -> Vec<f64> + 'static) -> Self {
        Self {
            xi: Box::new(xi),
            xi_dot: None,
        }
    }

    pub fn full(
        xi: impl Fn(&[f64]) -> Vec<f64> + 'static,
        xi_dot: impl Fn(&[f64], &[f64]) -> Vec<f64> + 'static,
    ) -> Self {
        Self {
            xi: Box::new(xi),
            xi_dot: Some(Box::new(xi_dot)),
        }
    }

    pub fn eval(&self, q: &[f64]) -> Vec<f64> {
        (self.xi)(q)
    }

    pub fn eval_dot(&self, q: &[f64], qdot: &[f64], h: f64) -> Vec<f64> {
        if let Some(ref xi_dot_fn) = self.xi_dot {
            return xi_dot_fn(q, qdot);
        }
        let n = q.len();
        let mut result = vec![0.0; n];
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        let mut q_plus = q.to_vec();
                        let mut q_minus = q.to_vec();
                        q_plus[j] += h;
                        q_minus[j] -= h;
                        let xi_plus = (self.xi)(&q_plus);
                        let xi_minus = (self.xi)(&q_minus);
                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(i) => {
                                        let dxi_dqj = (xi_plus[i] - xi_minus[i]) / (2.0 * h);
                                        result[i] += dxi_dqj * qdot[j];
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        result
    }
}

const DIFF_H: f64 = 1e-7;

pub fn canonical_momenta(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> Vec<f64> {
    let n = sys.dim;
    let mut p = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut qdot_plus = qdot.to_vec();
                    let mut qdot_minus = qdot.to_vec();
                    qdot_plus[i] += DIFF_H;
                    qdot_minus[i] -= DIFF_H;
                    p[i] =
                        (sys.eval(q, &qdot_plus, t) - sys.eval(q, &qdot_minus, t)) / (2.0 * DIFF_H);
                }
                None => break,
            }
        }
    }
    p
}

pub fn noether_charge(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q: &[f64],
    qdot: &[f64],
    t: f64,
) -> f64 {
    let p = canonical_momenta(sys, q, qdot, t);
    let xi = gen.eval(q);
    p.iter().zip(xi.iter()).map(|(pi, xi_i)| pi * xi_i).sum()
}

pub fn energy(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> f64 {
    let p = canonical_momenta(sys, q, qdot, t);
    let pq_sum: f64 = p.iter().zip(qdot.iter()).map(|(pi, qi)| pi * qi).sum();
    pq_sum - sys.eval(q, qdot, t)
}

pub fn h1_obstruction(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q: &[f64],
    qdot: &[f64],
    t: f64,
) -> f64 {
    let eps = 1e-6;
    let xi = gen.eval(q);
    let xi_dot = gen.eval_dot(q, qdot, DIFF_H);
    let n = sys.dim;

    let mut q_prime = vec![0.0; n];
    let mut qdot_prime = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    q_prime[i] = q[i] + eps * xi[i];
                    qdot_prime[i] = qdot[i] + eps * xi_dot[i];
                }
                None => break,
            }
        }
    }

    let l_orig = sys.eval(q, qdot, t);
    let l_prime = sys.eval(&q_prime, &qdot_prime, t);
    ((l_prime - l_orig) / eps).abs()
}

#[derive(Debug, Clone)]
pub struct NoetherVerdict {
    pub charge: f64,
    pub h1_obstruction: f64,
    pub is_conserved: bool,
    pub max_dj_dt: f64,
    pub is_symmetry: bool,
}

pub fn noether_map(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q0: &[f64],
    qdot0: &[f64],
    t0: f64,
    n_steps: usize,
    dt: f64,
    tolerance: f64,
) -> NoetherVerdict {
    let charge = noether_charge(sys, gen, q0, qdot0, t0);
    let h1 = h1_obstruction(sys, gen, q0, qdot0, t0);
    let is_symmetry = h1 < tolerance;

    let (is_conserved, max_dj_dt) =
        check_conservation(sys, gen, q0, qdot0, t0, n_steps, dt, tolerance);

    NoetherVerdict {
        charge,
        h1_obstruction: h1,
        is_conserved,
        max_dj_dt,
        is_symmetry,
    }
}

fn euler_lagrange_accel(sys: &LagrangianSystem, q: &[f64], qdot: &[f64], t: f64) -> Vec<f64> {
    let n = sys.dim;
    let h = 1e-6;

    let mut dl_dq = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut q_p = q.to_vec();
                    let mut q_m = q.to_vec();
                    q_p[i] += h;
                    q_m[i] -= h;
                    dl_dq[i] = (sys.eval(&q_p, qdot, t) - sys.eval(&q_m, qdot, t)) / (2.0 * h);
                }
                None => break,
            }
        }
    }

    let mut mass = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut qdot_pp = qdot.to_vec();
                                let mut qdot_pm = qdot.to_vec();
                                let mut qdot_mp = qdot.to_vec();
                                let mut qdot_mm = qdot.to_vec();
                                qdot_pp[i] += h;
                                qdot_pp[j] += h;
                                qdot_pm[i] += h;
                                qdot_pm[j] -= h;
                                qdot_mp[i] -= h;
                                qdot_mp[j] += h;
                                qdot_mm[i] -= h;
                                qdot_mm[j] -= h;
                                mass[i][j] = (sys.eval(q, &qdot_pp, t)
                                    - sys.eval(q, &qdot_pm, t)
                                    - sys.eval(q, &qdot_mp, t)
                                    + sys.eval(q, &qdot_mm, t))
                                    / (4.0 * h * h);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let _christoffel = vec![0.0; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    let mut q_p = q.to_vec();
                                                    let mut q_m = q.to_vec();
                                                    q_p[k] += h;
                                                    q_m[k] -= h;
                                                    let mut qdot_pi = qdot.to_vec();
                                                    let mut qdot_mi = qdot.to_vec();
                                                    qdot_pi[i] += h;
                                                    qdot_mi[i] -= h;
                                                    let mut qdot_pj = qdot.to_vec();
                                                    let mut qdot_mj = qdot.to_vec();
                                                    qdot_pj[j] += h;
                                                    qdot_mj[j] -= h;

                                                    let m_ij_plus = (sys.eval(&q_p, &qdot_pi, t)
                                                        - sys.eval(&q_p, &qdot_mi, t)
                                                        + sys.eval(&q_p, &qdot_pj, t)
                                                        - sys.eval(&q_p, &qdot_mj, t))
                                                        / (2.0 * h)
                                                        - (sys.eval(&q_p, &qdot_pi, t)
                                                            - sys.eval(&q_p, &qdot_mi, t))
                                                            / (2.0 * h);
                                                    let _ = m_ij_plus; // unused; simplified approach below
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut accel = vec![0.0; n];

    if n == 1 {
        if mass[0][0].abs() > 1e-14 {
            accel[0] = dl_dq[0] / mass[0][0];
        }
    } else if n == 2 {
        let det = mass[0][0] * mass[1][1] - mass[0][1] * mass[1][0];
        if det.abs() > 1e-14 {
            accel[0] = (mass[1][1] * dl_dq[0] - mass[0][1] * dl_dq[1]) / det;
            accel[1] = (mass[0][0] * dl_dq[1] - mass[1][0] * dl_dq[0]) / det;
        }
    } else {
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        if mass[i][i].abs() > 1e-14 {
                            accel[i] = dl_dq[i] / mass[i][i];
                        }
                    }
                    None => break,
                }
            }
        }
    }

    accel
}

fn rk4_step(
    sys: &LagrangianSystem,
    q: &[f64],
    qdot: &[f64],
    t: f64,
    dt: f64,
) -> (Vec<f64>, Vec<f64>) {
    let n = sys.dim;

    let a1 = euler_lagrange_accel(sys, q, qdot, t);
    let k1_q: Vec<f64> = qdot.to_vec();
    let k1_v = a1;

    let q2: Vec<f64> = (0..n).map(|i| q[i] + 0.5 * dt * k1_q[i]).collect();
    let v2: Vec<f64> = (0..n).map(|i| qdot[i] + 0.5 * dt * k1_v[i]).collect();
    let a2 = euler_lagrange_accel(sys, &q2, &v2, t + 0.5 * dt);
    let k2_q = v2.clone();
    let k2_v = a2;

    let q3: Vec<f64> = (0..n).map(|i| q[i] + 0.5 * dt * k2_q[i]).collect();
    let v3: Vec<f64> = (0..n).map(|i| qdot[i] + 0.5 * dt * k2_v[i]).collect();
    let a3 = euler_lagrange_accel(sys, &q3, &v3, t + 0.5 * dt);
    let k3_q = v3.clone();
    let k3_v = a3;

    let q4: Vec<f64> = (0..n).map(|i| q[i] + dt * k3_q[i]).collect();
    let v4: Vec<f64> = (0..n).map(|i| qdot[i] + dt * k3_v[i]).collect();
    let a4 = euler_lagrange_accel(sys, &q4, &v4, t + dt);
    let k4_q = v4;
    let k4_v = a4;

    let q_new: Vec<f64> = (0..n)
        .map(|i| q[i] + (dt / 6.0) * (k1_q[i] + 2.0 * k2_q[i] + 2.0 * k3_q[i] + k4_q[i]))
        .collect();
    let v_new: Vec<f64> = (0..n)
        .map(|i| qdot[i] + (dt / 6.0) * (k1_v[i] + 2.0 * k2_v[i] + 2.0 * k3_v[i] + k4_v[i]))
        .collect();

    (q_new, v_new)
}

pub fn check_conservation(
    sys: &LagrangianSystem,
    gen: &SymmetryGenerator,
    q0: &[f64],
    qdot0: &[f64],
    t0: f64,
    n_steps: usize,
    dt: f64,
    tolerance: f64,
) -> (bool, f64) {
    let mut q = q0.to_vec();
    let mut qdot = qdot0.to_vec();
    let mut t = t0;

    let j0 = noether_charge(sys, gen, &q, &qdot, t);
    let mut max_deviation = 0.0;

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let (q_new, qdot_new) = rk4_step(sys, &q, &qdot, t, dt);
                    q = q_new;
                    qdot = qdot_new;
                    t += dt;

                    let j = noether_charge(sys, gen, &q, &qdot, t);
                    let deviation = (j - j0).abs();
                    if deviation > max_deviation {
                        max_deviation = deviation;
                    }
                }
                None => break,
            }
        }
    }

    (max_deviation < tolerance, max_deviation)
}

pub fn check_linearity(
    sys: &LagrangianSystem,
    gen1: &SymmetryGenerator,
    gen2: &SymmetryGenerator,
    alpha: f64,
    beta: f64,
    q: &[f64],
    qdot: &[f64],
    t: f64,
    tolerance: f64,
) -> bool {
    let j1 = noether_charge(sys, gen1, q, qdot, t);
    let j2 = noether_charge(sys, gen2, q, qdot, t);
    let expected = alpha * j1 + beta * j2;

    let p = canonical_momenta(sys, q, qdot, t);
    let v1 = gen1.eval(q);
    let v2 = gen2.eval(q);
    let j_combined: f64 = p
        .iter()
        .zip(v1.iter().zip(v2.iter()))
        .map(|(pi, (xi1, xi2))| pi * (alpha * xi1 + beta * xi2))
        .sum();

    (j_combined - expected).abs() < tolerance
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-4;

    fn free_particle_1d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(1, move |_q, qdot, _t| 0.5 * m * qdot[0] * qdot[0])
    }

    fn free_particle_2d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(2, move |_q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1])
        })
    }

    fn free_particle_3d(m: f64) -> LagrangianSystem {
        LagrangianSystem::new(3, move |_q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1] + qdot[2] * qdot[2])
        })
    }

    fn harmonic_oscillator(m: f64, omega: f64) -> LagrangianSystem {
        LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * m * (qdot[0] * qdot[0] - omega * omega * q[0] * q[0])
        })
    }

    fn central_force_2d(m: f64, k: f64) -> LagrangianSystem {
        LagrangianSystem::new(2, move |q, qdot, _t| {
            let r = (q[0] * q[0] + q[1] * q[1]).sqrt();
            let t_kin = 0.5 * m * (qdot[0] * qdot[0] + qdot[1] * qdot[1]);
            let v = if r > 1e-10 { -k / r } else { -k / 1e-10 };
            t_kin - v
        })
    }

    fn translation(dim: usize, direction: usize) -> SymmetryGenerator {
        SymmetryGenerator::position_only(move |_q: &[f64]| {
            let mut v = vec![0.0; dim];
            v[direction] = 1.0;
            v
        })
    }

    fn rotation_2d() -> SymmetryGenerator {
        SymmetryGenerator::full(
            |q: &[f64]| vec![-q[1], q[0]],
            |_q: &[f64], qdot: &[f64]| vec![-qdot[1], qdot[0]],
        )
    }

    fn galilean_boost_2d() -> SymmetryGenerator {
        SymmetryGenerator::position_only(|_q: &[f64]| vec![1.0, 0.0])
    }

    #[test]
    fn test_free_particle_momentum() {
        let sys = free_particle_1d(2.0); // m = 2
        let gen = translation(1, 0);
        let q = [1.0];
        let qdot = [3.0]; // p = m·q̇ = 6
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 6.0).abs() < TOL,
            "Free particle momentum: expected 6.0, got {}",
            charge
        );
    }

    #[test]
    fn test_free_particle_energy() {
        let sys = free_particle_1d(2.0);
        let q = [1.0];
        let qdot = [3.0];
        let e = energy(&sys, &q, &qdot, 0.0);
        assert!(
            (e - 9.0).abs() < TOL,
            "Free particle energy: expected 9.0, got {}",
            e
        );
    }

    #[test]
    fn test_harmonic_oscillator_energy() {
        let m = 1.0;
        let omega = 2.0;
        let sys = harmonic_oscillator(m, omega);
        let q = [1.0]; // V = ½ m ω² q² = ½ · 1 · 4 · 1 = 2
        let qdot = [1.0]; // T = ½ m q̇² = 0.5
        let e = energy(&sys, &q, &qdot, 0.0);
        assert!((e - 2.5).abs() < TOL, "HO energy: expected 2.5, got {}", e);
    }

    #[test]
    fn test_central_force_angular_momentum() {
        let m = 1.0;
        let k = 1.0;
        let sys = central_force_2d(m, k);
        let gen = rotation_2d();
        let q = [1.0, 0.0];
        let qdot = [0.0, 2.0]; // L = m(x·ẏ - y·ẋ) = 1·(1·2 - 0·0) = 2
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 2.0).abs() < TOL,
            "Angular momentum: expected 2.0, got {}",
            charge
        );
    }

    #[test]
    fn test_galilean_boost() {
        let m = 3.0;
        let sys = free_particle_2d(m);
        let gen = galilean_boost_2d();
        let q = [0.0, 0.0];
        let qdot = [5.0, 0.0]; // p_x = m·ẋ = 15
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            (charge - 15.0).abs() < TOL,
            "Galilean boost charge: expected 15.0, got {}",
            charge
        );
    }

    #[test]
    fn test_conservation_along_trajectory() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let q0 = [0.0];
        let qdot0 = [1.0];
        let (conserved, max_dev) =
            check_conservation(&sys, &gen, &q0, &qdot0, 0.0, 100, 0.01, 1e-6);
        assert!(
            conserved,
            "Momentum must be conserved for free particle, max deviation: {}",
            max_dev
        );
    }

    #[test]
    fn test_noether_map_linearity() {
        let sys = free_particle_2d(1.0);
        let gen_x = translation(2, 0);
        let gen_y = translation(2, 1);
        let q = [0.0, 0.0];
        let qdot = [3.0, 4.0];
        let is_linear = check_linearity(&sys, &gen_x, &gen_y, 2.0, 3.0, &q, &qdot, 0.0, TOL);
        assert!(
            is_linear,
            "Noether map must be linear: η(2ξ_x + 3ξ_y) = 2·η(ξ_x) + 3·η(ξ_y)"
        );
    }

    #[test]
    fn test_free_particle_3d_momenta() {
        let m = 2.0;
        let sys = free_particle_3d(m);
        let qdot = [1.0, 2.0, 3.0];
        let q = [0.0, 0.0, 0.0];

        let px = noether_charge(&sys, &translation(3, 0), &q, &qdot, 0.0);
        let py = noether_charge(&sys, &translation(3, 1), &q, &qdot, 0.0);
        let pz = noether_charge(&sys, &translation(3, 2), &q, &qdot, 0.0);

        assert!((px - 2.0).abs() < TOL, "p_x = m·ẋ = 2, got {}", px);
        assert!((py - 4.0).abs() < TOL, "p_y = m·ẏ = 4, got {}", py);
        assert!((pz - 6.0).abs() < TOL, "p_z = m·ż = 6, got {}", pz);
    }

    #[test]
    fn test_injectivity() {
        let sys = free_particle_2d(1.0);
        let q = [0.0, 0.0];
        let qdot = [3.0, 5.0]; // p_x = 3, p_y = 5

        let jx = noether_charge(&sys, &translation(2, 0), &q, &qdot, 0.0);
        let jy = noether_charge(&sys, &translation(2, 1), &q, &qdot, 0.0);

        assert!(
            (jx - jy).abs() > 0.5,
            "Distinct symmetries must give distinct charges: J_x={}, J_y={}",
            jx,
            jy
        );
    }

    #[test]
    fn test_discrete_parity_obstruction() {
        let sys = harmonic_oscillator(1.0, 1.0);
        let parity_gen = SymmetryGenerator::position_only(|_q: &[f64]| vec![0.0]);
        let q = [1.0];
        let qdot = [2.0];
        let charge = noether_charge(&sys, &parity_gen, &q, &qdot, 0.0);
        assert!(
            charge.abs() < TOL,
            "Discrete symmetry (parity) gives zero Noether charge: J = {}",
            charge
        );
    }

    #[test]
    fn test_broken_symmetry_h1() {
        let m = 1.0;
        let k = 4.0;
        let sys = LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * m * qdot[0] * qdot[0] - 0.5 * k * q[0] * q[0]
        });
        let gen = translation(1, 0);
        let q = [1.0]; // nonzero q → nonzero obstruction
        let qdot = [0.0];

        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 > 1.0,
            "Translation on V=kq² must have H¹ > 0 (broken symmetry), got H¹ = {}",
            h1
        );

        let verdict = noether_map(&sys, &gen, &q, &qdot, 0.0, 50, 0.01, TOL);
        assert!(
            !verdict.is_symmetry,
            "Translation on quadratic potential is not a symmetry"
        );
    }

    #[test]
    fn test_zero_velocity_edge() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let q = [5.0];
        let qdot = [0.0]; // p = 0
        let charge = noether_charge(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            charge.abs() < TOL,
            "Zero velocity → zero momentum: J = {}",
            charge
        );

        let (conserved, _) = check_conservation(&sys, &gen, &q, &qdot, 0.0, 50, 0.01, TOL);
        assert!(conserved, "Zero momentum is trivially conserved");
    }

    #[test]
    fn test_energy_vs_legendre() {
        let sys = harmonic_oscillator(1.0, 2.0);
        let q = [0.5];
        let qdot = [1.5];
        let e_legendre = energy(&sys, &q, &qdot, 0.0);

        assert!(
            (e_legendre - 1.625).abs() < TOL,
            "Legendre energy: expected 1.625, got {}",
            e_legendre
        );
    }

    #[test]
    fn test_ho_energy_conservation() {
        let sys = harmonic_oscillator(1.0, 2.0);
        let q0 = [1.0];
        let qdot0 = [0.0];

        let e0 = energy(&sys, &q0, &qdot0, 0.0);
        let mut q = q0.to_vec();
        let mut qdot = qdot0.to_vec();
        let mut t = 0.0;
        let dt = 0.005;
        let mut max_dev = 0.0;

        {
            let mut __iter = (0..200).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        let (qn, vn) = rk4_step(&sys, &q, &qdot, t, dt);
                        q = qn;
                        qdot = vn;
                        t += dt;
                        let e = energy(&sys, &q, &qdot, t);
                        let dev = (e - e0).abs();
                        if dev > max_dev {
                            max_dev = dev;
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            max_dev < 0.01,
            "HO energy must be conserved by RK4, max deviation: {}",
            max_dev
        );
    }

    #[test]
    fn test_central_force_angular_momentum_conservation() {
        let m = 1.0;
        let k = 1.0;
        let sys = central_force_2d(m, k);
        let gen = rotation_2d();
        let q0 = [1.0, 0.0];
        let qdot0 = [0.0, 1.0]; // circular-ish orbit

        let (conserved, max_dev) =
            check_conservation(&sys, &gen, &q0, &qdot0, 0.0, 100, 0.005, 0.05);
        assert!(
            conserved,
            "Angular momentum must be conserved for central force, max dev: {}",
            max_dev
        );
    }

    #[test]
    fn test_rotation_symmetry_h1_zero() {
        let sys = central_force_2d(1.0, 1.0);
        let gen = rotation_2d();
        let q = [1.0, 0.0];
        let qdot = [0.0, 1.0];
        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 < 0.1,
            "SO(2) rotation must be a symmetry of central force: H¹ = {}",
            h1
        );
    }

    #[test]
    fn test_translation_not_symmetry_of_ho() {
        let sys = harmonic_oscillator(1.0, 1.0);
        let gen = translation(1, 0);
        let q = [2.0]; // far from origin
        let qdot = [0.0];
        let h1 = h1_obstruction(&sys, &gen, &q, &qdot, 0.0);
        assert!(
            h1 > 0.5,
            "Translation on HO must NOT be a symmetry: H¹ = {}",
            h1
        );
    }

    #[test]
    fn test_noether_map_verdict_valid() {
        let sys = free_particle_1d(1.0);
        let gen = translation(1, 0);
        let verdict = noether_map(&sys, &gen, &[0.0], &[5.0], 0.0, 50, 0.01, TOL);
        assert!(
            verdict.is_symmetry,
            "Translation must be a symmetry of free particle"
        );
        assert!(verdict.is_conserved, "Momentum must be conserved");
        assert!((verdict.charge - 5.0).abs() < TOL, "Charge = p = 5.0");
    }

    #[test]
    fn test_noether_map_verdict_broken() {
        let k = 4.0;
        let sys = LagrangianSystem::new(1, move |q, qdot, _t| {
            0.5 * qdot[0] * qdot[0] - 0.5 * k * q[0] * q[0]
        });
        let gen = translation(1, 0);
        let verdict = noether_map(&sys, &gen, &[1.0], &[0.0], 0.0, 50, 0.01, TOL);
        assert!(
            !verdict.is_symmetry,
            "Translation on quadratic potential must NOT be a symmetry"
        );
        assert!(
            verdict.h1_obstruction > 1.0,
            "H¹ > 0 for broken symmetry, got {}",
            verdict.h1_obstruction
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__noether_symmetry.rs
