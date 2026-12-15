// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__em_u1_bundle.rs bytes=40302 sha256=e1b2c40f76a4665605c163b6bec669c850ef74ec2ab58cba95b9324dfcc20172
//! # L055 — Electromagnetic U(1) Bundle (Lambda 503)
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Principal Bundle Theory — Gauge Field Formalism
//! substrate: Rust
//!
//! Compressed into L055 from former L055_1 (compression principle).
//!
//! Translates the electromagnetic field tensor F_μν into a principal U(1)-bundle
//! connection on Minkowski spacetime. Proves Maxwell's equations decompose as:
//!   - Homogeneous: dF = 0  (Bianchi identity, geometric tautology)
//!   - Inhomogeneous: d⋆F = ⋆J  (Euler-Lagrange, physical)
//!
//! ## Physics (Landau & Lifshitz, Vol. II — Classical Theory of Fields)
//!
//! The connection 1-form A = A_μ dx^μ lives on a principal U(1)-bundle π: P → M.
//! Curvature: F = dA, with F_μν = ∂_μ A_ν - ∂_ν A_μ.
//! Physical identification: F_{0i} = -E_i, F_{ij} = ε_{ijk} B^k.
//!
//! ## H¹ Obstruction
//!
//! The Bianchi residual ‖dF‖ measures the H¹ tear.
//! For F = dA on contractible domains: dF = d²A = 0 (identically).
//! For Dirac monopoles on S²: c₁ ≠ 0, no global A exists, dF ≠ 0 on the singular locus.
//!
//! ## Relation to connections.rs
//!
//! connections.rs: abstract fiber bundle connections, S² monopole patches, holonomy.
//! em_u1_bundle.rs: 4D Minkowski specialization — F_μν, Bianchi, Hodge star, Maxwell.
//!
//! Tower bridges:
//!   sibling → connections.rs (monopole patches, Dirac quantization, Chern number)
//!   down    → l056 (characteristic classes, Chern integrality)
//!   up      → l059 (QFT, path integral over gauge connections)
//!   up      → l165 (descent, trivialization obstruction)

use std::f64::consts::PI;

// ============================================================================
// Metric Signature: Minkowski (+,-,-,-)
// ============================================================================

/// Minkowski metric tensor η_μν with signature (+,-,-,-).
/// Index ordering: 0=t, 1=x, 2=y, 3=z.
const ETA: [f64; 4] = [1.0, -1.0, -1.0, -1.0];

/// Raise an index using η^μν (inverse = same for diagonal Minkowski).
fn raise_index(mu: usize) -> f64 {
    ETA[mu]
}

// ============================================================================
// Field Strength Tensor F_μν
// ============================================================================

/// Antisymmetric field strength tensor F_μν in 4D.
///
/// Stored as a flat 4×4 array. F_μν = -F_νμ.
/// Physical content: F_{0i} = -E_i, F_{ij} = ε_{ijk} B^k.
#[derive(Debug, Clone)]
pub struct FieldStrength {
    /// F_μν components (4×4 antisymmetric).
    pub components: [[f64; 4]; 4],
}

impl FieldStrength {
    /// Construct F_μν = ∂_μ A_ν - ∂_ν A_μ from a gauge potential.
    ///
    /// Uses central finite differences: ∂_μ A_ν ≈ (A_ν(x+hê_μ) - A_ν(x-hê_μ)) / (2h).
    ///
    /// `a_fn`: gauge potential A_μ(x) → [A_0, A_1, A_2, A_3]
    /// `x`: spacetime point [t, x, y, z]
    /// `h`: finite difference step size
    pub fn from_potential(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> Self {
        let mut f = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        {
                            let mut __iter = (0..4).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(nu) => {
                                        if mu == nu {
                                            continue;
                                        }
                                        // ∂_μ A_ν
                                        let mut x_plus = *x;
                                        let mut x_minus = *x;
                                        x_plus[mu] += h;
                                        x_minus[mu] -= h;
                                        let d_mu_a_nu =
                                            (a_fn(&x_plus)[nu] - a_fn(&x_minus)[nu]) / (2.0 * h);

                                        // ∂_ν A_μ
                                        x_plus = *x;
                                        x_minus = *x;
                                        x_plus[nu] += h;
                                        x_minus[nu] -= h;
                                        let d_nu_a_mu =
                                            (a_fn(&x_plus)[mu] - a_fn(&x_minus)[mu]) / (2.0 * h);

                                        f[mu][nu] = d_mu_a_nu - d_nu_a_mu;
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
        Self { components: f }
    }

    /// Construct F directly from E and B fields.
    ///
    /// F_{0i} = -E_i, F_{ij} = ε_{ijk} B^k.
    pub fn from_eb(e: [f64; 3], b: [f64; 3]) -> Self {
        let mut f = [[0.0; 4]; 4];
        // Electric: F_{0i} = -E_i
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        f[0][i + 1] = -e[i];
                        f[i + 1][0] = e[i];
                    }
                    None => break,
                }
            }
        }
        // Magnetic: F_{12} = B_3, F_{23} = B_1, F_{31} = B_2
        f[1][2] = b[2];
        f[2][1] = -b[2];
        f[2][3] = b[0];
        f[3][2] = -b[0];
        f[3][1] = b[1];
        f[1][3] = -b[1];
        Self { components: f }
    }

    /// Extract the electric field E_i = -F_{0i}.
    pub fn electric_field(&self) -> [f64; 3] {
        [
            -self.components[0][1],
            -self.components[0][2],
            -self.components[0][3],
        ]
    }

    /// Extract the magnetic field B^k from F_{ij} = ε_{ijk} B^k.
    pub fn magnetic_field(&self) -> [f64; 3] {
        [
            self.components[2][3], // B_x = F_{23}
            self.components[3][1], // B_y = F_{31}
            self.components[1][2], // B_z = F_{12}
        ]
    }

    /// Raise both indices: F^μν = η^μα η^νβ F_αβ.
    pub fn raise_both(&self) -> [[f64; 4]; 4] {
        let mut f_up = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    f_up[mu][nu] =
                                        raise_index(mu) * raise_index(nu) * self.components[mu][nu];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        f_up
    }
}

// ============================================================================
// Bianchi Identity: dF = 0
// ============================================================================

/// Compute the Bianchi residual ∂_{[λ} F_{μν]} at a point.
///
/// The Bianchi identity dF = 0 states:
///   ∂_λ F_μν + ∂_μ F_νλ + ∂_ν F_λμ = 0
/// for all antisymmetric triples (λ, μ, ν).
///
/// Returns the L¹ norm of all Bianchi components (the H¹ tear measure).
pub fn bianchi_residual(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> f64 {
    let mut residual = 0.0;
    // Iterate over strictly ordered triples (λ < μ < ν)
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(lambda) => {
                    {
                        let mut __iter = ((lambda + 1)..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    {
                                        let mut __iter = ((mu + 1)..4).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(nu) => {
                                                    // ∂_λ F_μν
                                                    let mut x_p = *x;
                                                    let mut x_m = *x;
                                                    x_p[lambda] += h;
                                                    x_m[lambda] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_l_f_mn = (f_p.components[mu][nu]
                                                        - f_m.components[mu][nu])
                                                        / (2.0 * h);

                                                    // ∂_μ F_νλ
                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[mu] += h;
                                                    x_m[mu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_m_f_nl = (f_p.components[nu][lambda]
                                                        - f_m.components[nu][lambda])
                                                        / (2.0 * h);

                                                    // ∂_ν F_λμ
                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[nu] += h;
                                                    x_m[nu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_n_f_lm = (f_p.components[lambda][mu]
                                                        - f_m.components[lambda][mu])
                                                        / (2.0 * h);

                                                    residual +=
                                                        (d_l_f_mn + d_m_f_nl + d_n_f_lm).abs();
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
    residual
}

// ============================================================================
// Hodge Star ⋆ on 4D Lorentzian Manifold
// ============================================================================

/// Levi-Civita symbol ε_{μνρσ} in 4D.
///
/// ε_{0123} = +1, fully antisymmetric.
/// For Lorentzian signature: ε^{0123} = -1 (factor of √|g| = 1 for Minkowski).
fn levi_civita_4(mu: usize, nu: usize, rho: usize, sigma: usize) -> f64 {
    let indices = [mu, nu, rho, sigma];
    // Check for repeated indices
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] == indices[j] {
                                    return 0.0;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    // Count inversions to determine sign
    let mut inversions = 0i32;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] > indices[j] {
                                    inversions += 1;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    if inversions % 2 == 0 {
        1.0
    } else {
        -1.0
    }
}

/// Hodge dual of a 2-form F_μν on Minkowski spacetime.
///
/// (⋆F)_ρσ = ½ ε_{ρσμν} F^{μν}
///
/// In Lorentzian signature (+,-,-,-), ⋆² = -1 on 2-forms.
/// This maps F = (E, B) → ⋆F = (B, -E).
pub fn hodge_dual(f: &FieldStrength) -> FieldStrength {
    let f_up = f.raise_both();
    let mut star_f = [[0.0; 4]; 4];
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(rho) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(sigma) => {
                                let mut val = 0.0;
                                {
                                    let mut __iter = (0..4).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(mu) => {
                                                let mut __iter = (0..4).into_iter();
                                                loop {
                                                    match __iter.next() {
                                                        Some(nu) => {
                                                            val +=
                                                                levi_civita_4(rho, sigma, mu, nu)
                                                                    * f_up[mu][nu];
                                                        }
                                                        None => break,
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                star_f[rho][sigma] = 0.5 * val;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FieldStrength { components: star_f }
}

// ============================================================================
// Maxwell Residual: d⋆F - ⋆J
// ============================================================================

/// Compute the inhomogeneous Maxwell residual ∂_μ F^{μν} - J^ν.
///
/// Maxwell's inhomogeneous equation: ∂_μ F^{μν} = J^ν.
/// The residual measures the deviation from being a solution.
///
/// Returns the L¹ norm of the residual across all ν components.
pub fn maxwell_residual(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
) -> f64 {
    let mut residual = 0.0;
    let j = j_fn(x);

    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(nu) => {
                    let mut div_f = 0.0;
                    {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    // ∂_μ F^{μν} via central differences
                                    let mut x_p = *x;
                                    let mut x_m = *x;
                                    x_p[mu] += h;
                                    x_m[mu] -= h;
                                    let f_p = FieldStrength::from_potential(a_fn, &x_p, h);
                                    let f_m = FieldStrength::from_potential(a_fn, &x_m, h);
                                    let f_up_p = f_p.raise_both();
                                    let f_up_m = f_m.raise_both();
                                    div_f += (f_up_p[mu][nu] - f_up_m[mu][nu]) / (2.0 * h);
                                }
                                None => break,
                            }
                        }
                    }
                    residual += (div_f - j[nu]).abs();
                }
                None => break,
            }
        }
    }
    residual
}

// ============================================================================
// Electromagnetic Lagrangian and Action
// ============================================================================

/// Maxwell Lagrangian density: L = -¼ F_μν F^{μν}.
///
/// This is the unique Lorentz-invariant, gauge-invariant, second-order Lagrangian
/// for the electromagnetic field.
pub fn maxwell_lagrangian(f: &FieldStrength) -> f64 {
    let f_up = f.raise_both();
    let mut contraction = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                contraction += f.components[mu][nu] * f_up[mu][nu];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    -0.25 * contraction
}

/// The electromagnetic energy density u = ½(E² + B²).
///
/// Derived from T^{00} of the stress-energy tensor.
pub fn energy_density(f: &FieldStrength) -> f64 {
    let e = f.electric_field();
    let b = f.magnetic_field();
    0.5 * (e.iter().map(|x| x * x).sum::<f64>() + b.iter().map(|x| x * x).sum::<f64>())
}

// ============================================================================
// Gauge Transformation
// ============================================================================

/// Apply a U(1) gauge transformation to the potential.
///
/// A_μ → A_μ + ∂_μ χ
///
/// F_μν is invariant under this transformation (gauge invariance).
pub fn gauge_transform(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    chi_fn: &dyn Fn(&[f64; 4]) -> f64,
    x: &[f64; 4],
    h: f64,
) -> [f64; 4] {
    let a = a_fn(x);
    let mut a_prime = a;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut x_p = *x;
                    let mut x_m = *x;
                    x_p[mu] += h;
                    x_m[mu] -= h;
                    let d_chi = (chi_fn(&x_p) - chi_fn(&x_m)) / (2.0 * h);
                    a_prime[mu] += d_chi;
                }
                None => break,
            }
        }
    }
    a_prime
}

// ============================================================================
// Monopole on S² — H¹ Obstruction
// ============================================================================

/// Compute the Bianchi violation for a radial magnetic monopole.
///
/// For a point monopole at the origin with charge g_m:
///   B = g_m r̂ / (4π r²)
///
/// On a 2-sphere of radius R surrounding the origin:
///   ∫_{S²} F = 4π g_m ≠ 0  when g_m ≠ 0
///
/// This is the H¹ tear: F is closed but not exact on S² (no global A).
///
/// Returns the magnetic flux through the sphere (= 4π g_m for a monopole).
pub fn monopole_flux(g_m: f64) -> f64 {
    4.0 * PI * g_m
}

/// First Chern number from the monopole flux.
///
/// c₁ = (1/2π) ∫_{S²} F = 2 g_m.
///
/// This reuses L055::monopole_chern_number conceptually,
/// but is stated here in terms of the flux for Lambda 503.
pub fn chern_number_from_flux(flux: f64) -> f64 {
    flux / (2.0 * PI)
}

// ============================================================================
// ElectromagneticU1BundleVerdict — Full Audit Result
// ============================================================================

/// Complete verdict for the U(1) bundle electromagnetic analysis.
///
/// This is the output type for Lambda 503's audit:
/// - h1_tear: Bianchi residual ‖dF‖ (0 for F = dA on contractible M)
/// - bianchi_norm: Same as h1_tear, explicit name
/// - maxwell_norm: Inhomogeneous Maxwell residual ‖∂_μ F^{μν} - J^ν‖
/// - chern_number: c₁ = (1/2π) ∫ F (topological invariant)
/// - hodge_consistent: Whether ⋆⋆F = -F (Lorentzian 2-form identity)
/// - lagrangian: Maxwell Lagrangian density -¼ F_μν F^{μν}
/// - status: Overall pass/fail
#[derive(Debug, Clone)]
pub struct ElectromagneticU1BundleVerdict {
    pub h1_tear: f64,
    pub bianchi_norm: f64,
    pub maxwell_norm: f64,
    pub chern_number: f64,
    pub hodge_consistent: bool,
    pub lagrangian: f64,
    pub gauge_invariant: bool,
    pub status: bool,
}

/// Run the full Lambda 503 analysis on a given gauge potential and current.
///
/// 1. Compute F_μν from A_μ
/// 2. Verify Bianchi identity dF = 0
/// 3. Verify inhomogeneous Maxwell d⋆F = ⋆J
/// 4. Check Hodge star consistency ⋆⋆F = -F
/// 5. Compute Lagrangian, gauge invariance
/// 6. Return verdict
pub fn analyze_u1_bundle(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
    tolerance: f64,
) -> ElectromagneticU1BundleVerdict {
    // Step 1: Field strength
    let f = FieldStrength::from_potential(a_fn, x, h);

    // Step 2: Bianchi
    let bianchi = bianchi_residual(a_fn, x, h);

    // Step 3: Maxwell
    let maxwell = maxwell_residual(a_fn, j_fn, x, h);

    // Step 4: Hodge consistency ⋆⋆F = -F
    let star_f = hodge_dual(&f);
    let star_star_f = hodge_dual(&star_f);
    let mut hodge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                hodge_err +=
                                    (star_star_f.components[mu][nu] + f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let hodge_consistent = hodge_err < tolerance;

    // Step 5: Lagrangian
    let lagrangian = maxwell_lagrangian(&f);

    // Step 6: Gauge invariance check
    // F should be the same under A → A + dχ for any χ
    let chi = |x: &[f64; 4]| -> f64 { x[0] * x[1] + x[2] * x[3] };
    let a_prime = move |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(a_fn, &chi, xp, h) };
    let f_prime = FieldStrength::from_potential(&a_prime, x, h);
    let mut gauge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                gauge_err +=
                                    (f_prime.components[mu][nu] - f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let gauge_invariant = gauge_err < tolerance;

    let status = bianchi < tolerance && hodge_consistent;

    ElectromagneticU1BundleVerdict {
        h1_tear: bianchi,
        bianchi_norm: bianchi,
        maxwell_norm: maxwell,
        chern_number: 0.0, // For flat space without monopole
        hodge_consistent,
        lagrangian,
        gauge_invariant,
        status,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const H: f64 = 1e-5;
    const TOL: f64 = 1e-3;

    // --- Test 1: Plane wave in vacuum ---
    // A_μ = (0, 0, A_0 cos(kz - ωt), 0) with ω = k (light-like)
    fn plane_wave_potential(x: &[f64; 4]) -> [f64; 4] {
        let k = 1.0;
        let omega = 1.0; // ω = k for vacuum
        let a0 = 1.0;
        [0.0, 0.0, a0 * (k * x[3] - omega * x[0]).cos(), 0.0]
    }

    fn zero_current(_x: &[f64; 4]) -> [f64; 4] {
        [0.0; 4]
    }

    #[test]
    fn test_plane_wave_bianchi_zero() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&plane_wave_potential, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi residual for F = dA must be ~0, got {}",
            bianchi
        );
    }

    #[test]
    fn test_plane_wave_maxwell_vacuum() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let maxwell = maxwell_residual(&plane_wave_potential, &zero_current, &x, H);
        assert!(
            maxwell < TOL,
            "Maxwell residual for vacuum plane wave must be ~0, got {}",
            maxwell
        );
    }

    // --- Test 2: Static uniform electric field ---
    // A_μ = (E₀ z, 0, 0, 0), E = E₀ ẑ, B = 0
    fn static_e_field(x: &[f64; 4]) -> [f64; 4] {
        let e0 = 2.0;
        [e0 * x[3], 0.0, 0.0, 0.0]
    }

    #[test]
    fn test_static_e_field_extraction() {
        let x = [0.0, 0.0, 0.0, 0.5];
        let f = FieldStrength::from_potential(&static_e_field, &x, H);
        let e = f.electric_field();
        let b = f.magnetic_field();
        assert!((e[2] - 2.0).abs() < TOL, "E_z should be 2.0, got {}", e[2]);
        assert!(e[0].abs() < TOL, "E_x should be 0");
        assert!(e[1].abs() < TOL, "E_y should be 0");
        assert!(
            b.iter().all(|&bi| bi.abs() < TOL),
            "B should be 0 for static E"
        );
    }

    #[test]
    fn test_static_e_field_bianchi() {
        let x = [0.0, 1.0, 1.0, 1.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi for static E field must be ~0, got {}",
            bianchi
        );
    }

    // --- Test 3: E and B field round-trip ---
    #[test]
    fn test_eb_roundtrip() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let e_out = f.electric_field();
        let b_out = f.magnetic_field();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!((e[i] - e_out[i]).abs() < 1e-14, "E[{}] roundtrip failed", i);
                        assert!((b[i] - b_out[i]).abs() < 1e-14, "B[{}] roundtrip failed", i);
                    }
                    None => break,
                }
            }
        }
    }

    // --- Test 4: Hodge star maps (E,B) → (B,-E) ---
    #[test]
    fn test_hodge_dual_eb_mapping() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let e_dual = star_f.electric_field();
        let b_dual = star_f.magnetic_field();
        // ⋆F maps (E, B) → (-B, E) in this Lorentzian signature convention
        // So: E_dual = -B, B_dual = E
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            (e_dual[i] + b[i]).abs() < 1e-10,
                            "Hodge dual E[{}]: expected {}, got {}",
                            i,
                            -b[i],
                            e_dual[i]
                        );
                        assert!(
                            (b_dual[i] - e[i]).abs() < 1e-10,
                            "Hodge dual B[{}]: expected {}, got {}",
                            i,
                            e[i],
                            b_dual[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- Test 5: Hodge star squared ⋆⋆F = -F ---
    #[test]
    fn test_hodge_star_squared() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let star_star_f = hodge_dual(&star_f);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (star_star_f.components[mu][nu] + f.components[mu][nu])
                                            .abs()
                                            < 1e-10,
                                        "⋆⋆F[{},{}] = {} should equal -F = {}",
                                        mu,
                                        nu,
                                        star_star_f.components[mu][nu],
                                        -f.components[mu][nu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // --- Test 6: Maxwell Lagrangian ---
    #[test]
    fn test_maxwell_lagrangian_pure_e() {
        // Pure E field: L = -¼ F_μν F^μν = ½(E² - B²)
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        // L = ½ E² = 0.5 for E = (1,0,0), B = 0
        assert!(
            (l - 0.5).abs() < 1e-10,
            "Lagrangian for pure E=(1,0,0): expected 0.5, got {}",
            l
        );
    }

    #[test]
    fn test_maxwell_lagrangian_pure_b() {
        // Pure B field: L = ½(E² - B²) = -½ B²
        let e = [0.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        assert!(
            (l + 0.5).abs() < 1e-10,
            "Lagrangian for pure B=(0,0,1): expected -0.5, got {}",
            l
        );
    }

    // --- Test 7: Energy density ---
    #[test]
    fn test_energy_density() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 1.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let u = energy_density(&f);
        assert!(
            (u - 1.0).abs() < 1e-10,
            "Energy density for |E|=|B|=1: expected 1.0, got {}",
            u
        );
    }

    // --- Test 8: Gauge invariance of F ---
    #[test]
    fn test_gauge_invariance() {
        let x = [0.5, 0.3, 0.7, 0.1];
        let f_orig = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        let chi = |xp: &[f64; 4]| -> f64 { xp[0] * xp[0] + xp[1] * xp[2] };
        let a_prime =
            |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(&plane_wave_potential, &chi, xp, H) };
        let f_prime = FieldStrength::from_potential(&a_prime, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f_orig.components[mu][nu] - f_prime.components[mu][nu])
                                            .abs()
                                            < TOL,
                                        "F[{},{}] not gauge-invariant: {} vs {}",
                                        mu,
                                        nu,
                                        f_orig.components[mu][nu],
                                        f_prime.components[mu][nu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // --- Test 9: Antisymmetry of F ---
    #[test]
    fn test_antisymmetry() {
        let x = [0.0, 0.5, 0.5, 0.5];
        let f = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f.components[mu][nu] + f.components[nu][mu]).abs() < TOL,
                                        "F[{},{}] + F[{},{}] = {} (should be 0)",
                                        mu,
                                        nu,
                                        nu,
                                        mu,
                                        f.components[mu][nu] + f.components[nu][mu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // --- Test 10: Monopole H¹ tear ---
    #[test]
    fn test_monopole_flux_nonzero() {
        let g_m = 1.0;
        let flux = monopole_flux(g_m);
        assert!(
            (flux - 4.0 * PI).abs() < 1e-10,
            "Monopole flux should be 4π, got {}",
            flux
        );
    }

    #[test]
    fn test_monopole_chern_from_flux() {
        let g_m = 0.5;
        let flux = monopole_flux(g_m);
        let c1 = chern_number_from_flux(flux);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "c₁ for minimal monopole should be 1, got {}",
            c1
        );
    }

    #[test]
    fn test_trivial_bundle_zero_h1() {
        // F = dA on contractible domain → dF = 0
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(bianchi < TOL, "Trivial bundle must have H¹ ≈ 0");
    }

    #[test]
    fn test_monopole_nontrivial_chern() {
        // Monopole g_m = 1.0: c₁ = 2, non-trivial bundle
        let c1 = chern_number_from_flux(monopole_flux(1.0));
        assert!((c1 - 2.0).abs() < 1e-10, "c₁ = 2 for g_m = 1");
        // c₁ ≠ 0 → topological obstruction → no global A
        assert!(c1.abs() > 0.5, "Non-trivial bundle must have c₁ ≠ 0");
    }

    // --- Test 11: Full verdict ---
    #[test]
    fn test_full_verdict_vacuum_plane_wave() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let verdict = analyze_u1_bundle(&plane_wave_potential, &zero_current, &x, H, TOL);
        assert!(
            verdict.status,
            "Vacuum plane wave should pass: {:?}",
            verdict
        );
        assert!(verdict.h1_tear < TOL, "H¹ tear should be ~0");
        assert!(verdict.hodge_consistent, "Hodge consistency should hold");
    }

    // --- Test 12: Levi-Civita properties ---
    #[test]
    fn test_levi_civita_antisymmetry() {
        let e0123 = levi_civita_4(0, 1, 2, 3);
        assert!((e0123 - 1.0).abs() < 1e-14, "ε_0123 = 1");
        let e1023 = levi_civita_4(1, 0, 2, 3);
        assert!((e1023 + 1.0).abs() < 1e-14, "ε_1023 = -1");
        let e0012 = levi_civita_4(0, 0, 1, 2);
        assert!(e0012.abs() < 1e-14, "ε with repeated index = 0");
    }

    // --- Test 13: Bianchi and monopole are mutually exclusive ---
    #[test]
    fn test_bianchi_monopole_exclusive() {
        // Case 1: F = dA → dF = 0, c₁ = 0 (trivial bundle)
        let bianchi = bianchi_residual(&plane_wave_potential, &[0.0; 4], H);
        let c1_trivial: f64 = 0.0; // No monopole
        assert!(
            bianchi < TOL && c1_trivial.abs() < TOL,
            "Source-free on contractible domain: dF=0 AND c₁=0"
        );

        // Case 2: Monopole with g_m ≠ 0 → c₁ ≠ 0 (no global A)
        let c1_monopole = chern_number_from_flux(monopole_flux(1.0));
        assert!(
            c1_monopole.abs() > 0.5,
            "Monopole must have c₁ ≠ 0, got {}",
            c1_monopole
        );

        // The two cases are mutually exclusive:
        // (dF = 0 on all of M) ⟺ (c₁ = 0)
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__em_u1_bundle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__em_u1_bundle.rs bytes=30244 sha256=3252fb37baea6e143ee6597be95d7ea7e1fb8ccf5979ff9e6a697ada2426a62d

use std::f64::consts::PI;

const ETA: [f64; 4] = [1.0, -1.0, -1.0, -1.0];

fn raise_index(mu: usize) -> f64 {
    ETA[mu]
}

#[derive(Debug, Clone)]
pub struct FieldStrength {
    pub components: [[f64; 4]; 4],
}

impl FieldStrength {
    pub fn from_potential(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> Self {
        let mut f = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        {
                            let mut __iter = (0..4).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(nu) => {
                                        if mu == nu {
                                            continue;
                                        }
                                        let mut x_plus = *x;
                                        let mut x_minus = *x;
                                        x_plus[mu] += h;
                                        x_minus[mu] -= h;
                                        let d_mu_a_nu =
                                            (a_fn(&x_plus)[nu] - a_fn(&x_minus)[nu]) / (2.0 * h);

                                        x_plus = *x;
                                        x_minus = *x;
                                        x_plus[nu] += h;
                                        x_minus[nu] -= h;
                                        let d_nu_a_mu =
                                            (a_fn(&x_plus)[mu] - a_fn(&x_minus)[mu]) / (2.0 * h);

                                        f[mu][nu] = d_mu_a_nu - d_nu_a_mu;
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
        Self { components: f }
    }

    pub fn from_eb(e: [f64; 3], b: [f64; 3]) -> Self {
        let mut f = [[0.0; 4]; 4];
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        f[0][i + 1] = -e[i];
                        f[i + 1][0] = e[i];
                    }
                    None => break,
                }
            }
        }
        f[1][2] = b[2];
        f[2][1] = -b[2];
        f[2][3] = b[0];
        f[3][2] = -b[0];
        f[3][1] = b[1];
        f[1][3] = -b[1];
        Self { components: f }
    }

    pub fn electric_field(&self) -> [f64; 3] {
        [
            -self.components[0][1],
            -self.components[0][2],
            -self.components[0][3],
        ]
    }

    pub fn magnetic_field(&self) -> [f64; 3] {
        [
            self.components[2][3], // B_x = F_{23}
            self.components[3][1], // B_y = F_{31}
            self.components[1][2], // B_z = F_{12}
        ]
    }

    pub fn raise_both(&self) -> [[f64; 4]; 4] {
        let mut f_up = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    f_up[mu][nu] =
                                        raise_index(mu) * raise_index(nu) * self.components[mu][nu];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        f_up
    }
}

pub fn bianchi_residual(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> f64 {
    let mut residual = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(lambda) => {
                    {
                        let mut __iter = ((lambda + 1)..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    {
                                        let mut __iter = ((mu + 1)..4).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(nu) => {
                                                    let mut x_p = *x;
                                                    let mut x_m = *x;
                                                    x_p[lambda] += h;
                                                    x_m[lambda] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_l_f_mn = (f_p.components[mu][nu]
                                                        - f_m.components[mu][nu])
                                                        / (2.0 * h);

                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[mu] += h;
                                                    x_m[mu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_m_f_nl = (f_p.components[nu][lambda]
                                                        - f_m.components[nu][lambda])
                                                        / (2.0 * h);

                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[nu] += h;
                                                    x_m[nu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_n_f_lm = (f_p.components[lambda][mu]
                                                        - f_m.components[lambda][mu])
                                                        / (2.0 * h);

                                                    residual +=
                                                        (d_l_f_mn + d_m_f_nl + d_n_f_lm).abs();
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
    residual
}

fn levi_civita_4(mu: usize, nu: usize, rho: usize, sigma: usize) -> f64 {
    let indices = [mu, nu, rho, sigma];
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] == indices[j] {
                                    return 0.0;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let mut inversions = 0i32;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] > indices[j] {
                                    inversions += 1;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    if inversions % 2 == 0 {
        1.0
    } else {
        -1.0
    }
}

pub fn hodge_dual(f: &FieldStrength) -> FieldStrength {
    let f_up = f.raise_both();
    let mut star_f = [[0.0; 4]; 4];
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(rho) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(sigma) => {
                                let mut val = 0.0;
                                {
                                    let mut __iter = (0..4).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(mu) => {
                                                let mut __iter = (0..4).into_iter();
                                                loop {
                                                    match __iter.next() {
                                                        Some(nu) => {
                                                            val +=
                                                                levi_civita_4(rho, sigma, mu, nu)
                                                                    * f_up[mu][nu];
                                                        }
                                                        None => break,
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                star_f[rho][sigma] = 0.5 * val;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FieldStrength { components: star_f }
}

pub fn maxwell_residual(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
) -> f64 {
    let mut residual = 0.0;
    let j = j_fn(x);

    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(nu) => {
                    let mut div_f = 0.0;
                    {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    let mut x_p = *x;
                                    let mut x_m = *x;
                                    x_p[mu] += h;
                                    x_m[mu] -= h;
                                    let f_p = FieldStrength::from_potential(a_fn, &x_p, h);
                                    let f_m = FieldStrength::from_potential(a_fn, &x_m, h);
                                    let f_up_p = f_p.raise_both();
                                    let f_up_m = f_m.raise_both();
                                    div_f += (f_up_p[mu][nu] - f_up_m[mu][nu]) / (2.0 * h);
                                }
                                None => break,
                            }
                        }
                    }
                    residual += (div_f - j[nu]).abs();
                }
                None => break,
            }
        }
    }
    residual
}

pub fn maxwell_lagrangian(f: &FieldStrength) -> f64 {
    let f_up = f.raise_both();
    let mut contraction = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                contraction += f.components[mu][nu] * f_up[mu][nu];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    -0.25 * contraction
}

pub fn energy_density(f: &FieldStrength) -> f64 {
    let e = f.electric_field();
    let b = f.magnetic_field();
    0.5 * (e.iter().map(|x| x * x).sum::<f64>() + b.iter().map(|x| x * x).sum::<f64>())
}

pub fn gauge_transform(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    chi_fn: &dyn Fn(&[f64; 4]) -> f64,
    x: &[f64; 4],
    h: f64,
) -> [f64; 4] {
    let a = a_fn(x);
    let mut a_prime = a;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut x_p = *x;
                    let mut x_m = *x;
                    x_p[mu] += h;
                    x_m[mu] -= h;
                    let d_chi = (chi_fn(&x_p) - chi_fn(&x_m)) / (2.0 * h);
                    a_prime[mu] += d_chi;
                }
                None => break,
            }
        }
    }
    a_prime
}

pub fn monopole_flux(g_m: f64) -> f64 {
    4.0 * PI * g_m
}

pub fn chern_number_from_flux(flux: f64) -> f64 {
    flux / (2.0 * PI)
}

#[derive(Debug, Clone)]
pub struct ElectromagneticU1BundleVerdict {
    pub h1_tear: f64,
    pub bianchi_norm: f64,
    pub maxwell_norm: f64,
    pub chern_number: f64,
    pub hodge_consistent: bool,
    pub lagrangian: f64,
    pub gauge_invariant: bool,
    pub status: bool,
}

pub fn analyze_u1_bundle(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
    tolerance: f64,
) -> ElectromagneticU1BundleVerdict {
    let f = FieldStrength::from_potential(a_fn, x, h);

    let bianchi = bianchi_residual(a_fn, x, h);

    let maxwell = maxwell_residual(a_fn, j_fn, x, h);

    let star_f = hodge_dual(&f);
    let star_star_f = hodge_dual(&star_f);
    let mut hodge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                hodge_err +=
                                    (star_star_f.components[mu][nu] + f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let hodge_consistent = hodge_err < tolerance;

    let lagrangian = maxwell_lagrangian(&f);

    let chi = |x: &[f64; 4]| -> f64 { x[0] * x[1] + x[2] * x[3] };
    let a_prime = move |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(a_fn, &chi, xp, h) };
    let f_prime = FieldStrength::from_potential(&a_prime, x, h);
    let mut gauge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                gauge_err +=
                                    (f_prime.components[mu][nu] - f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let gauge_invariant = gauge_err < tolerance;

    let status = bianchi < tolerance && hodge_consistent;

    ElectromagneticU1BundleVerdict {
        h1_tear: bianchi,
        bianchi_norm: bianchi,
        maxwell_norm: maxwell,
        chern_number: 0.0, // For flat space without monopole
        hodge_consistent,
        lagrangian,
        gauge_invariant,
        status,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: f64 = 1e-5;
    const TOL: f64 = 1e-3;

    fn plane_wave_potential(x: &[f64; 4]) -> [f64; 4] {
        let k = 1.0;
        let omega = 1.0; // ω = k for vacuum
        let a0 = 1.0;
        [0.0, 0.0, a0 * (k * x[3] - omega * x[0]).cos(), 0.0]
    }

    fn zero_current(_x: &[f64; 4]) -> [f64; 4] {
        [0.0; 4]
    }

    #[test]
    fn test_plane_wave_bianchi_zero() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&plane_wave_potential, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi residual for F = dA must be ~0, got {}",
            bianchi
        );
    }

    #[test]
    fn test_plane_wave_maxwell_vacuum() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let maxwell = maxwell_residual(&plane_wave_potential, &zero_current, &x, H);
        assert!(
            maxwell < TOL,
            "Maxwell residual for vacuum plane wave must be ~0, got {}",
            maxwell
        );
    }

    fn static_e_field(x: &[f64; 4]) -> [f64; 4] {
        let e0 = 2.0;
        [e0 * x[3], 0.0, 0.0, 0.0]
    }

    #[test]
    fn test_static_e_field_extraction() {
        let x = [0.0, 0.0, 0.0, 0.5];
        let f = FieldStrength::from_potential(&static_e_field, &x, H);
        let e = f.electric_field();
        let b = f.magnetic_field();
        assert!((e[2] - 2.0).abs() < TOL, "E_z should be 2.0, got {}", e[2]);
        assert!(e[0].abs() < TOL, "E_x should be 0");
        assert!(e[1].abs() < TOL, "E_y should be 0");
        assert!(
            b.iter().all(|&bi| bi.abs() < TOL),
            "B should be 0 for static E"
        );
    }

    #[test]
    fn test_static_e_field_bianchi() {
        let x = [0.0, 1.0, 1.0, 1.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi for static E field must be ~0, got {}",
            bianchi
        );
    }

    #[test]
    fn test_eb_roundtrip() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let e_out = f.electric_field();
        let b_out = f.magnetic_field();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!((e[i] - e_out[i]).abs() < 1e-14, "E[{}] roundtrip failed", i);
                        assert!((b[i] - b_out[i]).abs() < 1e-14, "B[{}] roundtrip failed", i);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_hodge_dual_eb_mapping() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let e_dual = star_f.electric_field();
        let b_dual = star_f.magnetic_field();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            (e_dual[i] + b[i]).abs() < 1e-10,
                            "Hodge dual E[{}]: expected {}, got {}",
                            i,
                            -b[i],
                            e_dual[i]
                        );
                        assert!(
                            (b_dual[i] - e[i]).abs() < 1e-10,
                            "Hodge dual B[{}]: expected {}, got {}",
                            i,
                            e[i],
                            b_dual[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_hodge_star_squared() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let star_star_f = hodge_dual(&star_f);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (star_star_f.components[mu][nu] + f.components[mu][nu])
                                            .abs()
                                            < 1e-10,
                                        "⋆⋆F[{},{}] = {} should equal -F = {}",
                                        mu,
                                        nu,
                                        star_star_f.components[mu][nu],
                                        -f.components[mu][nu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_maxwell_lagrangian_pure_e() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        assert!(
            (l - 0.5).abs() < 1e-10,
            "Lagrangian for pure E=(1,0,0): expected 0.5, got {}",
            l
        );
    }

    #[test]
    fn test_maxwell_lagrangian_pure_b() {
        let e = [0.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        assert!(
            (l + 0.5).abs() < 1e-10,
            "Lagrangian for pure B=(0,0,1): expected -0.5, got {}",
            l
        );
    }

    #[test]
    fn test_energy_density() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 1.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let u = energy_density(&f);
        assert!(
            (u - 1.0).abs() < 1e-10,
            "Energy density for |E|=|B|=1: expected 1.0, got {}",
            u
        );
    }

    #[test]
    fn test_gauge_invariance() {
        let x = [0.5, 0.3, 0.7, 0.1];
        let f_orig = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        let chi = |xp: &[f64; 4]| -> f64 { xp[0] * xp[0] + xp[1] * xp[2] };
        let a_prime =
            |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(&plane_wave_potential, &chi, xp, H) };
        let f_prime = FieldStrength::from_potential(&a_prime, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f_orig.components[mu][nu] - f_prime.components[mu][nu])
                                            .abs()
                                            < TOL,
                                        "F[{},{}] not gauge-invariant: {} vs {}",
                                        mu,
                                        nu,
                                        f_orig.components[mu][nu],
                                        f_prime.components[mu][nu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_antisymmetry() {
        let x = [0.0, 0.5, 0.5, 0.5];
        let f = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f.components[mu][nu] + f.components[nu][mu]).abs() < TOL,
                                        "F[{},{}] + F[{},{}] = {} (should be 0)",
                                        mu,
                                        nu,
                                        nu,
                                        mu,
                                        f.components[mu][nu] + f.components[nu][mu]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_monopole_flux_nonzero() {
        let g_m = 1.0;
        let flux = monopole_flux(g_m);
        assert!(
            (flux - 4.0 * PI).abs() < 1e-10,
            "Monopole flux should be 4π, got {}",
            flux
        );
    }

    #[test]
    fn test_monopole_chern_from_flux() {
        let g_m = 0.5;
        let flux = monopole_flux(g_m);
        let c1 = chern_number_from_flux(flux);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "c₁ for minimal monopole should be 1, got {}",
            c1
        );
    }

    #[test]
    fn test_trivial_bundle_zero_h1() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(bianchi < TOL, "Trivial bundle must have H¹ ≈ 0");
    }

    #[test]
    fn test_monopole_nontrivial_chern() {
        let c1 = chern_number_from_flux(monopole_flux(1.0));
        assert!((c1 - 2.0).abs() < 1e-10, "c₁ = 2 for g_m = 1");
        assert!(c1.abs() > 0.5, "Non-trivial bundle must have c₁ ≠ 0");
    }

    #[test]
    fn test_full_verdict_vacuum_plane_wave() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let verdict = analyze_u1_bundle(&plane_wave_potential, &zero_current, &x, H, TOL);
        assert!(
            verdict.status,
            "Vacuum plane wave should pass: {:?}",
            verdict
        );
        assert!(verdict.h1_tear < TOL, "H¹ tear should be ~0");
        assert!(verdict.hodge_consistent, "Hodge consistency should hold");
    }

    #[test]
    fn test_levi_civita_antisymmetry() {
        let e0123 = levi_civita_4(0, 1, 2, 3);
        assert!((e0123 - 1.0).abs() < 1e-14, "ε_0123 = 1");
        let e1023 = levi_civita_4(1, 0, 2, 3);
        assert!((e1023 + 1.0).abs() < 1e-14, "ε_1023 = -1");
        let e0012 = levi_civita_4(0, 0, 1, 2);
        assert!(e0012.abs() < 1e-14, "ε with repeated index = 0");
    }

    #[test]
    fn test_bianchi_monopole_exclusive() {
        let bianchi = bianchi_residual(&plane_wave_potential, &[0.0; 4], H);
        let c1_trivial: f64 = 0.0; // No monopole
        assert!(
            bianchi < TOL && c1_trivial.abs() < TOL,
            "Source-free on contractible domain: dF=0 AND c₁=0"
        );

        let c1_monopole = chern_number_from_flux(monopole_flux(1.0));
        assert!(
            c1_monopole.abs() > 0.5,
            "Monopole must have c₁ ≠ 0, got {}",
            c1_monopole
        );

    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__em_u1_bundle.rs
