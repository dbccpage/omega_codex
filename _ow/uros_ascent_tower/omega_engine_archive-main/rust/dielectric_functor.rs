// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__dielectric_functor.rs bytes=15961 sha256=9f31902e298fe076714369ddb937d32d7b2c280a8215b8678549b377b2308285
//! --- yaml
//! title: dielectric_functor
//! file_name: dielectric_functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l053/
//! lambda: L053_1
//! status: Diamond
//! invariance_level: Tier 8
//! logic_system: Landau Volume VIII — Electrodynamics of Continuous Media
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 515: Dielectric Response as Sheaf-Valued Functors
//!
//! **Theorem (Main Result):**
//! Let $M$ be the spacetime manifold and $\mathbf{Open}(M)$ the site of open sets.
//! The external electric field field $E$ and the internal medium polarization $P$
//! are sections of vector bundle sheaves $\mathcal{E}$ and $\mathcal{P}$.
//!
//! The dielectric susceptibility $\chi$ is a **sheaf-valued functor** (or equivalently,
//! a natural transformation) mapping the external field sheaf to the polarization sheaf:
//!   $\chi: \mathcal{E} \to \mathcal{P}$
//!
//!   $P(U) = \chi_U(E_U) = \epsilon_0 \int_{U} \hat{\chi}(t-t') E(t') dt'$
//!
//! 1. **Locality (Sheaf Condition):** If $\chi$ is a local operator (purely spatial limit),
//!    it commutes with restriction: $\rho(\chi_U(E_U)) = \chi_V(\rho(E_U))$.
//!    The diagram commutes and $\chi$ is a valid natural transformation.
//! 2. **Non-locality (Obstruction):** If the medium has spatial dispersion (non-local
//!    response, e.g., plasmas, anomalous skin effect), polarization at $x$ depends
//!    on the field at $y$. The restriction diagram **fails to commute**: cutting the
//!    domain $U$ to $V$ removes sources $y \in U \setminus V$ that were contributing
//!    to the polarization in $V$.
//!
//! ## The Obstruction
//!
//! **H1 Spatial Dispersion Defect.**
//! The first sheaf cohomology group $H^1(\mathbf{Open}(M), \mathcal{P})$ measures the failure
//! of the polarization presheaf to glue, caused by spatial non-locality.
//!
//! - $H^1 = 0$: Local medium (no spatial dispersion). $\chi$ is a true sheaf morphism.
//!   The macroscopic Maxwell equations are exactly valid with a point-wise $\epsilon(x)$.
//! - $H^1 > 0$: Non-local medium. The polarization at $x$ requires knowledge of the
//!   field outside the local neighborhood. The macroscopic theory must be expanded
//!   to include spatial dispersion ($\epsilon(k, \omega)$ instead of $\epsilon(\omega)$).
//!
//! ## Tower Bridges
//! ```text
//! down → L060 (Category Theory: natural transformations)
//! down → L082 (Sheaf Theory: presheaf trait, gluing axiom)
//! peer → L053 (Kramers-Kronig: temporal dispersion counterpart)
//! peer → L071 (Topos Theory: subobject classifier Ω)
//!  up  → L516 (Causal Presheaf / Kramers-Kronig Analyticity)
//! ```

use std::f64::consts::PI;

// ============================================================================
// Core Types: Spacetime Site and Field Sheaves
// ============================================================================

/// A 1D spatial region (open set in $M$).
#[derive(Debug, Clone, PartialEq)]
pub struct SpatialRegion {
    pub x_min: f64,
    pub x_max: f64,
}

/// A section of the Electric Field sheaf $\mathcal{E}(U)$.
///
/// Models a localized electric field $E(x)$ over a spatial region $U$.
#[derive(Debug, Clone)]
pub struct ElectricFieldSection {
    pub domain: SpatialRegion,
    /// Amplitude of a localized Gaussian field pulse.
    pub amplitude: f64,
    /// Center position of the pulse.
    pub center: f64,
    /// Width (standard deviation) of the pulse.
    pub width: f64,
}

/// A section of the Polarization sheaf $\mathcal{P}(U)$.
///
/// Models the induced macroscopic polarization $P(x)$ over $U$.
#[derive(Debug, Clone)]
pub struct PolarizationSection {
    pub domain: SpatialRegion,
    /// The polarization values evaluated on a dense discrete grid over $U$.
    /// (x_i, P(x_i))
    pub points: Vec<(f64, f64)>,
}

/// The response kernel $\hat{\chi}(x, x')$.
///
/// Models spatial non-locality: polarization at $x$ depends on field at $x'$.
/// $P(x) = \int \chi(x, x') E(x') dx'$.
#[derive(Debug, Clone)]
pub struct SusceptibilityFunctor {
    /// Local response magnitude $\chi_0$.
    pub local_amplitude: f64,
    /// Non-local correlation length $\lambda$.
    /// If $\lambda \to 0$, response is strictly local.
    pub non_local_length: f64,
    /// Non-local coupling strength.
    pub non_local_coupling: f64,
}

/// Result of evaluating the natural transformation square.
#[derive(Debug, Clone)]
pub struct DispersionVerdict {
    /// The geometric overlap region where the defect is measured.
    pub overlap: Option<SpatialRegion>,
    /// The magnitude of the non-commutativity (H1 obstruction).
    pub h1_obstruction: f64,
    /// Whether the response is strictly local (diagram commutes).
    pub is_local: bool,
    /// Whether the medium exhibits spatial dispersion.
    pub has_spatial_dispersion: bool,
}

// ============================================================================
// Morphisms and Natural Transformations
// ============================================================================

impl SpatialRegion {
    pub fn intersect(&self, other: &SpatialRegion) -> Option<SpatialRegion> {
        let x_min = self.x_min.max(other.x_min);
        let x_max = self.x_max.min(other.x_max);
        if x_min < x_max {
            Some(SpatialRegion { x_min, x_max })
        } else {
            None
        }
    }

    pub fn length(&self) -> f64 {
        self.x_max - self.x_min
    }
}

impl ElectricFieldSection {
    /// Evaluate the electric field at point $x$.
    pub fn evaluate(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max {
            return 0.0;
        }
        let dx = x - self.center;
        self.amplitude * (-(dx * dx) / (2.0 * self.width * self.width)).exp()
    }

    /// Restriction map: $\rho_{V \hookrightarrow U}: \mathcal{E}(U) \to \mathcal{E}(V)$.
    pub fn restrict(&self, target: &SpatialRegion) -> Option<ElectricFieldSection> {
        self.domain
            .intersect(target)
            .map(|new_domain| ElectricFieldSection {
                domain: new_domain,
                amplitude: self.amplitude,
                center: self.center,
                width: self.width,
            })
    }
}

impl SusceptibilityFunctor {
    /// The sheaf-valued functor action: $\chi_U: \mathcal{E}(U) \to \mathcal{P}(U)$.
    ///
    /// Computes $P(x) = \chi_0 E(x) + \alpha \int_U e^{-|x-x'|/\lambda} E(x') dx'$.
    /// Crucially, the integral is restricted to the bounds of the domain $U$.
    pub fn apply(&self, field: &ElectricFieldSection, grid_points: usize) -> PolarizationSection {
        let u = &field.domain;
        let dx = u.length() / (grid_points as f64).max(1.0);

        let points = (0..=grid_points)
            .map(|i| {
                let x = u.x_min + (i as f64) * dx;

                // Local response
                let p_local = self.local_amplitude * field.evaluate(x);

                // Non-local response: integrated over the available domain U
                let p_nonlocal = if self.non_local_coupling.abs() > 1e-12 {
                    let mut integral = 0.0;
                    // Trapezoidal integration over U
                    for j in 0..=grid_points {
                        let xp = u.x_min + (j as f64) * dx;
                        let weight = if j == 0 || j == grid_points { 0.5 } else { 1.0 };
                        let kernel = (-(x - xp).abs() / self.non_local_length).exp();
                        integral += weight * kernel * field.evaluate(xp) * dx;
                    }
                    self.non_local_coupling * integral
                } else {
                    0.0
                };

                (x, p_local + p_nonlocal)
            })
            .collect();

        PolarizationSection {
            domain: u.clone(),
            points,
        }
    }
}

impl PolarizationSection {
    /// Evaluate the pre-computed polarization at $x$ (nearest neighbor interpolation).
    pub fn evaluate_grid(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max || self.points.is_empty() {
            return 0.0;
        }

        // Find nearest point
        self.points
            .iter()
            .min_by(|a, b| (a.0 - x).abs().partial_cmp(&(b.0 - x).abs()).unwrap())
            .map(|(_, p)| *p)
            .unwrap_or(0.0)
    }

    /// Restriction map: $\rho_{V \hookrightarrow U}: \mathcal{P}(U) \to \mathcal{P}(V)$.
    pub fn restrict(&self, target: &SpatialRegion) -> Option<PolarizationSection> {
        self.domain.intersect(target).map(|new_domain| {
            let filtered_points = self
                .points
                .iter()
                .filter(|(x, _)| *x >= new_domain.x_min && *x <= new_domain.x_max)
                .cloned()
                .collect();

            PolarizationSection {
                domain: new_domain,
                points: filtered_points,
            }
        })
    }
}

// ============================================================================
// The Obstruction: Naturality Square Commutativity
// ============================================================================

/// **Theorem (Spatial Dispersion is a Naturality Obstruction):**
///
/// Evaluate whether the naturality square commutes for $V \hookrightarrow U$:
///
/// ```text
///      E(U) ───χ_U───> P(U)
///       │               │
///      ρ_E             ρ_P
///       │               │
///      E(V) ───χ_V───> P(V)
/// ```
///
/// Path 1 (Apply then Restrict): $P_{1} = \rho_P(\chi_U(E_U))$
/// Path 2 (Restrict then Apply): $P_{2} = \chi_V(\rho_E(E_U))$
///
/// If $\chi$ is local, $P_1 = P_2$ on $V$. The square commutes.
/// If $\chi$ has spatial dispersion, boundaries of $V$ cut off non-local
/// integral contributions from $U \setminus V$, so $P_1 \neq P_2$.
pub fn evaluate_naturality_square(
    functor: &SusceptibilityFunctor,
    field_u: &ElectricFieldSection,
    subdomain_v: &SpatialRegion,
) -> DispersionVerdict {
    // Check if V is actually a subdomain of U's support
    let overlap = field_u.domain.intersect(subdomain_v);
    if overlap.is_none() {
        return DispersionVerdict {
            overlap: None,
            h1_obstruction: 0.0,
            is_local: true,
            has_spatial_dispersion: false,
        };
    }
    let target = overlap.unwrap();

    // The grid resolution for integral evaluation
    let grid_points = 500;

    // PATH 1: Apply over U, then restrict to V
    let p_u = functor.apply(field_u, grid_points);
    let p1 = p_u.restrict(&target); // This is P_1 on V

    // PATH 2: Restrict E to V, then apply over V
    let e_v = field_u.restrict(&target).unwrap();
    let p2 = functor.apply(&e_v, grid_points); // This is P_2 on V

    // Compare P_1 and P_2 on V
    let mut max_defect = 0.0_f64;

    if let Some(p1_section) = p1 {
        // Evaluate defect on a coarse grid across V
        let num_samples = 50;
        let dx = target.length() / num_samples as f64;

        for i in 0..=num_samples {
            let x = target.x_min + (i as f64) * dx;
            let val1 = p1_section.evaluate_grid(x);
            let val2 = p2.evaluate_grid(x);
            max_defect = max_defect.max((val1 - val2).abs());
        }
    }

    let h1 = max_defect;
    let is_local = h1 < 1e-5;

    DispersionVerdict {
        overlap: Some(target),
        h1_obstruction: h1,
        is_local,
        has_spatial_dispersion: !is_local,
    }
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Theorem: Local Media ⟹ Naturality Square Commutes ═══

    #[test]
    fn test_local_response_commutes() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 2.0,
            non_local_length: 0.0,
            non_local_coupling: 0.0,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 0.0,
            width: 2.0,
        };

        let subdomain = SpatialRegion {
            x_min: -2.0,
            x_max: 2.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            verdict.is_local,
            "Local susceptibility should commute with restriction, H1 = {}",
            verdict.h1_obstruction
        );
        assert!(
            !verdict.has_spatial_dispersion,
            "Local response has no spatial dispersion"
        );
        assert!(verdict.h1_obstruction < 1e-10, "Defect is identically zero");
    }

    // ═══ Theorem: Spatial Dispersion ⟹ Naturality Square Fails ═══

    #[test]
    fn test_nonlocal_response_fails_commutativity() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 5.0, // Strong spatial non-locality
            non_local_coupling: 0.5,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -20.0,
                x_max: 20.0,
            },
            amplitude: 1.0,
            center: 5.0, // Pulse center is outside V
            width: 3.0,
        };

        // Restrict to a domain V that cuts off the main field pulse.
        // P1 will "feel" the pulse from outside via the non-local integral.
        // P2 will not, because the field is restricted to V before applying χ.
        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            !verdict.is_local,
            "Non-local susceptibility fails to commute with restriction."
        );
        assert!(
            verdict.has_spatial_dispersion,
            "Spatial dispersion correctly detected."
        );
        assert!(
            verdict.h1_obstruction > 0.1,
            "H1 obstruction must be strictly positive: {}",
            verdict.h1_obstruction
        );
    }

    // ═══ Theorem: H1 Defect Decays with Coupling Strength ═══

    #[test]
    fn test_h1_scales_with_dispersion_coupling() {
        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 2.0,
            width: 1.0,
        };
        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };

        let functor_weak = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.1,
        };
        let verdict_weak = evaluate_naturality_square(&functor_weak, &field, &subdomain);

        let functor_strong = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.5,
        };
        let verdict_strong = evaluate_naturality_square(&functor_strong, &field, &subdomain);

        assert!(
            verdict_strong.h1_obstruction > verdict_weak.h1_obstruction,
            "Stronger non-local coupling produces larger H1 obstruction."
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__dielectric_functor.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dielectric_functor.rs bytes=8896 sha256=493dde441904cf085a5496153a1665538e610342fb4aa293ecc44ce88a85afa9

use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub struct SpatialRegion {
    pub x_min: f64,
    pub x_max: f64,
}

#[derive(Debug, Clone)]
pub struct ElectricFieldSection {
    pub domain: SpatialRegion,
    pub amplitude: f64,
    pub center: f64,
    pub width: f64,
}

#[derive(Debug, Clone)]
pub struct PolarizationSection {
    pub domain: SpatialRegion,
    pub points: Vec<(f64, f64)>,
}

#[derive(Debug, Clone)]
pub struct SusceptibilityFunctor {
    pub local_amplitude: f64,
    pub non_local_length: f64,
    pub non_local_coupling: f64,
}

#[derive(Debug, Clone)]
pub struct DispersionVerdict {
    pub overlap: Option<SpatialRegion>,
    pub h1_obstruction: f64,
    pub is_local: bool,
    pub has_spatial_dispersion: bool,
}

impl SpatialRegion {
    pub fn intersect(&self, other: &SpatialRegion) -> Option<SpatialRegion> {
        let x_min = self.x_min.max(other.x_min);
        let x_max = self.x_max.min(other.x_max);
        if x_min < x_max {
            Some(SpatialRegion { x_min, x_max })
        } else {
            None
        }
    }

    pub fn length(&self) -> f64 {
        self.x_max - self.x_min
    }
}

impl ElectricFieldSection {
    pub fn evaluate(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max {
            return 0.0;
        }
        let dx = x - self.center;
        self.amplitude * (-(dx * dx) / (2.0 * self.width * self.width)).exp()
    }

    pub fn restrict(&self, target: &SpatialRegion) -> Option<ElectricFieldSection> {
        self.domain
            .intersect(target)
            .map(|new_domain| ElectricFieldSection {
                domain: new_domain,
                amplitude: self.amplitude,
                center: self.center,
                width: self.width,
            })
    }
}

impl SusceptibilityFunctor {
    pub fn apply(&self, field: &ElectricFieldSection, grid_points: usize) -> PolarizationSection {
        let u = &field.domain;
        let dx = u.length() / (grid_points as f64).max(1.0);

        let points = (0..=grid_points)
            .map(|i| {
                let x = u.x_min + (i as f64) * dx;

                let p_local = self.local_amplitude * field.evaluate(x);

                let p_nonlocal = if self.non_local_coupling.abs() > 1e-12 {
                    let mut integral = 0.0;
                    for j in 0..=grid_points {
                        let xp = u.x_min + (j as f64) * dx;
                        let weight = if j == 0 || j == grid_points { 0.5 } else { 1.0 };
                        let kernel = (-(x - xp).abs() / self.non_local_length).exp();
                        integral += weight * kernel * field.evaluate(xp) * dx;
                    }
                    self.non_local_coupling * integral
                } else {
                    0.0
                };

                (x, p_local + p_nonlocal)
            })
            .collect();

        PolarizationSection {
            domain: u.clone(),
            points,
        }
    }
}

impl PolarizationSection {
    pub fn evaluate_grid(&self, x: f64) -> f64 {
        if x < self.domain.x_min || x > self.domain.x_max || self.points.is_empty() {
            return 0.0;
        }

        self.points
            .iter()
            .min_by(|a, b| (a.0 - x).abs().partial_cmp(&(b.0 - x).abs()).unwrap())
            .map(|(_, p)| *p)
            .unwrap_or(0.0)
    }

    pub fn restrict(&self, target: &SpatialRegion) -> Option<PolarizationSection> {
        self.domain.intersect(target).map(|new_domain| {
            let filtered_points = self
                .points
                .iter()
                .filter(|(x, _)| *x >= new_domain.x_min && *x <= new_domain.x_max)
                .cloned()
                .collect();

            PolarizationSection {
                domain: new_domain,
                points: filtered_points,
            }
        })
    }
}

pub fn evaluate_naturality_square(
    functor: &SusceptibilityFunctor,
    field_u: &ElectricFieldSection,
    subdomain_v: &SpatialRegion,
) -> DispersionVerdict {
    let overlap = field_u.domain.intersect(subdomain_v);
    if overlap.is_none() {
        return DispersionVerdict {
            overlap: None,
            h1_obstruction: 0.0,
            is_local: true,
            has_spatial_dispersion: false,
        };
    }
    let target = overlap.unwrap();

    let grid_points = 500;

    let p_u = functor.apply(field_u, grid_points);
    let p1 = p_u.restrict(&target); // This is P_1 on V

    let e_v = field_u.restrict(&target).unwrap();
    let p2 = functor.apply(&e_v, grid_points); // This is P_2 on V

    let mut max_defect = 0.0_f64;

    if let Some(p1_section) = p1 {
        let num_samples = 50;
        let dx = target.length() / num_samples as f64;

        for i in 0..=num_samples {
            let x = target.x_min + (i as f64) * dx;
            let val1 = p1_section.evaluate_grid(x);
            let val2 = p2.evaluate_grid(x);
            max_defect = max_defect.max((val1 - val2).abs());
        }
    }

    let h1 = max_defect;
    let is_local = h1 < 1e-5;

    DispersionVerdict {
        overlap: Some(target),
        h1_obstruction: h1,
        is_local,
        has_spatial_dispersion: !is_local,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_local_response_commutes() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 2.0,
            non_local_length: 0.0,
            non_local_coupling: 0.0,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 0.0,
            width: 2.0,
        };

        let subdomain = SpatialRegion {
            x_min: -2.0,
            x_max: 2.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            verdict.is_local,
            "Local susceptibility should commute with restriction, H1 = {}",
            verdict.h1_obstruction
        );
        assert!(
            !verdict.has_spatial_dispersion,
            "Local response has no spatial dispersion"
        );
        assert!(verdict.h1_obstruction < 1e-10, "Defect is identically zero");
    }

    #[test]
    fn test_nonlocal_response_fails_commutativity() {
        let functor = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 5.0, // Strong spatial non-locality
            non_local_coupling: 0.5,
        };

        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -20.0,
                x_max: 20.0,
            },
            amplitude: 1.0,
            center: 5.0, // Pulse center is outside V
            width: 3.0,
        };

        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };
        let verdict = evaluate_naturality_square(&functor, &field, &subdomain);

        assert!(
            !verdict.is_local,
            "Non-local susceptibility fails to commute with restriction."
        );
        assert!(
            verdict.has_spatial_dispersion,
            "Spatial dispersion correctly detected."
        );
        assert!(
            verdict.h1_obstruction > 0.1,
            "H1 obstruction must be strictly positive: {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_h1_scales_with_dispersion_coupling() {
        let field = ElectricFieldSection {
            domain: SpatialRegion {
                x_min: -10.0,
                x_max: 10.0,
            },
            amplitude: 1.0,
            center: 2.0,
            width: 1.0,
        };
        let subdomain = SpatialRegion {
            x_min: -5.0,
            x_max: 0.0,
        };

        let functor_weak = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.1,
        };
        let verdict_weak = evaluate_naturality_square(&functor_weak, &field, &subdomain);

        let functor_strong = SusceptibilityFunctor {
            local_amplitude: 1.0,
            non_local_length: 2.0,
            non_local_coupling: 0.5,
        };
        let verdict_strong = evaluate_naturality_square(&functor_strong, &field, &subdomain);

        assert!(
            verdict_strong.h1_obstruction > verdict_weak.h1_obstruction,
            "Stronger non-local coupling produces larger H1 obstruction."
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dielectric_functor.rs
