// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_3__quantum_optics.rs bytes=15515 sha256=a5898183b1922b5241ec7d46d40d40cd196848506a17f37ff959b80a6c37df9e
//! # Quantum Optics: Coherent States, Squeezing, and Cavity QED
//! status: Coal
//! invariance_level: Tier 6
//!
//! Implements quantum optics fundamentals: coherent states (displaced vacuum
//! with Poisson statistics), squeezed states (sub-vacuum noise), beam splitter
//! SU(2) transformation, Hong-Ou-Mandel bunching, and Jaynes-Cummings model.
//!
//! ## Mathematical Content
//!
//! **Coherent States:**
//!   |alpha> = D(alpha)|0> = exp(alpha*a† - alpha*a)|0>
//!   Poisson statistics: P(n) = e^{-|alpha|^2} * |alpha|^{2n} / n!
//!   Mandel Q = 0 (Poissonian).
//!
//! **Squeezed States:**
//!   |xi> = S(xi)|0> where S(xi) = exp((xi*a†² - xi*a²)/2)
//!   Quadrature variance: Delta X_1 = e^{-r}/2, Delta X_2 = e^{r}/2
//!   where r = |xi| is the squeezing parameter.
//!
//! **Beam Splitter:**
//!   BS(theta, phi) in SU(2): (a_out, b_out) = U(theta,phi) (a_in, b_in)
//!   50:50 BS at theta = pi/4 for Hong-Ou-Mandel.
//!
//! **Jaynes-Cummings Model:**
//!   H = omega_c a†a + omega_a sigma_z/2 + g(a†sigma_- + a sigma_+)
//!   Rabi frequency: Omega_n = 2*g*sqrt(n+1)
//!   Collapse-revival at large n-bar.
//!
//! ## Composition from Tower
//!
//! - L058: quantum mechanics (Fock space, creation/annihilation operators)
//! - L059: QFT basics (field quantization)

use std::f64::consts::PI;

// ============================================================================
// Fock Space and Photon Statistics
// ============================================================================

/// Compute factorial for small non-negative integers.
fn factorial(n: u32) -> f64 {
    (1..=n).fold(1.0_f64, |acc, k| acc * k as f64)
}

/// Poisson distribution P(n; lambda) = e^{-lambda} * lambda^n / n!
///
/// This is the photon number distribution for coherent states.
pub fn poisson_distribution(n: u32, mean: f64) -> f64 {
    if mean < 0.0 {
        return 0.0;
    }
    (-mean).exp() * mean.powi(n as i32) / factorial(n)
}

/// Mandel Q parameter: Q = (<n^2> - <n>^2 - <n>) / <n>
///
/// Q = 0: Poissonian (coherent state)
/// Q < 0: sub-Poissonian (non-classical, e.g., Fock states, squeezed)
/// Q > 0: super-Poissonian (thermal/bunched)
pub fn mandel_q(variance: f64, mean: f64) -> f64 {
    if mean <= 0.0 {
        return 0.0;
    }
    (variance - mean) / mean
}

// ============================================================================
// Coherent States
// ============================================================================

/// Coherent state properties.
///
/// |alpha> is an eigenstate of the annihilation operator: a|alpha> = alpha|alpha>.
/// Mean photon number: <n> = |alpha|^2.
/// Variance: <(Delta n)^2> = |alpha|^2 (Poissonian).
#[derive(Debug, Clone)]
pub struct CoherentState {
    /// Complex amplitude (we store |alpha|^2 = mean photon number).
    pub alpha_squared: f64,
}

impl CoherentState {
    /// Create a coherent state with given mean photon number.
    pub fn new(mean_photon: f64) -> Self {
        Self {
            alpha_squared: mean_photon,
        }
    }

    /// Mean photon number <n> = |alpha|^2.
    pub fn mean_photon(&self) -> f64 {
        self.alpha_squared
    }

    /// Variance of photon number: Var(n) = |alpha|^2 (Poissonian).
    pub fn variance(&self) -> f64 {
        self.alpha_squared
    }

    /// Mandel Q parameter: Q = 0 for coherent states.
    pub fn mandel_q(&self) -> f64 {
        mandel_q(self.variance(), self.mean_photon())
    }

    /// Photon number distribution P(n).
    pub fn photon_number_probability(&self, n: u32) -> f64 {
        poisson_distribution(n, self.alpha_squared)
    }

    /// Quadrature variances: Delta X_1 = Delta X_2 = 1/2 (vacuum level).
    pub fn quadrature_variance(&self) -> f64 {
        0.5 // vacuum noise level (shot noise)
    }
}

// ============================================================================
// Squeezed States
// ============================================================================

/// Squeezed state properties.
///
/// S(xi)|0> where xi = r * exp(i*theta).
/// One quadrature squeezed below vacuum, the other amplified.
/// Heisenberg: Delta X_1 * Delta X_2 >= 1/4.
#[derive(Debug, Clone)]
pub struct SqueezedState {
    /// Squeezing parameter r >= 0.
    pub r: f64,
    /// Mean photon number from coherent displacement (if any).
    pub coherent_alpha_sq: f64,
}

impl SqueezedState {
    /// Create a squeezed vacuum with squeezing parameter r.
    pub fn vacuum_squeezed(r: f64) -> Self {
        Self {
            r: r.abs(),
            coherent_alpha_sq: 0.0,
        }
    }

    /// Squeezed quadrature variance: e^{-2r}/4 (below vacuum 1/4).
    pub fn squeezed_variance(&self) -> f64 {
        (-2.0 * self.r).exp() / 4.0
    }

    /// Anti-squeezed quadrature variance: e^{2r}/4 (above vacuum 1/4).
    pub fn anti_squeezed_variance(&self) -> f64 {
        (2.0 * self.r).exp() / 4.0
    }

    /// Heisenberg product: Delta X_1 * Delta X_2 = 1/4 (minimum uncertainty).
    pub fn heisenberg_product(&self) -> f64 {
        self.squeezed_variance() * self.anti_squeezed_variance()
    }

    /// Mean photon number from squeezing alone: <n> = sinh^2(r).
    pub fn mean_photon_from_squeezing(&self) -> f64 {
        self.r.sinh().powi(2)
    }

    /// Total mean photon number.
    pub fn mean_photon(&self) -> f64 {
        self.coherent_alpha_sq + self.mean_photon_from_squeezing()
    }
}

// ============================================================================
// Beam Splitter
// ============================================================================

/// Beam splitter transformation (SU(2) matrix).
///
/// A lossless beam splitter with reflectivity theta and phase phi:
///   a_out = cos(theta) * a_in + e^{i*phi} * sin(theta) * b_in
///   b_out = -e^{-i*phi} * sin(theta) * a_in + cos(theta) * b_in
///
/// Unitarity: |a_out|^2 + |b_out|^2 = |a_in|^2 + |b_in|^2.
#[derive(Debug, Clone)]
pub struct BeamSplitter {
    /// Mixing angle (theta = pi/4 for 50:50).
    pub theta: f64,
    /// Relative phase.
    pub phi: f64,
}

impl BeamSplitter {
    /// Create a 50:50 beam splitter (theta = pi/4, phi = 0).
    pub fn balanced() -> Self {
        Self {
            theta: PI / 4.0,
            phi: 0.0,
        }
    }

    /// Reflectivity R = sin^2(theta).
    pub fn reflectivity(&self) -> f64 {
        self.theta.sin().powi(2)
    }

    /// Transmissivity T = cos^2(theta).
    pub fn transmissivity(&self) -> f64 {
        self.theta.cos().powi(2)
    }

    /// Verify unitarity: R + T = 1.
    pub fn is_unitary(&self) -> bool {
        (self.reflectivity() + self.transmissivity() - 1.0).abs() < 1e-14
    }

    /// Transform input intensities (n_a, n_b) through beam splitter.
    ///
    /// For classical (coherent) inputs:
    ///   n_a_out = T * n_a + R * n_b
    ///   n_b_out = R * n_a + T * n_b
    pub fn transform_classical(&self, n_a: f64, n_b: f64) -> (f64, f64) {
        let t = self.transmissivity();
        let r = self.reflectivity();
        (t * n_a + r * n_b, r * n_a + t * n_b)
    }
}

// ============================================================================
// Hong-Ou-Mandel Effect
// ============================================================================

/// Hong-Ou-Mandel effect: two indistinguishable photons on a 50:50 BS.
///
/// Input: |1,1> (one photon in each port).
/// Output: (|2,0> + |0,2>) / sqrt(2) — photons ALWAYS exit together.
///
/// The |1,1> output has zero probability — this is the HOM dip.
/// Visibility V = 1 for perfectly indistinguishable photons.
pub struct HongOuMandel;

impl HongOuMandel {
    /// HOM coincidence probability for a beam splitter with given parameters.
    ///
    /// For a 50:50 BS with indistinguishable photons: P_coinc = 0.
    /// For distinguishable photons: P_coinc = 0.5.
    ///
    /// P_coinc = R^2 + T^2 - 2*R*T*|overlap|^2
    /// where overlap = 1 for indistinguishable, 0 for distinguishable.
    pub fn coincidence_probability(bs: &BeamSplitter, overlap: f64) -> f64 {
        let r = bs.reflectivity();
        let t = bs.transmissivity();
        r * r + t * t - 2.0 * r * t * overlap * overlap
    }

    /// HOM visibility: V = (P_dist - P_indist) / P_dist.
    /// V = 1 for perfect indistinguishability at 50:50 BS.
    pub fn visibility(bs: &BeamSplitter) -> f64 {
        let p_dist = Self::coincidence_probability(bs, 0.0);
        let p_indist = Self::coincidence_probability(bs, 1.0);
        if p_dist == 0.0 {
            return 0.0;
        }
        (p_dist - p_indist) / p_dist
    }
}

// ============================================================================
// Jaynes-Cummings Model
// ============================================================================

/// Jaynes-Cummings model: single atom + single cavity mode.
///
/// H = omega_c * a†a + omega_a * sigma_z/2 + g*(a† sigma_- + a sigma_+)
///
/// Eigenvalues (dressed states):
///   E_{n,+} = (n+1/2)*omega_c + Omega_n/2
///   E_{n,-} = (n+1/2)*omega_c - Omega_n/2
///
/// where Omega_n = sqrt(delta^2 + 4*g^2*(n+1)) is the generalized Rabi frequency
/// and delta = omega_a - omega_c is the detuning.
#[derive(Debug, Clone)]
pub struct JaynesCummings {
    /// Cavity frequency omega_c.
    pub omega_c: f64,
    /// Atom transition frequency omega_a.
    pub omega_a: f64,
    /// Coupling strength g.
    pub g: f64,
}

impl JaynesCummings {
    /// Detuning delta = omega_a - omega_c.
    pub fn detuning(&self) -> f64 {
        self.omega_a - self.omega_c
    }

    /// Generalized Rabi frequency for n photons.
    ///
    /// Omega_n = sqrt(delta^2 + 4*g^2*(n+1))
    /// At resonance (delta=0): Omega_n = 2*g*sqrt(n+1)
    pub fn rabi_frequency(&self, n: u32) -> f64 {
        let delta = self.detuning();
        (delta * delta + 4.0 * self.g * self.g * (n as f64 + 1.0)).sqrt()
    }

    /// Vacuum Rabi splitting: the splitting between dressed states at n=0.
    /// At resonance: 2*g (the vacuum Rabi splitting).
    pub fn vacuum_rabi_splitting(&self) -> f64 {
        self.rabi_frequency(0)
    }

    /// Rabi oscillation: probability of finding atom excited at time t
    /// starting from |e, n> state.
    ///
    /// P_e(t) = cos^2(Omega_n * t / 2)
    pub fn excitation_probability(&self, n: u32, t: f64) -> f64 {
        let omega_n = self.rabi_frequency(n);
        (omega_n * t / 2.0).cos().powi(2)
    }

    /// At resonance, the Rabi frequency scales as sqrt(n+1).
    /// This is a key quantum signature: the interaction strength
    /// depends on the photon number.
    pub fn resonant_rabi_frequency(&self, n: u32) -> f64 {
        2.0 * self.g * ((n as f64 + 1.0).sqrt())
    }
}

// ============================================================================
// H1 Diagnostic
// ============================================================================

/// Compute H1 obstruction for a quantum optical state.
///
/// H1 = |Mandel Q| measures deviation from classical coherent light.
/// H1 = 0 for coherent states (Poissonian statistics).
/// H1 > 0 for non-classical (sub-Poissonian) or super-classical (bunched) states.
pub fn h1_quantum_optics(variance: f64, mean: f64) -> f64 {
    mandel_q(variance, mean).abs()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_is_poissonian() {
        let coh = CoherentState::new(10.0);
        let q = coh.mandel_q();
        assert!(q.abs() < 1e-10, "Coherent state Q should be 0, got {}", q);
    }

    #[test]
    fn test_squeezed_beats_vacuum() {
        let sq = SqueezedState::vacuum_squeezed(1.0);
        let vacuum_variance = 0.25; // Delta X^2 = 1/4 for vacuum
        assert!(
            sq.squeezed_variance() < vacuum_variance,
            "Squeezed variance {} should be below vacuum {}",
            sq.squeezed_variance(),
            vacuum_variance
        );
    }

    #[test]
    fn test_heisenberg_saturated() {
        // Squeezed vacuum is minimum-uncertainty: Delta X_1 * Delta X_2 = 1/4
        let sq = SqueezedState::vacuum_squeezed(2.0);
        let product = sq.heisenberg_product();
        let expected = 1.0 / 16.0; // (1/4)^2 since we store variances as Delta X^2
        assert!(
            (product - expected).abs() < 1e-12,
            "Heisenberg product should be 1/16, got {}",
            product
        );
    }

    #[test]
    fn test_hom_100_percent_visibility() {
        let bs = BeamSplitter::balanced();
        let visibility = HongOuMandel::visibility(&bs);
        assert!(
            (visibility - 1.0).abs() < 1e-10,
            "HOM visibility should be 1.0 at 50:50 BS, got {}",
            visibility
        );
    }

    #[test]
    fn test_hom_zero_coincidence_indistinguishable() {
        let bs = BeamSplitter::balanced();
        let p_coinc = HongOuMandel::coincidence_probability(&bs, 1.0);
        assert!(
            p_coinc.abs() < 1e-14,
            "Coincidence probability should be 0 for indistinguishable photons, got {}",
            p_coinc
        );
    }

    #[test]
    fn test_beam_splitter_unitarity() {
        let bs = BeamSplitter {
            theta: 0.3,
            phi: 0.7,
        };
        assert!(bs.is_unitary(), "Beam splitter must be unitary");

        // Energy conservation: total output = total input
        let (out_a, out_b) = bs.transform_classical(3.0, 5.0);
        assert!(
            (out_a + out_b - 8.0).abs() < 1e-10,
            "Total photons must be conserved: got {}",
            out_a + out_b
        );
    }

    #[test]
    fn test_rabi_frequency_scales_sqrt_n_plus_1() {
        let jc = JaynesCummings {
            omega_c: 10.0,
            omega_a: 10.0, // resonance
            g: 0.1,
        };

        // At resonance: Omega_n = 2*g*sqrt(n+1)
        let omega_0 = jc.resonant_rabi_frequency(0);
        let omega_3 = jc.resonant_rabi_frequency(3);
        let ratio = omega_3 / omega_0;
        let expected_ratio = 2.0; // sqrt(4)/sqrt(1) = 2
        assert!(
            (ratio - expected_ratio).abs() < 1e-10,
            "Rabi frequency ratio should be 2.0, got {}",
            ratio
        );
    }

    #[test]
    fn test_vacuum_rabi_splitting() {
        let jc = JaynesCummings {
            omega_c: 10.0,
            omega_a: 10.0,
            g: 0.5,
        };
        // At resonance: vacuum Rabi splitting = 2*g
        let splitting = jc.vacuum_rabi_splitting();
        let expected = 2.0 * jc.g; // delta=0, so Omega_0 = 2g*sqrt(1) = 2g
        assert!(
            (splitting - expected).abs() < 1e-10,
            "Vacuum Rabi splitting should be 2g={}, got {}",
            expected,
            splitting
        );
    }

    #[test]
    fn test_h1_coherent_is_zero() {
        let coh = CoherentState::new(5.0);
        let h1 = h1_quantum_optics(coh.variance(), coh.mean_photon());
        assert!(h1 < 1e-10, "H1 for coherent state should be 0, got {}", h1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_3__quantum_optics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_optics.rs bytes=7689 sha256=1425b30e40814f9699711e11a878b515577738dd7a444d1bbe031e2953e4f81f

use std::f64::consts::PI;

fn factorial(n: u32) -> f64 {
    (1..=n).fold(1.0_f64, |acc, k| acc * k as f64)
}

pub fn poisson_distribution(n: u32, mean: f64) -> f64 {
    if mean < 0.0 {
        return 0.0;
    }
    (-mean).exp() * mean.powi(n as i32) / factorial(n)
}

pub fn mandel_q(variance: f64, mean: f64) -> f64 {
    if mean <= 0.0 {
        return 0.0;
    }
    (variance - mean) / mean
}

#[derive(Debug, Clone)]
pub struct CoherentState {
    pub alpha_squared: f64,
}

impl CoherentState {
    pub fn new(mean_photon: f64) -> Self {
        Self {
            alpha_squared: mean_photon,
        }
    }

    pub fn mean_photon(&self) -> f64 {
        self.alpha_squared
    }

    pub fn variance(&self) -> f64 {
        self.alpha_squared
    }

    pub fn mandel_q(&self) -> f64 {
        mandel_q(self.variance(), self.mean_photon())
    }

    pub fn photon_number_probability(&self, n: u32) -> f64 {
        poisson_distribution(n, self.alpha_squared)
    }

    pub fn quadrature_variance(&self) -> f64 {
        0.5 // vacuum noise level (shot noise)
    }
}

#[derive(Debug, Clone)]
pub struct SqueezedState {
    pub r: f64,
    pub coherent_alpha_sq: f64,
}

impl SqueezedState {
    pub fn vacuum_squeezed(r: f64) -> Self {
        Self {
            r: r.abs(),
            coherent_alpha_sq: 0.0,
        }
    }

    pub fn squeezed_variance(&self) -> f64 {
        (-2.0 * self.r).exp() / 4.0
    }

    pub fn anti_squeezed_variance(&self) -> f64 {
        (2.0 * self.r).exp() / 4.0
    }

    pub fn heisenberg_product(&self) -> f64 {
        self.squeezed_variance() * self.anti_squeezed_variance()
    }

    pub fn mean_photon_from_squeezing(&self) -> f64 {
        self.r.sinh().powi(2)
    }

    pub fn mean_photon(&self) -> f64 {
        self.coherent_alpha_sq + self.mean_photon_from_squeezing()
    }
}

#[derive(Debug, Clone)]
pub struct BeamSplitter {
    pub theta: f64,
    pub phi: f64,
}

impl BeamSplitter {
    pub fn balanced() -> Self {
        Self {
            theta: PI / 4.0,
            phi: 0.0,
        }
    }

    pub fn reflectivity(&self) -> f64 {
        self.theta.sin().powi(2)
    }

    pub fn transmissivity(&self) -> f64 {
        self.theta.cos().powi(2)
    }

    pub fn is_unitary(&self) -> bool {
        (self.reflectivity() + self.transmissivity() - 1.0).abs() < 1e-14
    }

    pub fn transform_classical(&self, n_a: f64, n_b: f64) -> (f64, f64) {
        let t = self.transmissivity();
        let r = self.reflectivity();
        (t * n_a + r * n_b, r * n_a + t * n_b)
    }
}

pub struct HongOuMandel;

impl HongOuMandel {
    pub fn coincidence_probability(bs: &BeamSplitter, overlap: f64) -> f64 {
        let r = bs.reflectivity();
        let t = bs.transmissivity();
        r * r + t * t - 2.0 * r * t * overlap * overlap
    }

    pub fn visibility(bs: &BeamSplitter) -> f64 {
        let p_dist = Self::coincidence_probability(bs, 0.0);
        let p_indist = Self::coincidence_probability(bs, 1.0);
        if p_dist == 0.0 {
            return 0.0;
        }
        (p_dist - p_indist) / p_dist
    }
}

#[derive(Debug, Clone)]
pub struct JaynesCummings {
    pub omega_c: f64,
    pub omega_a: f64,
    pub g: f64,
}

impl JaynesCummings {
    pub fn detuning(&self) -> f64 {
        self.omega_a - self.omega_c
    }

    pub fn rabi_frequency(&self, n: u32) -> f64 {
        let delta = self.detuning();
        (delta * delta + 4.0 * self.g * self.g * (n as f64 + 1.0)).sqrt()
    }

    pub fn vacuum_rabi_splitting(&self) -> f64 {
        self.rabi_frequency(0)
    }

    pub fn excitation_probability(&self, n: u32, t: f64) -> f64 {
        let omega_n = self.rabi_frequency(n);
        (omega_n * t / 2.0).cos().powi(2)
    }

    pub fn resonant_rabi_frequency(&self, n: u32) -> f64 {
        2.0 * self.g * ((n as f64 + 1.0).sqrt())
    }
}

pub fn h1_quantum_optics(variance: f64, mean: f64) -> f64 {
    mandel_q(variance, mean).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_is_poissonian() {
        let coh = CoherentState::new(10.0);
        let q = coh.mandel_q();
        assert!(q.abs() < 1e-10, "Coherent state Q should be 0, got {}", q);
    }

    #[test]
    fn test_squeezed_beats_vacuum() {
        let sq = SqueezedState::vacuum_squeezed(1.0);
        let vacuum_variance = 0.25; // Delta X^2 = 1/4 for vacuum
        assert!(
            sq.squeezed_variance() < vacuum_variance,
            "Squeezed variance {} should be below vacuum {}",
            sq.squeezed_variance(),
            vacuum_variance
        );
    }

    #[test]
    fn test_heisenberg_saturated() {
        let sq = SqueezedState::vacuum_squeezed(2.0);
        let product = sq.heisenberg_product();
        let expected = 1.0 / 16.0; // (1/4)^2 since we store variances as Delta X^2
        assert!(
            (product - expected).abs() < 1e-12,
            "Heisenberg product should be 1/16, got {}",
            product
        );
    }

    #[test]
    fn test_hom_100_percent_visibility() {
        let bs = BeamSplitter::balanced();
        let visibility = HongOuMandel::visibility(&bs);
        assert!(
            (visibility - 1.0).abs() < 1e-10,
            "HOM visibility should be 1.0 at 50:50 BS, got {}",
            visibility
        );
    }

    #[test]
    fn test_hom_zero_coincidence_indistinguishable() {
        let bs = BeamSplitter::balanced();
        let p_coinc = HongOuMandel::coincidence_probability(&bs, 1.0);
        assert!(
            p_coinc.abs() < 1e-14,
            "Coincidence probability should be 0 for indistinguishable photons, got {}",
            p_coinc
        );
    }

    #[test]
    fn test_beam_splitter_unitarity() {
        let bs = BeamSplitter {
            theta: 0.3,
            phi: 0.7,
        };
        assert!(bs.is_unitary(), "Beam splitter must be unitary");

        let (out_a, out_b) = bs.transform_classical(3.0, 5.0);
        assert!(
            (out_a + out_b - 8.0).abs() < 1e-10,
            "Total photons must be conserved: got {}",
            out_a + out_b
        );
    }

    #[test]
    fn test_rabi_frequency_scales_sqrt_n_plus_1() {
        let jc = JaynesCummings {
            omega_c: 10.0,
            omega_a: 10.0, // resonance
            g: 0.1,
        };

        let omega_0 = jc.resonant_rabi_frequency(0);
        let omega_3 = jc.resonant_rabi_frequency(3);
        let ratio = omega_3 / omega_0;
        let expected_ratio = 2.0; // sqrt(4)/sqrt(1) = 2
        assert!(
            (ratio - expected_ratio).abs() < 1e-10,
            "Rabi frequency ratio should be 2.0, got {}",
            ratio
        );
    }

    #[test]
    fn test_vacuum_rabi_splitting() {
        let jc = JaynesCummings {
            omega_c: 10.0,
            omega_a: 10.0,
            g: 0.5,
        };
        let splitting = jc.vacuum_rabi_splitting();
        let expected = 2.0 * jc.g; // delta=0, so Omega_0 = 2g*sqrt(1) = 2g
        assert!(
            (splitting - expected).abs() < 1e-10,
            "Vacuum Rabi splitting should be 2g={}, got {}",
            expected,
            splitting
        );
    }

    #[test]
    fn test_h1_coherent_is_zero() {
        let coh = CoherentState::new(5.0);
        let h1 = h1_quantum_optics(coh.variance(), coh.mean_photon());
        assert!(h1 < 1e-10, "H1 for coherent state should be 0, got {}", h1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_optics.rs
