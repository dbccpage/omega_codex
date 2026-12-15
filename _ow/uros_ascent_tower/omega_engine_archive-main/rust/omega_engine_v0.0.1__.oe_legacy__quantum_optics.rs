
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
