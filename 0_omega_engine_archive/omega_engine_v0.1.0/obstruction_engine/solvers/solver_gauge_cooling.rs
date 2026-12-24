//! solver_gauge_cooling.rs
//!
//! Gauge cooling unitarity preservation (polar projection and adaptive α).

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "SOLVER_GAUGE_COOLING";

use nalgebra::Matrix3;
use nalgebra::Complex;
use rayon::prelude::*;

pub type C64 = Complex<f64>;
pub type Mat3 = Matrix3<C64>;

pub struct GaugeCoolingEngine {
    pub alpha: f64,
    pub max_cooling_steps: usize,
    pub unitarity_tolerance: f64,
    pub adaptive_alpha: bool,
    pub alpha_min: f64,
    pub alpha_max: f64,
    pub polar_threshold: f64,
    pub polar_after_steps: usize,
    pub parallel: bool,
}

impl GaugeCoolingEngine {
    pub fn new(alpha: f64, max_cooling_steps: usize) -> Self {
        Self {
            alpha,
            max_cooling_steps,
            unitarity_tolerance: 1e-8,
            adaptive_alpha: true,
            alpha_min: 0.01,
            alpha_max: 1.0,
            polar_threshold: 0.5,
            polar_after_steps: 5,
            parallel: true,
        }
    }

    pub fn measure_unitarity_norm(&self, gauge_links: &[Vec<Mat3>]) -> f64 {
        if gauge_links.is_empty() { return 0.0; }
        let total: f64 = gauge_links
            .par_iter()
            .flat_map(|sites| sites.iter())
            .map(|u| (u.adjoint() * u - Mat3::identity()).norm_squared())
            .sum();
        (total / (gauge_links.len() * gauge_links[0].len()) as f64).sqrt()
    }

    fn su3_projection(m: &Mat3) -> Mat3 {
        let mut a = (m - m.adjoint()) / 2.0;
        let trace = a.trace();
        let correction = trace / 3.0;
        a[(0,0)] -= correction; a[(1,1)] -= correction; a[(2,2)] -= correction;
        a
    }

    fn exp_mat3(a: &Mat3) -> Mat3 {
        let norm = a.norm();
        if norm < 1e-8 { return Mat3::identity(); }
        let s = (norm.log2().ceil() as i32).max(0);
        let a_scaled = a / (1 << s) as f64;
        let x = a_scaled; let x2 = x * x; let x3 = x2 * x; let x4 = x2 * x2; let x6 = x3 * x3;
        let id = Mat3::identity();
        let exp_scaled = id + x + x2/2.0 + x3/6.0 + x4/24.0 + x3*x/120.0 + x6/720.0;
        (0..s).fold(exp_scaled, |acc, _| acc * acc)
    }

    pub fn apply_gauge_cooling<F>(&mut self, gauge_links: &mut [Vec<Mat3>], compute_staple: F) -> f64 
    where
        F: Fn(usize, usize) -> Mat3 + Sync,
    {
        let initial = self.measure_unitarity_norm(gauge_links);
        let mut current = initial;
        let mut alpha = self.alpha;

        for step in 0..self.max_cooling_steps {
            if current < self.unitarity_tolerance { break; }

            // Adaptive alpha tuning
            if self.adaptive_alpha && step > 0 && step % self.polar_after_steps == 0 {
                let factor = if current > 0.1 { 0.9 } else { 1.05 };
                alpha = (alpha * factor).clamp(self.alpha_min, self.alpha_max);
            }

            // In a real application, gauge_links are updated using staples.
            for mu in 0..gauge_links.len() {
                for site in 0..gauge_links[mu].len() {
                    let u = gauge_links[mu][site];
                    let staple = compute_staple(mu, site);
                    
                    // W = staple * U^dagger - U * staple^dagger
                    let w = staple * u.adjoint() - u * staple.adjoint();
                    let w_anti = Self::su3_projection(&w);
                    
                    let mut u_cooled = Self::exp_mat3(&(w_anti * alpha)) * u;
                    
                    // Polar projection for re-unitarization
                    if let Some(svd) = u_cooled.try_svd(true, true, 1e-8, 100) {
                        if let (Some(u_svd), Some(v_t)) = (svd.u, svd.v_t) {
                            u_cooled = u_svd * v_t;
                            let det = u_cooled.determinant();
                            let phase = det.powf(-1.0 / 3.0);
                            u_cooled *= phase;
                        }
                    }
                    
                    gauge_links[mu][site] = u_cooled;
                }
            }

            current = self.measure_unitarity_norm(gauge_links);
        }
        self.alpha = alpha;
        current
    }
}

pub struct GaugeCoolingValidator;

impl Validator<()> for GaugeCoolingValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
