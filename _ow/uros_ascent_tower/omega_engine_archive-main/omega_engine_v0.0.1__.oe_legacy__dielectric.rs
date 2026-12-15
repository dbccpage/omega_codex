
use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    pub fn real(x: f64) -> Self {
        Self { re: x, im: 0.0 }
    }
    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }
    pub fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }
    pub fn i() -> Self {
        Self { re: 0.0, im: 1.0 }
    }

    pub fn norm_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }
    pub fn norm(&self) -> f64 {
        self.norm_sq().sqrt()
    }
    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }
    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }
    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }
    pub fn div(&self, other: &Self) -> Self {
        let d = other.norm_sq();
        if d < 1e-300 {
            return Self::zero();
        }
        Self {
            re: (self.re * other.re + self.im * other.im) / d,
            im: (self.im * other.re - self.re * other.im) / d,
        }
    }
    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
    pub fn inv(&self) -> Self {
        Self::one().div(self)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct FreqInterval {
    pub omega_low: f64,
    pub omega_high: f64,
}

impl FreqInterval {
    pub fn new(omega_low: f64, omega_high: f64) -> Self {
        assert!(omega_low < omega_high && omega_low >= 0.0);
        Self {
            omega_low,
            omega_high,
        }
    }

    pub fn contains(&self, omega: f64) -> bool {
        omega > self.omega_low && omega < self.omega_high
    }

    pub fn intersect(&self, other: &Self) -> Option<Self> {
        let lo = self.omega_low.max(other.omega_low);
        let hi = self.omega_high.min(other.omega_high);
        if lo < hi {
            Some(Self {
                omega_low: lo,
                omega_high: hi,
            })
        } else {
            None
        }
    }

    pub fn width(&self) -> f64 {
        self.omega_high - self.omega_low
    }

    pub fn sample(&self, n: usize) -> Vec<f64> {
        let step = self.width() / (n + 1) as f64;
        (1..=n).map(|i| self.omega_low + i as f64 * step).collect()
    }
}

pub trait DielectricModel {
    fn epsilon(&self, omega: f64) -> Complex;

    fn mu(&self, omega: f64) -> Complex {
        let _ = omega;
        Complex::one()
    }

    fn refractive_index(&self, omega: f64) -> Complex {
        let em = self.epsilon(omega).mul(&self.mu(omega));
        let modulus = em.norm();
        let re = ((modulus + em.re) / 2.0).sqrt();
        let im_sign = if em.im >= 0.0 { 1.0 } else { -1.0 };
        let im = im_sign * ((modulus - em.re) / 2.0).sqrt();
        Complex::new(re, im)
    }
}

impl<M: DielectricModel> DielectricModel for &M {
    fn epsilon(&self, omega: f64) -> Complex {
        (*self).epsilon(omega)
    }

    fn mu(&self, omega: f64) -> Complex {
        (*self).mu(omega)
    }

    fn refractive_index(&self, omega: f64) -> Complex {
        (*self).refractive_index(omega)
    }
}

#[derive(Debug, Clone)]
pub struct DrudeModel {
    pub omega_p: f64,
    pub gamma: f64,
}

impl DrudeModel {
    pub fn new(omega_p: f64, gamma: f64) -> Self {
        assert!(omega_p > 0.0 && gamma >= 0.0);
        Self { omega_p, gamma }
    }

    pub fn plasma_edge(&self) -> f64 {
        (self.omega_p * self.omega_p - self.gamma * self.gamma)
            .max(0.0)
            .sqrt()
    }
}

impl DielectricModel for DrudeModel {
    fn epsilon(&self, omega: f64) -> Complex {
        let wp2 = self.omega_p * self.omega_p;
        let _denom = Complex::new(omega * omega - 0.0, omega * self.gamma);
        let denom = Complex::new(omega * omega, omega * self.gamma);
        let frac = Complex::real(wp2).div(&denom);
        Complex::one().sub(&frac)
    }
}

#[derive(Debug, Clone)]
pub struct LorentzModel {
    pub oscillators: Vec<LorentzOscillator>,
}

#[derive(Debug, Clone)]
pub struct LorentzOscillator {
    pub omega_0: f64,
    pub strength: f64,
    pub gamma: f64,
}

impl LorentzModel {
    pub fn new(oscillators: Vec<LorentzOscillator>) -> Self {
        Self { oscillators }
    }

    pub fn single(omega_0: f64, strength: f64, gamma: f64) -> Self {
        Self {
            oscillators: vec![LorentzOscillator {
                omega_0,
                strength,
                gamma,
            }],
        }
    }
}

impl DielectricModel for LorentzModel {
    fn epsilon(&self, omega: f64) -> Complex {
        let mut eps = Complex::one();
        {
            let mut __iter = (&self.oscillators).into_iter();
            loop {
                match __iter.next() {
                    Some(osc) => {
                        let w02 = osc.omega_0 * osc.omega_0;
                        let w2 = omega * omega;
                        let numer = Complex::real(osc.strength * w02);
                        let denom = Complex::new(w02 - w2, -osc.gamma * omega);
                        eps = eps.add(&numer.div(&denom));
                    }
                    None => break,
                }
            }
        }
        eps
    }
}

#[derive(Debug, Clone)]
pub struct DebyeModel {
    pub eps_s: f64,
    pub eps_inf: f64,
    pub tau: f64,
}

impl DebyeModel {
    pub fn new(eps_s: f64, eps_inf: f64, tau: f64) -> Self {
        assert!(eps_s > eps_inf && eps_inf > 0.0 && tau > 0.0);
        Self {
            eps_s,
            eps_inf,
            tau,
        }
    }
}

impl DielectricModel for DebyeModel {
    fn epsilon(&self, omega: f64) -> Complex {
        let delta_eps = self.eps_s - self.eps_inf;
        let denom = Complex::new(1.0, -omega * self.tau);
        let frac = Complex::real(delta_eps).div(&denom);
        Complex::real(self.eps_inf).add(&frac)
    }
}

#[derive(Debug, Clone)]
pub struct FieldSection {
    pub domain: FreqInterval,
    pub values: Vec<(f64, Complex)>,
}

impl FieldSection {
    pub fn evaluate(&self, omega: f64) -> Option<Complex> {
        if !self.domain.contains(omega) || self.values.is_empty() {
            return None;
        }
        let mut below = None;
        let mut above = None;
        {
            let mut __iter = (&self.values).into_iter();
            loop {
                match __iter.next() {
                    Some(&(w, ref z)) => {
                        if w <= omega {
                            below = Some((w, *z));
                        }
                        if w >= omega && above.is_none() {
                            above = Some((w, *z));
                        }
                    }
                    None => break,
                }
            }
        }
        match (below, above) {
            (Some((w0, z0)), Some((w1, z1))) => {
                if (w1 - w0).abs() < 1e-15 {
                    Some(z0)
                } else {
                    let alpha = (omega - w0) / (w1 - w0);
                    Some(Complex::new(
                        z0.re + alpha * (z1.re - z0.re),
                        z0.im + alpha * (z1.im - z0.im),
                    ))
                }
            }
            (Some((_, z)), _) | (_, Some((_, z))) => Some(z),
            _ => None,
        }
    }

    pub fn restrict(&self, sub: &FreqInterval) -> Option<FieldSection> {
        if sub.omega_low < self.domain.omega_low - 1e-10
            || sub.omega_high > self.domain.omega_high + 1e-10
        {
            return None;
        }
        let values: Vec<(f64, Complex)> = self
            .values
            .iter()
            .filter(|(w, _)| sub.contains(*w))
            .cloned()
            .collect();
        Some(FieldSection {
            domain: sub.clone(),
            values,
        })
    }
}

pub struct DielectricResponseFunctor<M: DielectricModel> {
    pub model: M,
    pub resolution: usize,
}

impl<M: DielectricModel> DielectricResponseFunctor<M> {
    pub fn new(model: M, resolution: usize) -> Self {
        Self { model, resolution }
    }

    pub fn apply_e_to_d(&self, e_section: &FieldSection) -> FieldSection {
        let values: Vec<(f64, Complex)> = e_section
            .values
            .iter()
            .map(|&(omega, ref e)| {
                let eps = self.model.epsilon(omega);
                (omega, eps.mul(e))
            })
            .collect();
        FieldSection {
            domain: e_section.domain.clone(),
            values,
        }
    }

    pub fn apply_h_to_b(&self, h_section: &FieldSection) -> FieldSection {
        let values: Vec<(f64, Complex)> = h_section
            .values
            .iter()
            .map(|&(omega, ref h)| {
                let mu = self.model.mu(omega);
                (omega, mu.mul(h))
            })
            .collect();
        FieldSection {
            domain: h_section.domain.clone(),
            values,
        }
    }

    pub fn epsilon_section(&self, interval: &FreqInterval) -> FieldSection {
        let freqs = interval.sample(self.resolution);
        let values: Vec<(f64, Complex)> = freqs
            .into_iter()
            .map(|omega| (omega, self.model.epsilon(omega)))
            .collect();
        FieldSection {
            domain: interval.clone(),
            values,
        }
    }

    pub fn mu_section(&self, interval: &FreqInterval) -> FieldSection {
        let freqs = interval.sample(self.resolution);
        let values: Vec<(f64, Complex)> = freqs
            .into_iter()
            .map(|omega| (omega, self.model.mu(omega)))
            .collect();
        FieldSection {
            domain: interval.clone(),
            values,
        }
    }

    pub fn refractive_index_section(&self, interval: &FreqInterval) -> FieldSection {
        let freqs = interval.sample(self.resolution);
        let values: Vec<(f64, Complex)> = freqs
            .into_iter()
            .map(|omega| (omega, self.model.refractive_index(omega)))
            .collect();
        FieldSection {
            domain: interval.clone(),
            values,
        }
    }
}

pub fn naturality_defect<M: DielectricModel>(
    functor: &DielectricResponseFunctor<M>,
    e_section: &FieldSection,
    sub: &FreqInterval,
    n_samples: usize,
) -> f64 {
    let restricted_e = match e_section.restrict(sub) {
        Some(s) => s,
        None => return f64::INFINITY,
    };
    let path1 = functor.apply_e_to_d(&restricted_e);

    let d_full = functor.apply_e_to_d(e_section);
    let path2 = match d_full.restrict(sub) {
        Some(s) => s,
        None => return f64::INFINITY,
    };

    let sample_freqs = sub.sample(n_samples);
    let mut defect = 0.0;
    let mut count = 0usize;
    {
        let mut __iter = (&sample_freqs).into_iter();
        loop {
            match __iter.next() {
                Some(&omega) => {
                    if let (Some(z1), Some(z2)) = (path1.evaluate(omega), path2.evaluate(omega)) {
                        defect += z1.sub(&z2).norm();
                        count += 1;
                    }
                }
                None => break,
            }
        }
    }
    if count == 0 {
        return 0.0;
    }
    defect / count as f64
}

#[derive(Debug, Clone)]
pub struct DielectricGluingDefect {
    pub l1_norm: f64,
    pub l_inf_norm: f64,
    pub n_samples: usize,
}

pub fn dielectric_gluing_defect(
    s1: &FieldSection,
    s2: &FieldSection,
    n_samples: usize,
) -> Option<DielectricGluingDefect> {
    let overlap = s1.domain.intersect(&s2.domain)?;
    let sample_freqs = overlap.sample(n_samples);
    if sample_freqs.is_empty() {
        return None;
    }

    let mut l1_sum = 0.0;
    let mut l_inf = 0.0_f64;
    let mut count = 0usize;

    {
        let mut __iter = (&sample_freqs).into_iter();
        loop {
            match __iter.next() {
                Some(&omega) => {
                    if let (Some(z1), Some(z2)) = (s1.evaluate(omega), s2.evaluate(omega)) {
                        let diff = z1.sub(&z2).norm();
                        l1_sum += diff;
                        l_inf = l_inf.max(diff);
                        count += 1;
                    }
                }
                None => break,
            }
        }
    }
    if count == 0 {
        return None;
    }

    Some(DielectricGluingDefect {
        l1_norm: l1_sum / count as f64,
        l_inf_norm: l_inf,
        n_samples: count,
    })
}

pub fn f_sum_rule<M: DielectricModel>(model: &M, omega_max: f64, n_points: usize) -> (f64, f64) {
    let d_omega = omega_max / n_points as f64;
    let mut integral = 0.0;
    {
        let mut __iter = (1..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let omega = i as f64 * d_omega;
                    let eps = model.epsilon(omega);
                    integral += omega * eps.im;
                }
                None => break,
            }
        }
    }
    integral *= d_omega * 2.0 / PI;
    (integral, integral) // caller compares with known ωₚ²
}

pub fn verify_drude_sum_rule(drude: &DrudeModel, omega_max: f64, n_points: usize) -> f64 {
    let (integral, _) = f_sum_rule(drude, omega_max, n_points);
    let expected = drude.omega_p * drude.omega_p;
    (integral - expected).abs() / expected
}

#[derive(Debug, Clone, PartialEq)]
pub enum ResponseSingularity {
    PlasmaEdge,
    Resonance,
    NegativePermittivity,
}

#[derive(Debug, Clone)]
pub struct DielectricH1Verdict {
    pub singularities: Vec<(f64, f64, ResponseSingularity)>,
    pub h1_obstruction: f64,
    pub naturality_defect: f64,
    pub sum_rule_error: f64,
}

pub fn h1_dielectric_response<M: DielectricModel>(
    model: &M,
    interval: &FreqInterval,
    resolution: usize,
) -> DielectricH1Verdict {
    let freqs = interval.sample(resolution);
    let mut singularities = Vec::new();
    let mut h1_sum = 0.0;

    let mut prev_eps1 = None;
    {
        let mut __iter = (&freqs).into_iter();
        loop {
            match __iter.next() {
                Some(&omega) => {
                    let eps = model.epsilon(omega);
                    let eps_norm = eps.norm();

                    if let Some(prev) = prev_eps1 {
                        if prev > 0.0 && eps.re < 0.0 || prev < 0.0 && eps.re > 0.0 {
                            singularities.push((omega, eps_norm, ResponseSingularity::PlasmaEdge));
                            h1_sum += 1.0 / eps_norm.max(1e-15);
                        }
                    }
                    prev_eps1 = Some(eps.re);

                    if eps_norm > 100.0 {
                        singularities.push((omega, eps_norm, ResponseSingularity::Resonance));
                        h1_sum += eps_norm / 100.0;
                    }

                    if eps.re < -0.01 && eps.im.abs() < eps.re.abs() * 0.1 {
                        singularities.push((
                            omega,
                            eps_norm,
                            ResponseSingularity::NegativePermittivity,
                        ));
                    }
                }
                None => break,
            }
        }
    }

    let functor = DielectricResponseFunctor { model, resolution };
    let e_test = FieldSection {
        domain: interval.clone(),
        values: interval
            .sample(resolution)
            .into_iter()
            .map(|omega| (omega, Complex::one()))
            .collect(),
    };
    let sub = FreqInterval::new(
        interval.omega_low + interval.width() * 0.25,
        interval.omega_high - interval.width() * 0.25,
    );
    let nat_defect = naturality_defect(&functor, &e_test, &sub, resolution / 2);

    let (_integral, _) = f_sum_rule(model, interval.omega_high, resolution);
    let sum_rule_err = 0.0; // would compare to known ωₚ² if available

    DielectricH1Verdict {
        singularities,
        h1_obstruction: h1_sum,
        naturality_defect: nat_defect,
        sum_rule_error: sum_rule_err,
    }
}

pub fn brillouin_energy_density<M: DielectricModel>(
    model: &M,
    omega: f64,
    e_amplitude: f64,
    h_amplitude: f64,
    d_omega: f64,
) -> f64 {
    let eps = model.epsilon(omega);
    let eps_plus = model.epsilon(omega + d_omega);
    let mu = model.mu(omega);
    let mu_plus = model.mu(omega + d_omega);

    let d_w_eps = ((omega + d_omega) * eps_plus.re - omega * eps.re) / d_omega;
    let d_w_mu = ((omega + d_omega) * mu_plus.re - omega * mu.re) / d_omega;

    0.25 * d_w_eps * e_amplitude * e_amplitude + 0.25 * d_w_mu * h_amplitude * h_amplitude
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complex_mul() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let c = a.mul(&b);
        assert!((c.re - (-5.0)).abs() < 1e-10);
        assert!((c.im - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_complex_div() {
        let a = Complex::new(1.0, 0.0);
        let b = Complex::new(0.0, 1.0);
        let c = a.div(&b); // 1/i = -i
        assert!((c.re).abs() < 1e-10);
        assert!((c.im + 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_complex_inv() {
        let z = Complex::new(3.0, 4.0);
        let zi = z.inv();
        let prod = z.mul(&zi);
        assert!((prod.re - 1.0).abs() < 1e-10);
        assert!(prod.im.abs() < 1e-10);
    }

    #[test]
    fn test_freq_interval_contains() {
        let i = FreqInterval::new(1.0, 5.0);
        assert!(i.contains(3.0));
        assert!(!i.contains(0.5));
        assert!(!i.contains(5.0)); // open boundary
    }

    #[test]
    fn test_freq_interval_intersect() {
        let a = FreqInterval::new(1.0, 4.0);
        let b = FreqInterval::new(2.0, 6.0);
        let c = a.intersect(&b).unwrap();
        assert!((c.omega_low - 2.0).abs() < 1e-10);
        assert!((c.omega_high - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_drude_high_frequency() {
        let drude = DrudeModel::new(10.0, 1.0);
        let eps = drude.epsilon(1000.0);
        assert!(
            (eps.re - 1.0).abs() < 0.01,
            "Drude ε → 1 at high ω, got {}",
            eps.re
        );
    }

    #[test]
    fn test_drude_below_plasma() {
        let drude = DrudeModel::new(10.0, 0.01);
        let eps = drude.epsilon(5.0);
        assert!(
            eps.re < 0.0,
            "Drude ε₁ < 0 below plasma frequency, got {}",
            eps.re
        );
    }

    #[test]
    fn test_drude_plasma_edge() {
        let drude = DrudeModel::new(10.0, 0.01);
        let edge = drude.plasma_edge();
        assert!((edge - 10.0).abs() < 0.1, "Plasma edge ≈ ωₚ for small γ");
    }

    #[test]
    fn test_lorentz_far_from_resonance() {
        let lorentz = LorentzModel::single(10.0, 1.0, 0.1);
        let eps_low = lorentz.epsilon(0.01);
        assert!(
            (eps_low.re - 2.0).abs() < 0.01,
            "Lorentz ε(0) ≈ 1 + f, got {}",
            eps_low.re
        );
    }

    #[test]
    fn test_lorentz_at_resonance() {
        let lorentz = LorentzModel::single(10.0, 1.0, 0.1);
        let eps = lorentz.epsilon(10.0);
        assert!(
            eps.im.abs() > 1.0,
            "Lorentz ε₂ should be large at resonance, got {}",
            eps.im
        );
    }

    #[test]
    fn test_lorentz_high_frequency() {
        let lorentz = LorentzModel::single(10.0, 1.0, 0.1);
        let eps = lorentz.epsilon(1000.0);
        assert!(
            (eps.re - 1.0).abs() < 0.01,
            "Lorentz ε → 1 at high ω, got {}",
            eps.re
        );
    }

    #[test]
    fn test_debye_static_limit() {
        let debye = DebyeModel::new(80.0, 4.0, 1.0);
        let eps = debye.epsilon(0.001);
        assert!(
            (eps.re - 80.0).abs() < 1.0,
            "Debye ε(0) ≈ εₛ, got {}",
            eps.re
        );
    }

    #[test]
    fn test_debye_high_frequency() {
        let debye = DebyeModel::new(80.0, 4.0, 1.0);
        let eps = debye.epsilon(1000.0);
        assert!(
            (eps.re - 4.0).abs() < 1.0,
            "Debye ε(∞) ≈ ε_∞, got {}",
            eps.re
        );
    }

    #[test]
    fn test_dielectric_functor_apply() {
        let drude = DrudeModel::new(10.0, 1.0);
        let functor = DielectricResponseFunctor::new(drude, 50);
        let interval = FreqInterval::new(0.1, 20.0);

        let e_section = FieldSection {
            domain: interval.clone(),
            values: interval
                .sample(50)
                .into_iter()
                .map(|omega| (omega, Complex::one()))
                .collect(),
        };

        let d_section = functor.apply_e_to_d(&e_section);

        {
            let mut __iter = (&d_section.values).into_iter();
            loop {
                match __iter.next() {
                    Some(&(omega, ref d)) => {
                        let eps = DrudeModel::new(10.0, 1.0).epsilon(omega);
                        assert!((d.re - eps.re).abs() < 1e-10);
                        assert!((d.im - eps.im).abs() < 1e-10);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_naturality_holds() {
        let lorentz = LorentzModel::single(10.0, 1.0, 0.5);
        let functor = DielectricResponseFunctor::new(lorentz, 100);
        let interval = FreqInterval::new(0.1, 30.0);

        let e_section = FieldSection {
            domain: interval.clone(),
            values: interval
                .sample(100)
                .into_iter()
                .map(|omega| (omega, Complex::new(omega.cos(), omega.sin())))
                .collect(),
        };

        let sub = FreqInterval::new(5.0, 15.0);
        let defect = naturality_defect(&functor, &e_section, &sub, 50);
        assert!(
            defect < 0.1,
            "Naturality should hold for pointwise multiplication: defect = {}",
            defect
        );
    }

    #[test]
    fn test_drude_h1_has_plasma_edge() {
        let drude = DrudeModel::new(10.0, 0.1);
        let interval = FreqInterval::new(0.1, 30.0);
        let verdict = h1_dielectric_response(&drude, &interval, 200);

        let has_plasma = verdict
            .singularities
            .iter()
            .any(|(_, _, s)| matches!(s, ResponseSingularity::PlasmaEdge));
        assert!(
            has_plasma,
            "Drude model must have a plasma edge singularity"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "H1 must be positive at plasma edge"
        );
    }

    #[test]
    fn test_lorentz_h1_has_resonance() {
        let lorentz = LorentzModel::single(10.0, 100.0, 0.01);
        let interval = FreqInterval::new(0.1, 30.0);
        let verdict = h1_dielectric_response(&lorentz, &interval, 500);

        let has_resonance = verdict
            .singularities
            .iter()
            .any(|(_, _, s)| matches!(s, ResponseSingularity::Resonance));
        assert!(
            has_resonance,
            "Strong Lorentz oscillator must have resonance singularity"
        );
    }

    #[test]
    fn test_drude_sum_rule() {
        let drude = DrudeModel::new(10.0, 1.0);
        let error = verify_drude_sum_rule(&drude, 1000.0, 10000);
        assert!(
            error < 0.05,
            "Drude f-sum rule should hold: relative error = {}",
            error
        );
    }

    #[test]
    fn test_brillouin_vacuum() {
        struct Vacuum;
        impl DielectricModel for Vacuum {
            fn epsilon(&self, _: f64) -> Complex {
                Complex::one()
            }
            fn mu(&self, _: f64) -> Complex {
                Complex::one()
            }
        }
        let u = brillouin_energy_density(&Vacuum, 5.0, 1.0, 1.0, 0.01);
        assert!(
            (u - 0.5).abs() < 0.01,
            "Vacuum Brillouin energy should be ¼(|E|²+|H|²) = 0.5, got {}",
            u
        );
    }

    #[test]
    fn test_refractive_index_vacuum() {
        struct Vacuum;
        impl DielectricModel for Vacuum {
            fn epsilon(&self, _: f64) -> Complex {
                Complex::one()
            }
        }
        let n = Vacuum.refractive_index(5.0);
        assert!((n.re - 1.0).abs() < 1e-10);
        assert!(n.im.abs() < 1e-10);
    }

    #[test]
    fn test_refractive_index_dielectric() {
        struct StaticDiel;
        impl DielectricModel for StaticDiel {
            fn epsilon(&self, _: f64) -> Complex {
                Complex::real(4.0)
            }
        }
        let n = StaticDiel.refractive_index(5.0);
        assert!((n.re - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_gluing_defect_same_model() {
        let drude = DrudeModel::new(10.0, 1.0);
        let functor = DielectricResponseFunctor::new(drude, 50);

        let i1 = FreqInterval::new(1.0, 8.0);
        let i2 = FreqInterval::new(5.0, 15.0);
        let s1 = functor.epsilon_section(&i1);
        let s2 = functor.epsilon_section(&i2);

        let defect = dielectric_gluing_defect(&s1, &s2, 20).unwrap();
        assert!(
            defect.l1_norm < 0.1,
            "Same model should glue: ||delta sigma||_1 = {}",
            defect.l1_norm
        );
    }

    #[test]
    fn test_gluing_defect_different_models() {
        let drude = DrudeModel::new(10.0, 1.0);
        let lorentz = LorentzModel::single(10.0, 1.0, 0.5);

        let interval = FreqInterval::new(5.0, 15.0);
        let f_drude = DielectricResponseFunctor::new(drude, 50);
        let f_lorentz = DielectricResponseFunctor::new(lorentz, 50);

        let s_drude = f_drude.epsilon_section(&interval);
        let s_lorentz = f_lorentz.epsilon_section(&interval);

        let defect = dielectric_gluing_defect(&s_drude, &s_lorentz, 30).unwrap();
        assert!(
            defect.l1_norm > 0.01,
            "Different models should NOT glue: ||delta sigma||_1 = {}",
            defect.l1_norm
        );
    }

    #[test]
    fn test_multi_oscillator() {
        let model = LorentzModel::new(vec![
            LorentzOscillator {
                omega_0: 5.0,
                strength: 0.5,
                gamma: 0.1,
            },
            LorentzOscillator {
                omega_0: 15.0,
                strength: 1.0,
                gamma: 0.2,
            },
        ]);
        let eps = model.epsilon(1000.0);
        assert!((eps.re - 1.0).abs() < 0.01);
        let eps_mid = model.epsilon(10.0);
        assert!(
            eps_mid.re > 1.0,
            "ε₁ > 1 between resonances: got {}",
            eps_mid.re
        );
    }
}
