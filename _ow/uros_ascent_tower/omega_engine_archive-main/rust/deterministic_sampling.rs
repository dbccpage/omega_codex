//! deterministic_sampling.rs
//! Deterministic gamma and standard normal sampling for generators.

// contract:declared
pub const CONTRACT_ID: &'static str = "GENERATOR_DETERMINISTIC_SAMPLING";

pub fn lcg_next(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*state >> 11) as f64) / ((1u64 << 53) as f64)
}

pub fn gamma_sample(alpha: f64, rng: &mut u64) -> f64 {
    if alpha < 1.0 {
        let g = gamma_sample(alpha + 1.0, rng);
        let u = lcg_next(rng);
        return g * u.powf(1.0 / alpha);
    }
    let d = alpha - 1.0 / 3.0;
    let c = 1.0 / (9.0 * d).sqrt();
    loop {
        let x = standard_normal(rng);
        let v_base = 1.0 + c * x;
        if v_base <= 0.0 { continue; }
        let v = v_base * v_base * v_base;
        let u = lcg_next(rng);
        let x2 = x * x;
        if u < 1.0 - 0.0331 * x2 * x2 {
            return d * v;
        }
        if u.ln() < 0.5 * x2 + d * (1.0 - v + v.ln()) {
            return d * v;
        }
    }
}

pub fn standard_normal(rng: &mut u64) -> f64 {
    let u1 = lcg_next(rng).max(1e-15);
    let u2 = lcg_next(rng);
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}
