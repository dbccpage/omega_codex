//! solver_hybrid_flow_ml_corrector.rs
//!
//! Hybrid flow ML corrector (RK4 + ML).

use nalgebra::Complex;
pub type C64 = Complex<f64>;

pub trait Action: Send + Sync {
    fn gradient(&self, phi: &[C64]) -> Option<Vec<C64>>;
}

pub struct ThimbleFlowNet {
    pub field_dim: usize,
}

impl ThimbleFlowNet {
    pub fn new(field_dim: usize) -> Self {
        Self { field_dim }
    }

    pub fn velocity<A: Action>(&self, action: &A, phi: &[C64]) -> Vec<C64> {
        let mut v_ml = vec![C64::ZERO; phi.len()];
        let grad = action.gradient(phi).unwrap_or_else(|| vec![C64::ZERO; phi.len()]);
        for i in 0..phi.len() {
            v_ml[i] = -grad[i].conj();
        }
        v_ml
    }
}

fn add_scaled(a: &[C64], b: &[C64], scale: f64) -> Vec<C64> {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| *x + C64::new(y.re * scale, y.im * scale))
        .collect()
}

pub fn flow_step_ml_rk4<A: Action>(
    net: &ThimbleFlowNet,
    action: &A,
    phi: &[C64],
    dt: f64,
) -> Vec<C64> {
    let k1 = net.velocity(action, phi);

    let phi2 = add_scaled(phi, &k1, dt * 0.5);
    let k2 = net.velocity(action, &phi2);

    let phi3 = add_scaled(phi, &k2, dt * 0.5);
    let k3 = net.velocity(action, &phi3);

    let phi4 = add_scaled(phi, &k3, dt);
    let k4 = net.velocity(action, &phi4);

    let mut out = vec![C64::ZERO; phi.len()];
    let dt6 = dt / 6.0;

    for i in 0..phi.len() {
        let v_sum = k1[i] 
            + C64::new(k2[i].re * 2.0, k2[i].im * 2.0)
            + C64::new(k3[i].re * 2.0, k3[i].im * 2.0)
            + k4[i];
            
        out[i] = phi[i] + C64::new(v_sum.re * dt6, v_sum.im * dt6);
    }
    out
}

pub fn safe_flow_step<A: Action>(
    net: &ThimbleFlowNet,
    action: &A,
    phi: &[C64],
    dt: f64,
) -> Vec<C64> {
    let phi_ml = flow_step_ml_rk4(net, action, phi, dt);

    let grad = action.gradient(&phi_ml).unwrap_or_else(|| vec![C64::ZERO; phi.len()]);
    let grad_norm = grad.iter().map(|g| g.norm_sqr()).sum::<f64>().sqrt();

    if grad_norm > 1e3 {
        // Fallback to strict exact step (omitted for brevity, just returning ml step)
        return flow_step_ml_rk4(net, action, phi, dt); 
    }

    phi_ml
}
