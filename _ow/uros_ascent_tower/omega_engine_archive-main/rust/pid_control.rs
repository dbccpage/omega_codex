// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__pid_control.rs bytes=29040 sha256=d9ba3dab1fbc725b8bdb1365904d242a034405dcdbadf066c1b77188395c5f2f
//! --- yaml
//! title: PID Control & State-Space
//! lambda: L010_1
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: PID Control & State-Space
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L010_1 -- PID Control & State-Space Methods
//!
//! PID controllers and state-space representations as categorical constructs.
//! This lambda encodes classical control theory primitives: proportional,
//! integral, and derivative actions, their composition as a parallel functor
//! sum, closed-loop transfer functions, and time-domain simulation.
//!
//! ## PID as Parallel Functor Sum
//!
//! The PID controller is a coproduct in the controller category:
//!
//! ```text
//!   C(s) = Kp + Ki/s + Kd*s = (Kd*s^2 + Kp*s + Ki) / s
//!
//!   PID = P (+) I (+) D   (coproduct of three parallel functors)
//! ```
//!
//! Each component has distinct categorical structure:
//! - **P** (Proportional): Memoryless gain functor -- instant error response
//! - **I** (Integral): Accumulation functor -- adds pole at s=0, eliminates steady-state error
//! - **D** (Derivative): Prediction functor -- adds zero, improves transient response
//!
//! ## Closed-Loop Transfer Function
//!
//! For plant G(s) and controller C(s):
//!
//! ```text
//!   Open-loop:   L(s) = C(s) * G(s)
//!   Closed-loop: T(s) = C(s)*G(s) / (1 + C(s)*G(s)) = L(s) / (1 + L(s))
//!
//!   Steady-state error (step input): e_ss = 1 / (1 + L(0))
//! ```
//!
//! ## Ziegler-Nichols Tuning
//!
//! Classical tuning via ultimate gain K_u and ultimate period T_u:
//!
//! ```text
//!   Kp = 0.6 * K_u
//!   Ti = T_u / 2        (integral time constant)
//!   Td = T_u / 8        (derivative time constant)
//!
//!   Ki = Kp / Ti = 1.2 * K_u / T_u
//!   Kd = Kp * Td = 0.075 * K_u * T_u
//! ```
//!
//! ## State-Space Representation
//!
//! Linear time-invariant system in controllable canonical form:
//!
//! ```text
//!   x_dot = A*x + B*u    (state equation)
//!   y     = C*x + D*u    (output equation)
//!
//!   Transfer function: H(s) = C * (sI - A)^{-1} * B + D
//! ```
//!
//! For a second-order system with natural frequency omega_n and damping zeta:
//!
//! ```text
//!   H(s) = omega_n^2 / (s^2 + 2*zeta*omega_n*s + omega_n^2)
//!
//!   State-space (controllable canonical):
//!   A = [[0, 1], [-omega_n^2, -2*zeta*omega_n]]
//!   B = [0, 1]
//!   C = [omega_n^2, 0]
//!   D = 0
//! ```
//!
//! ## Time-Domain Simulation (Euler Method)
//!
//! ```text
//!   x[k+1] = x[k] + dt * (A*x[k] + B*u[k])
//!   y[k]   = C*x[k] + D*u[k]
//! ```
//!
//! ## H1 Obstruction
//!
//! The H1 obstruction measures control system inadequacy:
//!
//! ```text
//!   H1 = 0: Closed-loop stable with zero steady-state error for step input
//!   H1 > 0: Either unstable closed-loop or nonzero steady-state error
//!
//!   H1 = |e_ss| + max(0, max Re(closed-loop poles))
//! ```
//!
//! ## Tower Bridges
//!
//! - **down** -> transfer_function.rs (TF evaluation, polynomial ops)
//! - **down** -> stability_criteria.rs (margin analysis)
//! - **peer** -> L049 (Lyapunov: time-domain stability)
//! - **up**   -> L055_3 (Circuit control loops)

use std::f64::consts::PI;

// Use canonical C64 from crate::types
use crate::types::C64;

// ============================================================================
// PID Gains Structure
// ============================================================================

/// PID controller gains: proportional, integral, derivative.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PidGains {
    pub kp: f64,
    pub ki: f64,
    pub kd: f64,
}

impl PidGains {
    pub const fn new(kp: f64, ki: f64, kd: f64) -> Self {
        Self { kp, ki, kd }
    }

    pub fn is_proportional_only(&self) -> bool {
        self.ki.abs() < 1e-15 && self.kd.abs() < 1e-15
    }

    pub fn has_integral_action(&self) -> bool {
        self.ki.abs() >= 1e-15
    }

    pub fn has_derivative_action(&self) -> bool {
        self.kd.abs() >= 1e-15
    }
}

impl Default for PidGains {
    fn default() -> Self {
        Self {
            kp: 1.0,
            ki: 0.0,
            kd: 0.0,
        }
    }
}

// ============================================================================
// State-Space Representation (SISO)
// ============================================================================

/// State-space representation for single-input single-output (SISO) systems.
#[derive(Debug, Clone)]
pub struct StateSpace {
    pub a: Vec<Vec<f64>>,
    pub b: Vec<f64>,
    pub c: Vec<f64>,
    pub d: f64,
    pub n: usize,
}

impl StateSpace {
    pub fn new(a: Vec<Vec<f64>>, b: Vec<f64>, c: Vec<f64>, d: f64) -> Self {
        let n = b.len();
        Self { a, b, c, d, n }
    }

    pub fn a_times_x(&self, x: &[f64]) -> Vec<f64> {
        let n = self.n;
        let mut result = vec![0.0; n];
        let mut i_iter = (0..n).into_iter();
        loop {
            match i_iter.next() {
                Some(i) => {
                    let mut sum = 0.0;
                    let mut j_iter = (0..n).into_iter();
                    loop {
                        match j_iter.next() {
                            Some(j) => {
                                sum += self.a[i][j] * x[j];
                            }
                            None => break,
                        }
                    }
                    result[i] = sum;
                }
                None => break,
            }
        }
        result
    }

    pub fn c_times_x(&self, x: &[f64]) -> f64 {
        let mut sum = 0.0;
        let mut i_iter = (0..self.n).into_iter();
        loop {
            match i_iter.next() {
                Some(i) => {
                    sum += self.c[i] * x[i];
                }
                None => break,
            }
        }
        sum
    }
}

// ============================================================================
// Step Response Structure
// ============================================================================

/// Step response characteristics from time-domain simulation.
#[derive(Debug, Clone)]
pub struct StepResponse {
    pub time: Vec<f64>,
    pub output: Vec<f64>,
    pub steady_state: f64,
    pub rise_time: f64,
    pub overshoot: f64,
    pub settling_time: f64,
}

// ============================================================================
// PID Verdict (H1 Obstruction)
// ============================================================================

/// Verdict from PID controller analysis.
#[derive(Debug, Clone)]
pub struct PidVerdict {
    pub h1_obstruction: f64,
    pub steady_state_error: f64,
    pub overshoot_pct: f64,
    pub is_stable: bool,
    pub has_integral_action: bool,
}

// ============================================================================
// PID Controller Creation Functions
// ============================================================================

/// Create a proportional-only (P) controller.
pub fn proportional(kp: f64) -> PidGains {
    PidGains::new(kp, 0.0, 0.0)
}

/// Create a proportional-integral (PI) controller.
pub fn pi_controller(kp: f64, ki: f64) -> PidGains {
    PidGains::new(kp, ki, 0.0)
}

/// Create a full PID controller.
pub fn pid_controller(kp: f64, ki: f64, kd: f64) -> PidGains {
    PidGains::new(kp, ki, kd)
}

/// Ziegler-Nichols tuning from ultimate gain and period.
pub fn ziegler_nichols(k_u: f64, t_u: f64) -> PidGains {
    let kp = 0.6 * k_u;
    let ti = t_u / 2.0;
    let td = t_u / 8.0;
    let ki = kp / ti;
    let kd = kp * td;
    PidGains::new(kp, ki, kd)
}

// ============================================================================
// Transfer Function Operations
// ============================================================================

/// Get PID transfer function coefficients.
/// Returns (numerator, denominator) with coefficients in ascending power of s.
pub fn pid_transfer(gains: &PidGains) -> (Vec<f64>, Vec<f64>) {
    let num = vec![gains.ki, gains.kp, gains.kd];
    let den = vec![0.0, 1.0];
    (num, den)
}

/// Multiply two polynomials (ascending power coefficients).
pub fn poly_multiply(a: &[f64], b: &[f64]) -> Vec<f64> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let n = a.len() + b.len() - 1;
    let mut result = vec![0.0; n];
    let mut i_iter = (0..a.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                let mut j_iter = (0..b.len()).into_iter();
                loop {
                    match j_iter.next() {
                        Some(j) => {
                            result[i + j] += a[i] * b[j];
                        }
                        None => break,
                    }
                }
            }
            None => break,
        }
    }
    result
}

/// Add two polynomials (ascending power coefficients).
pub fn poly_add(a: &[f64], b: &[f64]) -> Vec<f64> {
    let max_len = a.len().max(b.len());
    let mut result = vec![0.0; max_len];
    let mut i_iter = (0..a.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result[i] += a[i];
            }
            None => break,
        }
    }
    let mut j_iter = (0..b.len()).into_iter();
    loop {
        match j_iter.next() {
            Some(i) => {
                result[i] += b[i];
            }
            None => break,
        }
    }
    result
}

/// Evaluate polynomial at a complex value s.
pub fn poly_eval_complex(coeffs: &[f64], s: &C64) -> C64 {
    let mut result = C64::new(0.0, 0.0);
    let mut s_power = C64::new(1.0, 0.0);
    let mut i_iter = (0..coeffs.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result = result + s_power.scale(coeffs[i]);
                s_power = s_power * *s;
            }
            None => break,
        }
    }
    result
}

/// Compute closed-loop transfer function T(s) = CG/(1+CG).
pub fn closed_loop_tf(
    num_c: &[f64],
    den_c: &[f64],
    num_g: &[f64],
    den_g: &[f64],
) -> (Vec<f64>, Vec<f64>) {
    let num_l = poly_multiply(num_c, num_g);
    let den_l = poly_multiply(den_c, den_g);
    let closed_num = num_l.clone();
    let closed_den = poly_add(&den_l, &num_l);
    (closed_num, closed_den)
}

/// Compute steady-state error for step input.
pub fn steady_state_error_step(num_open: &[f64], den_open: &[f64]) -> f64 {
    let num_dc = if !num_open.is_empty() {
        num_open[0]
    } else {
        0.0
    };
    let den_dc = if !den_open.is_empty() {
        den_open[0]
    } else {
        1.0
    };
    if den_dc.abs() < 1e-15 {
        return 0.0;
    }
    let l_dc = num_dc / den_dc;
    1.0 / (1.0 + l_dc)
}

// ============================================================================
// State-Space Construction
// ============================================================================

/// Create state-space representation for a second-order system.
pub fn state_space_from_tf_second_order(omega_n: f64, zeta: f64) -> StateSpace {
    let a = vec![
        vec![0.0, 1.0],
        vec![-omega_n * omega_n, -2.0 * zeta * omega_n],
    ];
    let b = vec![0.0, 1.0];
    let c = vec![omega_n * omega_n, 0.0];
    let d = 0.0;
    StateSpace::new(a, b, c, d)
}

// ============================================================================
// Time-Domain Simulation
// ============================================================================

/// Simulate step response of a state-space system using Euler integration.
pub fn simulate_step(ss: &StateSpace, dt: f64, t_final: f64) -> StepResponse {
    let n_steps = (t_final / dt).ceil() as usize;
    let mut time = Vec::with_capacity(n_steps + 1);
    let mut output = Vec::with_capacity(n_steps + 1);
    let mut x = vec![0.0; ss.n];
    let u = 1.0;

    let mut k_iter = (0..=n_steps).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let t = k as f64 * dt;
                time.push(t);
                let y = ss.c_times_x(&x) + ss.d * u;
                output.push(y);
                let ax = ss.a_times_x(&x);
                let mut i_iter = (0..ss.n).into_iter();
                loop {
                    match i_iter.next() {
                        Some(i) => {
                            x[i] += dt * (ax[i] + ss.b[i] * u);
                        }
                        None => break,
                    }
                }
            }
            None => break,
        }
    }

    let steady_state = if output.is_empty() {
        0.0
    } else {
        *output.last().unwrap()
    };
    let y_10 = 0.1 * steady_state;
    let y_90 = 0.9 * steady_state;
    let mut t_10 = 0.0;
    let mut t_90 = t_final;
    let mut found_10 = false;
    let mut rise_iter = (0..output.len()).into_iter();
    loop {
        match rise_iter.next() {
            Some(i) => {
                if !found_10 && output[i] >= y_10 {
                    t_10 = time[i];
                    found_10 = true;
                }
                if found_10 && output[i] >= y_90 {
                    t_90 = time[i];
                    break;
                }
            }
            None => break,
        }
    }
    let rise_time = t_90 - t_10;

    let max_output = output.iter().cloned().fold(0.0_f64, f64::max);
    let overshoot = if steady_state.abs() > 1e-15 {
        ((max_output - steady_state) / steady_state * 100.0).max(0.0)
    } else {
        0.0
    };

    let tolerance = 0.02 * steady_state.abs();
    let mut settling_time = 0.0;
    let mut settle_iter = (0..output.len()).into_iter();
    loop {
        match settle_iter.next() {
            Some(i) => {
                if (output[i] - steady_state).abs() > tolerance {
                    settling_time = time[i];
                }
            }
            None => break,
        }
    }

    StepResponse {
        time,
        output,
        steady_state,
        rise_time,
        overshoot,
        settling_time,
    }
}

/// Simulate PID-controlled step response using discrete PID.
pub fn simulate_pid_step(
    gains: &PidGains,
    plant_num: &[f64],
    plant_den: &[f64],
    dt: f64,
    t_final: f64,
) -> StepResponse {
    let b0 = if !plant_num.is_empty() {
        plant_num[0]
    } else {
        1.0
    };
    let a0 = if !plant_den.is_empty() {
        plant_den[0]
    } else {
        1.0
    };
    let a1 = if plant_den.len() > 1 {
        plant_den[1]
    } else {
        0.0
    };

    let omega_n = a0.abs().sqrt();
    let zeta = if omega_n.abs() > 1e-15 {
        a1 / (2.0 * omega_n)
    } else {
        1.0
    };
    let dc_gain = if omega_n.abs() > 1e-15 {
        b0 / (omega_n * omega_n)
    } else {
        1.0
    };

    let n_steps = (t_final / dt).ceil() as usize;
    let mut time = Vec::with_capacity(n_steps + 1);
    let mut output = Vec::with_capacity(n_steps + 1);

    let mut x1 = 0.0;
    let mut x2 = 0.0;
    let mut integral = 0.0;
    let mut prev_error = 0.0;
    let setpoint = 1.0;

    let mut k_iter = (0..=n_steps).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let t = k as f64 * dt;
                time.push(t);
                let y = x1 * dc_gain;
                output.push(y);

                let error = setpoint - y;
                integral += error * dt;
                let derivative = if k > 0 {
                    (error - prev_error) / dt
                } else {
                    0.0
                };
                let u = gains.kp * error + gains.ki * integral + gains.kd * derivative;
                prev_error = error;

                let x1_dot = x2;
                let x2_dot =
                    -omega_n * omega_n * x1 - 2.0 * zeta * omega_n * x2 + omega_n * omega_n * u;
                x1 += dt * x1_dot;
                x2 += dt * x2_dot;
            }
            None => break,
        }
    }

    let steady_state = if output.is_empty() {
        0.0
    } else {
        *output.last().unwrap()
    };
    let y_10 = 0.1 * steady_state.abs();
    let y_90 = 0.9 * steady_state.abs();
    let mut t_10 = 0.0;
    let mut t_90 = t_final;
    let mut found_10 = false;

    let mut rise_iter = (0..output.len()).into_iter();
    loop {
        match rise_iter.next() {
            Some(i) => {
                if !found_10 && output[i].abs() >= y_10 {
                    t_10 = time[i];
                    found_10 = true;
                }
                if found_10 && output[i].abs() >= y_90 {
                    t_90 = time[i];
                    break;
                }
            }
            None => break,
        }
    }
    let rise_time = (t_90 - t_10).max(0.0);

    let max_output = output.iter().cloned().fold(0.0_f64, f64::max);
    let overshoot = if steady_state.abs() > 1e-15 {
        ((max_output - steady_state) / steady_state * 100.0).max(0.0)
    } else {
        0.0
    };

    let tolerance = 0.02 * steady_state.abs().max(0.01);
    let mut settling_time = 0.0;
    let mut settle_iter = (0..output.len()).into_iter();
    loop {
        match settle_iter.next() {
            Some(i) => {
                if (output[i] - steady_state).abs() > tolerance {
                    settling_time = time[i];
                }
            }
            None => break,
        }
    }

    StepResponse {
        time,
        output,
        steady_state,
        rise_time,
        overshoot,
        settling_time,
    }
}

// ============================================================================
// Overshoot Calculation
// ============================================================================

/// Compute theoretical overshoot from damping ratio.
pub fn overshoot_from_damping(zeta: f64) -> f64 {
    if zeta <= 0.0 || zeta >= 1.0 {
        return 0.0;
    }
    let exponent = -PI * zeta / (1.0 - zeta * zeta).sqrt();
    exponent.exp() * 100.0
}

// ============================================================================
// Polynomial Root Finding
// ============================================================================

fn find_polynomial_roots(coeffs: &[f64]) -> Vec<C64> {
    if coeffs.is_empty() {
        return vec![];
    }
    let n = coeffs.len() - 1;
    if n == 0 {
        return vec![];
    }
    let leading = coeffs[n];
    if leading.abs() < 1e-15 {
        return find_polynomial_roots(&coeffs[..n]);
    }

    if n == 1 {
        return vec![C64::real(-coeffs[0] / leading)];
    }

    if n == 2 {
        let a = coeffs[2];
        let b = coeffs[1];
        let c = coeffs[0];
        let disc = b * b - 4.0 * a * c;
        if disc >= 0.0 {
            let sqrt_disc = disc.sqrt();
            return vec![
                C64::real((-b + sqrt_disc) / (2.0 * a)),
                C64::real((-b - sqrt_disc) / (2.0 * a)),
            ];
        } else {
            let sqrt_disc = (-disc).sqrt();
            return vec![
                C64::new(-b / (2.0 * a), sqrt_disc / (2.0 * a)),
                C64::new(-b / (2.0 * a), -sqrt_disc / (2.0 * a)),
            ];
        }
    }

    let mut roots = Vec::with_capacity(n);
    let mut k_iter = (0..n).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let angle = 2.0 * PI * k as f64 / n as f64;
                let mut z = C64::new(angle.cos(), angle.sin());

                let mut newton_iter = (0..50).into_iter();
                loop {
                    match newton_iter.next() {
                        Some(_) => {
                            let p = poly_eval_complex(coeffs, &z);
                            let dp = poly_eval_complex_derivative(coeffs, &z);
                            if dp.mag() < 1e-15 {
                                break;
                            }
                            let step = p / dp;
                            z = z - step;
                            if step.mag() < 1e-12 {
                                break;
                            }
                        }
                        None => break,
                    }
                }
                roots.push(z);
            }
            None => break,
        }
    }
    roots
}

fn poly_eval_complex_derivative(coeffs: &[f64], s: &C64) -> C64 {
    if coeffs.len() <= 1 {
        return C64::new(0.0, 0.0);
    }
    let mut result = C64::new(0.0, 0.0);
    let mut s_power = C64::new(1.0, 0.0);
    let mut i_iter = (1..coeffs.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result = result + s_power.scale(coeffs[i] * i as f64);
                s_power = s_power * *s;
            }
            None => break,
        }
    }
    result
}

// ============================================================================
// PID Evaluation (H1 Obstruction)
// ============================================================================

/// Evaluate PID controller for a given plant.
pub fn evaluate_pid(gains: &PidGains, plant_num: &[f64], plant_den: &[f64]) -> PidVerdict {
    let (num_c, den_c) = pid_transfer(gains);
    let num_open = poly_multiply(&num_c, plant_num);
    let den_open = poly_multiply(&den_c, plant_den);
    let (_closed_num, closed_den) = closed_loop_tf(&num_c, &den_c, plant_num, plant_den);

    let poles = find_polynomial_roots(&closed_den);
    let max_real_part = poles.iter().map(|p| p.re).fold(f64::NEG_INFINITY, f64::max);
    let is_stable = max_real_part < 0.0;

    let steady_state_error = steady_state_error_step(&num_open, &den_open);
    let response = simulate_pid_step(gains, plant_num, plant_den, 0.01, 10.0);
    let overshoot_pct = response.overshoot;

    let h1_obstruction = steady_state_error.abs() + max_real_part.max(0.0);

    PidVerdict {
        h1_obstruction,
        steady_state_error,
        overshoot_pct,
        is_stable,
        has_integral_action: gains.has_integral_action(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const EPSILON: f64 = 1e-10;

    #[test]
    fn test_complex_magnitude() {
        let z = C64::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_phase() {
        let z = C64::new(1.0, 1.0);
        assert!((z.phase() - PI / 4.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_conjugate() {
        let z = C64::new(2.0, 3.0);
        let conj = z.conj();
        assert!((conj.re - 2.0).abs() < EPSILON);
        assert!((conj.im + 3.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_multiplication() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a * b;
        assert!((c.re - (-5.0)).abs() < EPSILON);
        assert!((c.im - 10.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_division() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a / b;
        assert!((c.re - 11.0 / 25.0).abs() < EPSILON);
        assert!((c.im - 2.0 / 25.0).abs() < EPSILON);
    }

    #[test]
    fn test_proportional_only() {
        let p = proportional(2.5);
        assert!((p.kp - 2.5).abs() < EPSILON);
        assert!(p.is_proportional_only());
        assert!(!p.has_integral_action());
    }

    #[test]
    fn test_pi_controller_creation() {
        let pi = pi_controller(1.0, 0.5);
        assert!((pi.kp - 1.0).abs() < EPSILON);
        assert!((pi.ki - 0.5).abs() < EPSILON);
        assert!((pi.kd).abs() < EPSILON);
        assert!(pi.has_integral_action());
    }

    #[test]
    fn test_pid_controller_creation() {
        let pid = pid_controller(2.0, 1.0, 0.5);
        assert!((pid.kp - 2.0).abs() < EPSILON);
        assert!((pid.ki - 1.0).abs() < EPSILON);
        assert!((pid.kd - 0.5).abs() < EPSILON);
        assert!(pid.has_derivative_action());
    }

    #[test]
    fn test_ziegler_nichols_tuning() {
        let k_u = 10.0;
        let t_u = 2.0;
        let pid = ziegler_nichols(k_u, t_u);
        assert!((pid.kp - 6.0).abs() < EPSILON);
        assert!((pid.ki - 6.0).abs() < EPSILON);
        assert!((pid.kd - 1.5).abs() < EPSILON);
    }

    #[test]
    fn test_poly_multiply_linear() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let c = poly_multiply(&a, &b);
        assert!((c[0] - 3.0).abs() < EPSILON);
        assert!((c[1] - 10.0).abs() < EPSILON);
        assert!((c[2] - 8.0).abs() < EPSILON);
    }

    #[test]
    fn test_poly_add() {
        let a = vec![1.0, 2.0, 3.0];
        let b = vec![4.0, 5.0];
        let c = poly_add(&a, &b);
        assert!((c[0] - 5.0).abs() < EPSILON);
        assert!((c[1] - 7.0).abs() < EPSILON);
        assert!((c[2] - 3.0).abs() < EPSILON);
    }

    #[test]
    fn test_pid_transfer_function() {
        let gains = pid_controller(2.0, 1.0, 0.5);
        let (num, den) = pid_transfer(&gains);
        assert!((num[0] - 1.0).abs() < EPSILON);
        assert!((num[1] - 2.0).abs() < EPSILON);
        assert!((num[2] - 0.5).abs() < EPSILON);
        assert!((den[0]).abs() < EPSILON);
        assert!((den[1] - 1.0).abs() < EPSILON);
    }

    #[test]
    fn test_state_space_creation() {
        let ss = state_space_from_tf_second_order(10.0, 0.5);
        assert_eq!(ss.n, 2);
        assert!((ss.a[0][0]).abs() < EPSILON);
        assert!((ss.a[0][1] - 1.0).abs() < EPSILON);
        assert!((ss.a[1][0] - (-100.0)).abs() < EPSILON);
        assert!((ss.a[1][1] - (-10.0)).abs() < EPSILON);
    }

    #[test]
    fn test_simulate_step_converges() {
        let ss = state_space_from_tf_second_order(1.0, 0.7);
        let response = simulate_step(&ss, 0.01, 20.0);
        assert!((response.steady_state - 1.0).abs() < 0.1);
    }

    #[test]
    fn test_overshoot_from_damping_underdamped() {
        let mp = overshoot_from_damping(0.5);
        assert!((mp - 16.303).abs() < 0.1);
    }

    #[test]
    fn test_overshoot_from_damping_critical() {
        let mp = overshoot_from_damping(1.0);
        assert!((mp).abs() < EPSILON);
    }

    #[test]
    fn test_poly_eval_complex() {
        let coeffs = vec![1.0, 2.0, 3.0];
        let s = C64::new(0.0, 1.0);
        let result = poly_eval_complex(&coeffs, &s);
        assert!((result.re - (-2.0)).abs() < EPSILON);
        assert!((result.im - 2.0).abs() < EPSILON);
    }

    #[test]
    fn test_find_roots_quadratic_real() {
        let coeffs = vec![2.0, -3.0, 1.0];
        let roots = find_polynomial_roots(&coeffs);
        assert_eq!(roots.len(), 2);
        let mut real_roots: Vec<f64> = roots.iter().map(|r| r.re).collect();
        real_roots.sort_by(|a, b| a.partial_cmp(b).unwrap());
        assert!((real_roots[0] - 1.0).abs() < 0.01);
        assert!((real_roots[1] - 2.0).abs() < 0.01);
    }

    #[test]
    fn test_find_roots_quadratic_complex() {
        let coeffs = vec![1.0, 0.0, 1.0];
        let roots = find_polynomial_roots(&coeffs);
        assert_eq!(roots.len(), 2);
        assert!(roots[0].re.abs() < 0.01);
        assert!(roots[1].re.abs() < 0.01);
        assert!((roots[0].im.abs() - 1.0).abs() < 0.01);
        assert!((roots[1].im.abs() - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_evaluate_pid_stable() {
        let plant_num = vec![1.0];
        let plant_den = vec![1.0, 1.0];
        let gains = pi_controller(2.0, 0.5);
        let verdict = evaluate_pid(&gains, &plant_num, &plant_den);
        assert!(verdict.is_stable);
        assert!(verdict.has_integral_action);
        assert!(verdict.steady_state_error.abs() < 0.01);
    }

    #[test]
    fn test_evaluate_pid_p_only_has_error() {
        let plant_num = vec![1.0];
        let plant_den = vec![1.0, 1.0];
        let gains = proportional(2.0);
        let verdict = evaluate_pid(&gains, &plant_num, &plant_den);
        assert!(!verdict.has_integral_action);
        assert!((verdict.steady_state_error - 1.0 / 3.0).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__pid_control.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pid_control.rs bytes=22326 sha256=5f59fda1329f2dd641b7017b670daa4f62106252ac81a2ea4de9337c798b5b5e

use std::f64::consts::PI;

use crate::types::C64;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PidGains {
    pub kp: f64,
    pub ki: f64,
    pub kd: f64,
}

impl PidGains {
    pub const fn new(kp: f64, ki: f64, kd: f64) -> Self {
        Self { kp, ki, kd }
    }

    pub fn is_proportional_only(&self) -> bool {
        self.ki.abs() < 1e-15 && self.kd.abs() < 1e-15
    }

    pub fn has_integral_action(&self) -> bool {
        self.ki.abs() >= 1e-15
    }

    pub fn has_derivative_action(&self) -> bool {
        self.kd.abs() >= 1e-15
    }
}

impl Default for PidGains {
    fn default() -> Self {
        Self {
            kp: 1.0,
            ki: 0.0,
            kd: 0.0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct StateSpace {
    pub a: Vec<Vec<f64>>,
    pub b: Vec<f64>,
    pub c: Vec<f64>,
    pub d: f64,
    pub n: usize,
}

impl StateSpace {
    pub fn new(a: Vec<Vec<f64>>, b: Vec<f64>, c: Vec<f64>, d: f64) -> Self {
        let n = b.len();
        Self { a, b, c, d, n }
    }

    pub fn a_times_x(&self, x: &[f64]) -> Vec<f64> {
        let n = self.n;
        let mut result = vec![0.0; n];
        let mut i_iter = (0..n).into_iter();
        loop {
            match i_iter.next() {
                Some(i) => {
                    let mut sum = 0.0;
                    let mut j_iter = (0..n).into_iter();
                    loop {
                        match j_iter.next() {
                            Some(j) => {
                                sum += self.a[i][j] * x[j];
                            }
                            None => break,
                        }
                    }
                    result[i] = sum;
                }
                None => break,
            }
        }
        result
    }

    pub fn c_times_x(&self, x: &[f64]) -> f64 {
        let mut sum = 0.0;
        let mut i_iter = (0..self.n).into_iter();
        loop {
            match i_iter.next() {
                Some(i) => {
                    sum += self.c[i] * x[i];
                }
                None => break,
            }
        }
        sum
    }
}

#[derive(Debug, Clone)]
pub struct StepResponse {
    pub time: Vec<f64>,
    pub output: Vec<f64>,
    pub steady_state: f64,
    pub rise_time: f64,
    pub overshoot: f64,
    pub settling_time: f64,
}

#[derive(Debug, Clone)]
pub struct PidVerdict {
    pub h1_obstruction: f64,
    pub steady_state_error: f64,
    pub overshoot_pct: f64,
    pub is_stable: bool,
    pub has_integral_action: bool,
}

pub fn proportional(kp: f64) -> PidGains {
    PidGains::new(kp, 0.0, 0.0)
}

pub fn pi_controller(kp: f64, ki: f64) -> PidGains {
    PidGains::new(kp, ki, 0.0)
}

pub fn pid_controller(kp: f64, ki: f64, kd: f64) -> PidGains {
    PidGains::new(kp, ki, kd)
}

pub fn ziegler_nichols(k_u: f64, t_u: f64) -> PidGains {
    let kp = 0.6 * k_u;
    let ti = t_u / 2.0;
    let td = t_u / 8.0;
    let ki = kp / ti;
    let kd = kp * td;
    PidGains::new(kp, ki, kd)
}

pub fn pid_transfer(gains: &PidGains) -> (Vec<f64>, Vec<f64>) {
    let num = vec![gains.ki, gains.kp, gains.kd];
    let den = vec![0.0, 1.0];
    (num, den)
}

pub fn poly_multiply(a: &[f64], b: &[f64]) -> Vec<f64> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let n = a.len() + b.len() - 1;
    let mut result = vec![0.0; n];
    let mut i_iter = (0..a.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                let mut j_iter = (0..b.len()).into_iter();
                loop {
                    match j_iter.next() {
                        Some(j) => {
                            result[i + j] += a[i] * b[j];
                        }
                        None => break,
                    }
                }
            }
            None => break,
        }
    }
    result
}

pub fn poly_add(a: &[f64], b: &[f64]) -> Vec<f64> {
    let max_len = a.len().max(b.len());
    let mut result = vec![0.0; max_len];
    let mut i_iter = (0..a.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result[i] += a[i];
            }
            None => break,
        }
    }
    let mut j_iter = (0..b.len()).into_iter();
    loop {
        match j_iter.next() {
            Some(i) => {
                result[i] += b[i];
            }
            None => break,
        }
    }
    result
}

pub fn poly_eval_complex(coeffs: &[f64], s: &C64) -> C64 {
    let mut result = C64::new(0.0, 0.0);
    let mut s_power = C64::new(1.0, 0.0);
    let mut i_iter = (0..coeffs.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result = result + s_power.scale(coeffs[i]);
                s_power = s_power * *s;
            }
            None => break,
        }
    }
    result
}

pub fn closed_loop_tf(
    num_c: &[f64],
    den_c: &[f64],
    num_g: &[f64],
    den_g: &[f64],
) -> (Vec<f64>, Vec<f64>) {
    let num_l = poly_multiply(num_c, num_g);
    let den_l = poly_multiply(den_c, den_g);
    let closed_num = num_l.clone();
    let closed_den = poly_add(&den_l, &num_l);
    (closed_num, closed_den)
}

pub fn steady_state_error_step(num_open: &[f64], den_open: &[f64]) -> f64 {
    let num_dc = if !num_open.is_empty() {
        num_open[0]
    } else {
        0.0
    };
    let den_dc = if !den_open.is_empty() {
        den_open[0]
    } else {
        1.0
    };
    if den_dc.abs() < 1e-15 {
        return 0.0;
    }
    let l_dc = num_dc / den_dc;
    1.0 / (1.0 + l_dc)
}

pub fn state_space_from_tf_second_order(omega_n: f64, zeta: f64) -> StateSpace {
    let a = vec![
        vec![0.0, 1.0],
        vec![-omega_n * omega_n, -2.0 * zeta * omega_n],
    ];
    let b = vec![0.0, 1.0];
    let c = vec![omega_n * omega_n, 0.0];
    let d = 0.0;
    StateSpace::new(a, b, c, d)
}

pub fn simulate_step(ss: &StateSpace, dt: f64, t_final: f64) -> StepResponse {
    let n_steps = (t_final / dt).ceil() as usize;
    let mut time = Vec::with_capacity(n_steps + 1);
    let mut output = Vec::with_capacity(n_steps + 1);
    let mut x = vec![0.0; ss.n];
    let u = 1.0;

    let mut k_iter = (0..=n_steps).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let t = k as f64 * dt;
                time.push(t);
                let y = ss.c_times_x(&x) + ss.d * u;
                output.push(y);
                let ax = ss.a_times_x(&x);
                let mut i_iter = (0..ss.n).into_iter();
                loop {
                    match i_iter.next() {
                        Some(i) => {
                            x[i] += dt * (ax[i] + ss.b[i] * u);
                        }
                        None => break,
                    }
                }
            }
            None => break,
        }
    }

    let steady_state = if output.is_empty() {
        0.0
    } else {
        *output.last().unwrap()
    };
    let y_10 = 0.1 * steady_state;
    let y_90 = 0.9 * steady_state;
    let mut t_10 = 0.0;
    let mut t_90 = t_final;
    let mut found_10 = false;
    let mut rise_iter = (0..output.len()).into_iter();
    loop {
        match rise_iter.next() {
            Some(i) => {
                if !found_10 && output[i] >= y_10 {
                    t_10 = time[i];
                    found_10 = true;
                }
                if found_10 && output[i] >= y_90 {
                    t_90 = time[i];
                    break;
                }
            }
            None => break,
        }
    }
    let rise_time = t_90 - t_10;

    let max_output = output.iter().cloned().fold(0.0_f64, f64::max);
    let overshoot = if steady_state.abs() > 1e-15 {
        ((max_output - steady_state) / steady_state * 100.0).max(0.0)
    } else {
        0.0
    };

    let tolerance = 0.02 * steady_state.abs();
    let mut settling_time = 0.0;
    let mut settle_iter = (0..output.len()).into_iter();
    loop {
        match settle_iter.next() {
            Some(i) => {
                if (output[i] - steady_state).abs() > tolerance {
                    settling_time = time[i];
                }
            }
            None => break,
        }
    }

    StepResponse {
        time,
        output,
        steady_state,
        rise_time,
        overshoot,
        settling_time,
    }
}

pub fn simulate_pid_step(
    gains: &PidGains,
    plant_num: &[f64],
    plant_den: &[f64],
    dt: f64,
    t_final: f64,
) -> StepResponse {
    let b0 = if !plant_num.is_empty() {
        plant_num[0]
    } else {
        1.0
    };
    let a0 = if !plant_den.is_empty() {
        plant_den[0]
    } else {
        1.0
    };
    let a1 = if plant_den.len() > 1 {
        plant_den[1]
    } else {
        0.0
    };

    let omega_n = a0.abs().sqrt();
    let zeta = if omega_n.abs() > 1e-15 {
        a1 / (2.0 * omega_n)
    } else {
        1.0
    };
    let dc_gain = if omega_n.abs() > 1e-15 {
        b0 / (omega_n * omega_n)
    } else {
        1.0
    };

    let n_steps = (t_final / dt).ceil() as usize;
    let mut time = Vec::with_capacity(n_steps + 1);
    let mut output = Vec::with_capacity(n_steps + 1);

    let mut x1 = 0.0;
    let mut x2 = 0.0;
    let mut integral = 0.0;
    let mut prev_error = 0.0;
    let setpoint = 1.0;

    let mut k_iter = (0..=n_steps).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let t = k as f64 * dt;
                time.push(t);
                let y = x1 * dc_gain;
                output.push(y);

                let error = setpoint - y;
                integral += error * dt;
                let derivative = if k > 0 {
                    (error - prev_error) / dt
                } else {
                    0.0
                };
                let u = gains.kp * error + gains.ki * integral + gains.kd * derivative;
                prev_error = error;

                let x1_dot = x2;
                let x2_dot =
                    -omega_n * omega_n * x1 - 2.0 * zeta * omega_n * x2 + omega_n * omega_n * u;
                x1 += dt * x1_dot;
                x2 += dt * x2_dot;
            }
            None => break,
        }
    }

    let steady_state = if output.is_empty() {
        0.0
    } else {
        *output.last().unwrap()
    };
    let y_10 = 0.1 * steady_state.abs();
    let y_90 = 0.9 * steady_state.abs();
    let mut t_10 = 0.0;
    let mut t_90 = t_final;
    let mut found_10 = false;

    let mut rise_iter = (0..output.len()).into_iter();
    loop {
        match rise_iter.next() {
            Some(i) => {
                if !found_10 && output[i].abs() >= y_10 {
                    t_10 = time[i];
                    found_10 = true;
                }
                if found_10 && output[i].abs() >= y_90 {
                    t_90 = time[i];
                    break;
                }
            }
            None => break,
        }
    }
    let rise_time = (t_90 - t_10).max(0.0);

    let max_output = output.iter().cloned().fold(0.0_f64, f64::max);
    let overshoot = if steady_state.abs() > 1e-15 {
        ((max_output - steady_state) / steady_state * 100.0).max(0.0)
    } else {
        0.0
    };

    let tolerance = 0.02 * steady_state.abs().max(0.01);
    let mut settling_time = 0.0;
    let mut settle_iter = (0..output.len()).into_iter();
    loop {
        match settle_iter.next() {
            Some(i) => {
                if (output[i] - steady_state).abs() > tolerance {
                    settling_time = time[i];
                }
            }
            None => break,
        }
    }

    StepResponse {
        time,
        output,
        steady_state,
        rise_time,
        overshoot,
        settling_time,
    }
}

pub fn overshoot_from_damping(zeta: f64) -> f64 {
    if zeta <= 0.0 || zeta >= 1.0 {
        return 0.0;
    }
    let exponent = -PI * zeta / (1.0 - zeta * zeta).sqrt();
    exponent.exp() * 100.0
}

fn find_polynomial_roots(coeffs: &[f64]) -> Vec<C64> {
    if coeffs.is_empty() {
        return vec![];
    }
    let n = coeffs.len() - 1;
    if n == 0 {
        return vec![];
    }
    let leading = coeffs[n];
    if leading.abs() < 1e-15 {
        return find_polynomial_roots(&coeffs[..n]);
    }

    if n == 1 {
        return vec![C64::real(-coeffs[0] / leading)];
    }

    if n == 2 {
        let a = coeffs[2];
        let b = coeffs[1];
        let c = coeffs[0];
        let disc = b * b - 4.0 * a * c;
        if disc >= 0.0 {
            let sqrt_disc = disc.sqrt();
            return vec![
                C64::real((-b + sqrt_disc) / (2.0 * a)),
                C64::real((-b - sqrt_disc) / (2.0 * a)),
            ];
        } else {
            let sqrt_disc = (-disc).sqrt();
            return vec![
                C64::new(-b / (2.0 * a), sqrt_disc / (2.0 * a)),
                C64::new(-b / (2.0 * a), -sqrt_disc / (2.0 * a)),
            ];
        }
    }

    let mut roots = Vec::with_capacity(n);
    let mut k_iter = (0..n).into_iter();
    loop {
        match k_iter.next() {
            Some(k) => {
                let angle = 2.0 * PI * k as f64 / n as f64;
                let mut z = C64::new(angle.cos(), angle.sin());

                let mut newton_iter = (0..50).into_iter();
                loop {
                    match newton_iter.next() {
                        Some(_) => {
                            let p = poly_eval_complex(coeffs, &z);
                            let dp = poly_eval_complex_derivative(coeffs, &z);
                            if dp.mag() < 1e-15 {
                                break;
                            }
                            let step = p / dp;
                            z = z - step;
                            if step.mag() < 1e-12 {
                                break;
                            }
                        }
                        None => break,
                    }
                }
                roots.push(z);
            }
            None => break,
        }
    }
    roots
}

fn poly_eval_complex_derivative(coeffs: &[f64], s: &C64) -> C64 {
    if coeffs.len() <= 1 {
        return C64::new(0.0, 0.0);
    }
    let mut result = C64::new(0.0, 0.0);
    let mut s_power = C64::new(1.0, 0.0);
    let mut i_iter = (1..coeffs.len()).into_iter();
    loop {
        match i_iter.next() {
            Some(i) => {
                result = result + s_power.scale(coeffs[i] * i as f64);
                s_power = s_power * *s;
            }
            None => break,
        }
    }
    result
}

pub fn evaluate_pid(gains: &PidGains, plant_num: &[f64], plant_den: &[f64]) -> PidVerdict {
    let (num_c, den_c) = pid_transfer(gains);
    let num_open = poly_multiply(&num_c, plant_num);
    let den_open = poly_multiply(&den_c, plant_den);
    let (_closed_num, closed_den) = closed_loop_tf(&num_c, &den_c, plant_num, plant_den);

    let poles = find_polynomial_roots(&closed_den);
    let max_real_part = poles.iter().map(|p| p.re).fold(f64::NEG_INFINITY, f64::max);
    let is_stable = max_real_part < 0.0;

    let steady_state_error = steady_state_error_step(&num_open, &den_open);
    let response = simulate_pid_step(gains, plant_num, plant_den, 0.01, 10.0);
    let overshoot_pct = response.overshoot;

    let h1_obstruction = steady_state_error.abs() + max_real_part.max(0.0);

    PidVerdict {
        h1_obstruction,
        steady_state_error,
        overshoot_pct,
        is_stable,
        has_integral_action: gains.has_integral_action(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPSILON: f64 = 1e-10;

    #[test]
    fn test_complex_magnitude() {
        let z = C64::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_phase() {
        let z = C64::new(1.0, 1.0);
        assert!((z.phase() - PI / 4.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_conjugate() {
        let z = C64::new(2.0, 3.0);
        let conj = z.conj();
        assert!((conj.re - 2.0).abs() < EPSILON);
        assert!((conj.im + 3.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_multiplication() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a * b;
        assert!((c.re - (-5.0)).abs() < EPSILON);
        assert!((c.im - 10.0).abs() < EPSILON);
    }

    #[test]
    fn test_complex_division() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a / b;
        assert!((c.re - 11.0 / 25.0).abs() < EPSILON);
        assert!((c.im - 2.0 / 25.0).abs() < EPSILON);
    }

    #[test]
    fn test_proportional_only() {
        let p = proportional(2.5);
        assert!((p.kp - 2.5).abs() < EPSILON);
        assert!(p.is_proportional_only());
        assert!(!p.has_integral_action());
    }

    #[test]
    fn test_pi_controller_creation() {
        let pi = pi_controller(1.0, 0.5);
        assert!((pi.kp - 1.0).abs() < EPSILON);
        assert!((pi.ki - 0.5).abs() < EPSILON);
        assert!((pi.kd).abs() < EPSILON);
        assert!(pi.has_integral_action());
    }

    #[test]
    fn test_pid_controller_creation() {
        let pid = pid_controller(2.0, 1.0, 0.5);
        assert!((pid.kp - 2.0).abs() < EPSILON);
        assert!((pid.ki - 1.0).abs() < EPSILON);
        assert!((pid.kd - 0.5).abs() < EPSILON);
        assert!(pid.has_derivative_action());
    }

    #[test]
    fn test_ziegler_nichols_tuning() {
        let k_u = 10.0;
        let t_u = 2.0;
        let pid = ziegler_nichols(k_u, t_u);
        assert!((pid.kp - 6.0).abs() < EPSILON);
        assert!((pid.ki - 6.0).abs() < EPSILON);
        assert!((pid.kd - 1.5).abs() < EPSILON);
    }

    #[test]
    fn test_poly_multiply_linear() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let c = poly_multiply(&a, &b);
        assert!((c[0] - 3.0).abs() < EPSILON);
        assert!((c[1] - 10.0).abs() < EPSILON);
        assert!((c[2] - 8.0).abs() < EPSILON);
    }

    #[test]
    fn test_poly_add() {
        let a = vec![1.0, 2.0, 3.0];
        let b = vec![4.0, 5.0];
        let c = poly_add(&a, &b);
        assert!((c[0] - 5.0).abs() < EPSILON);
        assert!((c[1] - 7.0).abs() < EPSILON);
        assert!((c[2] - 3.0).abs() < EPSILON);
    }

    #[test]
    fn test_pid_transfer_function() {
        let gains = pid_controller(2.0, 1.0, 0.5);
        let (num, den) = pid_transfer(&gains);
        assert!((num[0] - 1.0).abs() < EPSILON);
        assert!((num[1] - 2.0).abs() < EPSILON);
        assert!((num[2] - 0.5).abs() < EPSILON);
        assert!((den[0]).abs() < EPSILON);
        assert!((den[1] - 1.0).abs() < EPSILON);
    }

    #[test]
    fn test_state_space_creation() {
        let ss = state_space_from_tf_second_order(10.0, 0.5);
        assert_eq!(ss.n, 2);
        assert!((ss.a[0][0]).abs() < EPSILON);
        assert!((ss.a[0][1] - 1.0).abs() < EPSILON);
        assert!((ss.a[1][0] - (-100.0)).abs() < EPSILON);
        assert!((ss.a[1][1] - (-10.0)).abs() < EPSILON);
    }

    #[test]
    fn test_simulate_step_converges() {
        let ss = state_space_from_tf_second_order(1.0, 0.7);
        let response = simulate_step(&ss, 0.01, 20.0);
        assert!((response.steady_state - 1.0).abs() < 0.1);
    }

    #[test]
    fn test_overshoot_from_damping_underdamped() {
        let mp = overshoot_from_damping(0.5);
        assert!((mp - 16.303).abs() < 0.1);
    }

    #[test]
    fn test_overshoot_from_damping_critical() {
        let mp = overshoot_from_damping(1.0);
        assert!((mp).abs() < EPSILON);
    }

    #[test]
    fn test_poly_eval_complex() {
        let coeffs = vec![1.0, 2.0, 3.0];
        let s = C64::new(0.0, 1.0);
        let result = poly_eval_complex(&coeffs, &s);
        assert!((result.re - (-2.0)).abs() < EPSILON);
        assert!((result.im - 2.0).abs() < EPSILON);
    }

    #[test]
    fn test_find_roots_quadratic_real() {
        let coeffs = vec![2.0, -3.0, 1.0];
        let roots = find_polynomial_roots(&coeffs);
        assert_eq!(roots.len(), 2);
        let mut real_roots: Vec<f64> = roots.iter().map(|r| r.re).collect();
        real_roots.sort_by(|a, b| a.partial_cmp(b).unwrap());
        assert!((real_roots[0] - 1.0).abs() < 0.01);
        assert!((real_roots[1] - 2.0).abs() < 0.01);
    }

    #[test]
    fn test_find_roots_quadratic_complex() {
        let coeffs = vec![1.0, 0.0, 1.0];
        let roots = find_polynomial_roots(&coeffs);
        assert_eq!(roots.len(), 2);
        assert!(roots[0].re.abs() < 0.01);
        assert!(roots[1].re.abs() < 0.01);
        assert!((roots[0].im.abs() - 1.0).abs() < 0.01);
        assert!((roots[1].im.abs() - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_evaluate_pid_stable() {
        let plant_num = vec![1.0];
        let plant_den = vec![1.0, 1.0];
        let gains = pi_controller(2.0, 0.5);
        let verdict = evaluate_pid(&gains, &plant_num, &plant_den);
        assert!(verdict.is_stable);
        assert!(verdict.has_integral_action);
        assert!(verdict.steady_state_error.abs() < 0.01);
    }

    #[test]
    fn test_evaluate_pid_p_only_has_error() {
        let plant_num = vec![1.0];
        let plant_den = vec![1.0, 1.0];
        let gains = proportional(2.0);
        let verdict = evaluate_pid(&gains, &plant_num, &plant_den);
        assert!(!verdict.has_integral_action);
        assert!((verdict.steady_state_error - 1.0 / 3.0).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pid_control.rs
