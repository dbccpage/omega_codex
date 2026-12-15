// ═══════════════════════════════════════════════════════════════════
// Lambda L010 — Summability & Transforms
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: dynamical_translation
// Semantic roles: [integrates_systems, dynamical_operator]
// Example operators: [linear_impulse, force_time_integration]
// Domain span: [calculus, dynamical_systems, control_theory, physics]
//
// Implements time-domain integration operators for dynamical systems:
// explicit Euler, symplectic Euler, and RK4 integrators, plus
// impulse response computation for linear systems.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// State of a 1D dynamical system: position and velocity.
#[derive(Debug, Clone, Copy)]
pub struct PhaseState {
    pub x: f64,
    pub v: f64,
    pub t: f64,
}

/// Integration result over a time interval.
#[derive(Debug, Clone)]
pub struct IntegrationResult {
    pub trajectory: Vec<PhaseState>,
    /// Total energy variation (for conservative systems, should be ~0).
    pub energy_drift: f64,
    /// Final state.
    pub final_state: PhaseState,
}

/// Force function type: F(x, v, t) → acceleration.
pub type ForceFunction = Box<dyn Fn(f64, f64, f64) -> f64>;

/// Explicit Euler integrator: x_{n+1} = x_n + dt * v_n, v_{n+1} = v_n + dt * a_n.
pub fn euler_step(state: PhaseState, dt: f64, force: &dyn Fn(f64, f64, f64) -> f64) -> PhaseState {
    let a = force(state.x, state.v, state.t);
    PhaseState {
        x: state.x + dt * state.v,
        v: state.v + dt * a,
        t: state.t + dt,
    }
}

/// Symplectic Euler (leapfrog): preserves phase-space volume.
/// v_{n+1} = v_n + dt * a(x_n), x_{n+1} = x_n + dt * v_{n+1}.
pub fn symplectic_euler_step(
    state: PhaseState,
    dt: f64,
    force: &dyn Fn(f64, f64, f64) -> f64,
) -> PhaseState {
    let a = force(state.x, state.v, state.t);
    let v_new = state.v + dt * a;
    PhaseState {
        x: state.x + dt * v_new,
        v: v_new,
        t: state.t + dt,
    }
}

/// Fourth-order Runge-Kutta for second-order ODE.
pub fn rk4_step(state: PhaseState, dt: f64, force: &dyn Fn(f64, f64, f64) -> f64) -> PhaseState {
    let k1v = force(state.x, state.v, state.t);
    let k1x = state.v;

    let k2v = force(
        state.x + 0.5 * dt * k1x,
        state.v + 0.5 * dt * k1v,
        state.t + 0.5 * dt,
    );
    let k2x = state.v + 0.5 * dt * k1v;

    let k3v = force(
        state.x + 0.5 * dt * k2x,
        state.v + 0.5 * dt * k2v,
        state.t + 0.5 * dt,
    );
    let k3x = state.v + 0.5 * dt * k2v;

    let k4v = force(state.x + dt * k3x, state.v + dt * k3v, state.t + dt);
    let k4x = state.v + dt * k3v;

    PhaseState {
        x: state.x + dt / 6.0 * (k1x + 2.0 * k2x + 2.0 * k3x + k4x),
        v: state.v + dt / 6.0 * (k1v + 2.0 * k2v + 2.0 * k3v + k4v),
        t: state.t + dt,
    }
}

/// Integrate a second-order ODE from initial state over n_steps with step size dt.
pub fn integrate(
    initial: PhaseState,
    dt: f64,
    n_steps: usize,
    force: &dyn Fn(f64, f64, f64) -> f64,
    method: IntegrationMethod,
) -> IntegrationResult {
    let mut state = initial;
    let mut trajectory = vec![state];

    let stepper: fn(PhaseState, f64, &dyn Fn(f64, f64, f64) -> f64) -> PhaseState = match method {
        IntegrationMethod::Euler => euler_step,
        IntegrationMethod::SymplecticEuler => symplectic_euler_step,
        IntegrationMethod::RK4 => rk4_step,
    };

    for _ in 0..n_steps {
        state = stepper(state, dt, force);
        trajectory.push(state);
    }

    // Energy drift: E = 0.5*v² + V(x) — for harmonic oscillator V = 0.5*x²
    let energy = |s: &PhaseState| 0.5 * s.v * s.v + 0.5 * s.x * s.x;
    let e0 = energy(&initial);
    let ef = energy(&state);
    let energy_drift = (ef - e0).abs();

    IntegrationResult {
        trajectory,
        energy_drift,
        final_state: state,
    }
}

#[derive(Debug, Clone, Copy)]
pub enum IntegrationMethod {
    Euler,
    SymplecticEuler,
    RK4,
}

/// Impulse response: apply a unit impulse at t=0 and integrate.
pub fn impulse_response(dt: f64, n_steps: usize, force: &dyn Fn(f64, f64, f64) -> f64) -> Vec<f64> {
    let initial = PhaseState {
        x: 0.0,
        v: 1.0,
        t: 0.0,
    }; // unit impulse in velocity
    let result = integrate(initial, dt, n_steps, force, IntegrationMethod::RK4);
    result.trajectory.iter().map(|s| s.x).collect()
}

pub struct SummabilityTransformsLambda;

impl super::LambdaOp for SummabilityTransformsLambda {
    fn name(&self) -> &'static str {
        "lambda_summability_transforms"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let _text = input.as_str();

        // Default demo: harmonic oscillator x'' = -x, x(0)=1, v(0)=0
        let initial = PhaseState {
            x: 1.0,
            v: 0.0,
            t: 0.0,
        };
        let force = |x: f64, _v: f64, _t: f64| -x; // F = -x
        let dt = 0.01;
        let n_steps = 628; // ~one full period (2π)

        let result_symplectic = integrate(
            initial,
            dt,
            n_steps,
            &force,
            IntegrationMethod::SymplecticEuler,
        );
        let result_rk4 = integrate(initial, dt, n_steps, &force, IntegrationMethod::RK4);

        Ok(NemotronValue::Text(format!(
            "harmonic_oscillator: symplectic_drift={:.2e}, rk4_drift={:.2e}, x_final_rk4={:.6}",
            result_symplectic.energy_drift, result_rk4.energy_drift, result_rk4.final_state.x
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn harmonic_oscillator_rk4_conserves_energy() {
        let initial = PhaseState {
            x: 1.0,
            v: 0.0,
            t: 0.0,
        };
        let force = |x: f64, _v: f64, _t: f64| -x;
        let result = integrate(initial, 0.001, 6283, &force, IntegrationMethod::RK4);
        assert!(
            result.energy_drift < 1e-8,
            "RK4 energy drift: {:.2e}",
            result.energy_drift
        );
    }

    #[test]
    fn symplectic_bounded_energy_drift() {
        let initial = PhaseState {
            x: 1.0,
            v: 0.0,
            t: 0.0,
        };
        let force = |x: f64, _v: f64, _t: f64| -x;
        let result = integrate(
            initial,
            0.01,
            628,
            &force,
            IntegrationMethod::SymplecticEuler,
        );
        // Symplectic: energy oscillates but stays bounded
        assert!(
            result.energy_drift < 0.01,
            "Symplectic energy drift: {:.2e}",
            result.energy_drift
        );
    }

    #[test]
    fn euler_has_larger_drift() {
        let initial = PhaseState {
            x: 1.0,
            v: 0.0,
            t: 0.0,
        };
        let force = |x: f64, _v: f64, _t: f64| -x;
        let result_euler = integrate(initial, 0.01, 628, &force, IntegrationMethod::Euler);
        let result_rk4 = integrate(initial, 0.01, 628, &force, IntegrationMethod::RK4);
        assert!(
            result_euler.energy_drift > result_rk4.energy_drift,
            "Euler should drift more than RK4"
        );
    }

    #[test]
    fn impulse_response_nonzero() {
        let force = |x: f64, _v: f64, _t: f64| -x;
        let resp = impulse_response(0.01, 100, &force);
        assert!(resp.len() == 101);
        assert!(resp[50].abs() > 0.01, "Impulse should produce motion");
    }

    #[test]
    fn apply_via_trait() {
        let op = SummabilityTransformsLambda;
        let input = NemotronValue::Text("harmonic".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("rk4_drift="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SummabilityTransformsLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for SummabilityTransformsLambda {
    fn name(&self) -> &'static str {
        "lambda_summability_transforms"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for SummabilityTransformsLambda {}
