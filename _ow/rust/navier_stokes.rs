// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__navier_stokes.rs bytes=33259 sha256=bc2065e5887f2154f5a7bfb09bae9cfee636319f3a1394c8bab84fbf4231545a
// ── Lambda 511: Volume VI (Fluid Mechanics) ──
// Navier-Stokes as Euler-Lagrange on SDiff(M), viscosity as damping.
//
// Arnold's geometric mechanics: inviscid Euler equations = geodesic flow
// on SDiff(M) with right-invariant L² metric. Viscosity ν > 0 introduces
// a damping natural transformation that dissipates kinetic energy.
//
// H¹ obstruction = cumulative viscous energy dissipation:
//   H¹ = 0  ⟹ inviscid (Euler), geodesic, energy conserved
//   H¹ > 0  ⟹ viscous (Navier-Stokes), energy lost to heat
//
// Compressed into L055 (Connections): geodesic flow on a Lie group
// is governed by the connection/metric structure.

/// Spatial dimension (2D fluid on a grid).
pub const DIM: usize = 2;

/// A discrete velocity field on an N×N grid.
/// v\[i\]\[j\] = (vx, vy) at grid point (i, j).
#[derive(Clone, Debug)]
pub struct VelocityField {
    pub n: usize,
    pub dx: f64,
    pub v: Vec<Vec<[f64; DIM]>>,
}

/// Pressure field on an N×N grid.
#[derive(Clone, Debug)]
pub struct PressureField {
    pub n: usize,
    pub p: Vec<Vec<f64>>,
}

/// Full fluid state.
#[derive(Clone, Debug)]
pub struct FluidState {
    pub velocity: VelocityField,
    pub pressure: PressureField,
    pub rho: f64,
    pub nu: f64,
    pub time: f64,
}

/// Verdict from evaluating the Navier-Stokes geodesic flow.
#[derive(Clone, Debug)]
pub struct NavierStokesVerdict {
    pub h1_obstruction: f64,
    pub initial_energy: f64,
    pub final_energy: f64,
    pub energy_dissipated: f64,
    pub max_vorticity: f64,
    pub incompressibility_residual: f64,
    pub reynolds_number: f64,
    pub n_steps: usize,
    pub is_inviscid: bool,
}

// ── Velocity field constructors ──

impl VelocityField {
    pub fn zeros(n: usize, dx: f64) -> Self {
        Self {
            n,
            dx,
            v: vec![vec![[0.0; DIM]; n]; n],
        }
    }
}

impl PressureField {
    pub fn zeros(n: usize) -> Self {
        Self {
            n,
            p: vec![vec![0.0; n]; n],
        }
    }
}

// ── Periodic index helper ──

fn pidx(i: isize, n: usize) -> usize {
    ((i % n as isize) + n as isize) as usize % n
}

// ── Differential operators (periodic boundary, central differences) ──

/// Partial derivative ∂v_component/∂x_dir at (i,j).
fn partial(v: &VelocityField, component: usize, dir: usize, i: usize, j: usize) -> f64 {
    let n = v.n;
    let inv2dx = 0.5 / v.dx;
    match dir {
        0 => {
            (v.v[pidx(i as isize + 1, n)][j][component]
                - v.v[pidx(i as isize - 1, n)][j][component])
                * inv2dx
        }
        1 => {
            (v.v[i][pidx(j as isize + 1, n)][component]
                - v.v[i][pidx(j as isize - 1, n)][component])
                * inv2dx
        }
        _ => 0.0,
    }
}

/// Laplacian ∇²v_component at (i,j).
fn laplacian(v: &VelocityField, component: usize, i: usize, j: usize) -> f64 {
    let n = v.n;
    let inv_dx2 = 1.0 / (v.dx * v.dx);
    let c = v.v[i][j][component];
    let lap_x = v.v[pidx(i as isize + 1, n)][j][component]
        + v.v[pidx(i as isize - 1, n)][j][component]
        - 2.0 * c;
    let lap_y = v.v[i][pidx(j as isize + 1, n)][component]
        + v.v[i][pidx(j as isize - 1, n)][component]
        - 2.0 * c;
    (lap_x + lap_y) * inv_dx2
}

/// Divergence ∇·v at (i,j).
pub fn divergence(v: &VelocityField, i: usize, j: usize) -> f64 {
    partial(v, 0, 0, i, j) + partial(v, 1, 1, i, j)
}

/// Vorticity ω = ∂v_y/∂x - ∂v_x/∂y at (i,j) (scalar in 2D).
pub fn vorticity(v: &VelocityField, i: usize, j: usize) -> f64 {
    partial(v, 1, 0, i, j) - partial(v, 0, 1, i, j)
}

// ── Advection: (v·∇)v ──

/// Nonlinear advection term (v·∇)v_component at (i,j).
fn advection(v: &VelocityField, component: usize, i: usize, j: usize) -> f64 {
    let vx = v.v[i][j][0];
    let vy = v.v[i][j][1];
    vx * partial(v, component, 0, i, j) + vy * partial(v, component, 1, i, j)
}

// ── Pressure gradient ──

/// ∂p/∂x_dir at (i,j).
fn pressure_gradient(p: &PressureField, dir: usize, dx: f64, i: usize, j: usize) -> f64 {
    let n = p.n;
    let inv2dx = 0.5 / dx;
    match dir {
        0 => (p.p[pidx(i as isize + 1, n)][j] - p.p[pidx(i as isize - 1, n)][j]) * inv2dx,
        1 => (p.p[i][pidx(j as isize + 1, n)] - p.p[i][pidx(j as isize - 1, n)]) * inv2dx,
        _ => 0.0,
    }
}

// ── Pressure solve (Jacobi iteration for ∇²p = RHS) ──

/// Solve ∇²p = rhs on periodic domain via Jacobi iteration.
fn solve_pressure(rhs: &[Vec<f64>], n: usize, dx: f64, max_iter: usize) -> PressureField {
    let mut p = PressureField::zeros(n);
    let dx2 = dx * dx;
    {
        let mut __iter = (0..max_iter).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let old = p.p.clone();
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(j) => {
                                                let neighbors = old[pidx(i as isize + 1, n)][j]
                                                    + old[pidx(i as isize - 1, n)][j]
                                                    + old[i][pidx(j as isize + 1, n)]
                                                    + old[i][pidx(j as isize - 1, n)];
                                                p.p[i][j] = 0.25 * (neighbors - dx2 * rhs[i][j]);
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
                None => break,
            }
        }
    }
    p
}

// ── Kinetic energy ──

/// E = (ρ/2) ∫ |v|² dx = (ρ/2) Σ |v_ij|² dx²
pub fn kinetic_energy(v: &VelocityField, rho: f64) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut e = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                e += v.v[i][j][0] * v.v[i][j][0] + v.v[i][j][1] * v.v[i][j][1];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    0.5 * rho * e * dx2
}

/// Enstrophy Ω = (1/2) ∫ |ω|² dx
pub fn enstrophy(v: &VelocityField) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut omega = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let w = vorticity(v, i, j);
                                omega += w * w;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    0.5 * omega * dx2
}

/// Maximum absolute vorticity.
pub fn max_vorticity(v: &VelocityField) -> f64 {
    let mut mx = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                mx = mx.max(vorticity(v, i, j).abs());
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    mx
}

/// Maximum divergence residual (incompressibility check).
pub fn max_divergence(v: &VelocityField) -> f64 {
    let mut mx = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                mx = mx.max(divergence(v, i, j).abs());
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    mx
}

// ── Viscous dissipation rate ──

/// Instantaneous viscous dissipation rate: ε = ρν ∫ |∇v|² dx
/// In 2D: |∇v|² = Σ_c Σ_d (∂v_c/∂x_d)²
pub fn viscous_dissipation_rate(v: &VelocityField, rho: f64, nu: f64) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut rate = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            let mut __iter = (0..DIM).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(d) => {
                                                        let dv = partial(v, c, d, i, j);
                                                        rate += dv * dv;
                                                    }
                                                    None => break,
                                                }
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
                None => break,
            }
        }
    }
    rho * nu * rate * dx2
}

// ── Time stepping: projection method ──

/// One time step of incompressible Navier-Stokes via Chorin projection.
///
/// 1. Tentative velocity: v* = v + dt(-( v·∇)v + ν∇²v)
/// 2. Pressure Poisson: ∇²p = (ρ/dt)∇·v*
/// 3. Correction: v^{n+1} = v* - (dt/ρ)∇p
pub fn step(state: &FluidState, dt: f64) -> FluidState {
    let n = state.velocity.n;
    let dx = state.velocity.dx;
    let rho = state.rho;
    let nu = state.nu;

    // Step 1: tentative velocity
    let mut v_star = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            let adv = advection(&state.velocity, c, i, j);
                                            let lap = laplacian(&state.velocity, c, i, j);
                                            v_star.v[i][j][c] =
                                                state.velocity.v[i][j][c] + dt * (-adv + nu * lap);
                                        }
                                        None => break,
                                    }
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

    // Step 2: pressure Poisson equation
    let mut rhs = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                rhs[i][j] = (rho / dt) * divergence(&v_star, i, j);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let pressure = solve_pressure(&rhs, n, dx, 100);

    // Step 3: velocity correction
    let mut v_new = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            v_new.v[i][j][c] = v_star.v[i][j][c]
                                                - (dt / rho)
                                                    * pressure_gradient(&pressure, c, dx, i, j);
                                        }
                                        None => break,
                                    }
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

    FluidState {
        velocity: v_new,
        pressure,
        rho,
        nu,
        time: state.time + dt,
    }
}

// ── Euler step (inviscid, ν = 0) ──

/// One step of inviscid Euler equations (geodesic on SDiff(M)).
pub fn euler_step(state: &FluidState, dt: f64) -> FluidState {
    let mut inviscid = state.clone();
    inviscid.nu = 0.0;
    step(&inviscid, dt)
}

// ── H¹ obstruction: cumulative viscous dissipation ──

/// H¹ = cumulative energy dissipated by viscosity over n_steps.
/// For Euler (ν=0): H¹ = 0 exactly.
/// For NS (ν>0): H¹ > 0, grows with ν and velocity gradients.
pub fn h1_viscous_dissipation(state: &FluidState, dt: f64, n_steps: usize) -> f64 {
    let mut current = state.clone();
    let mut total_dissipation = 0.0;
    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let rate = viscous_dissipation_rate(&current.velocity, current.rho, current.nu);
                    total_dissipation += rate * dt;
                    current = step(&current, dt);
                }
                None => break,
            }
        }
    }
    total_dissipation
}

/// Reynolds number Re = UL/ν where U = max|v|, L = domain size.
pub fn reynolds_number(v: &VelocityField, nu: f64) -> f64 {
    if nu <= 0.0 {
        return f64::INFINITY;
    }
    let mut u_max = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let speed = (v.v[i][j][0].powi(2) + v.v[i][j][1].powi(2)).sqrt();
                                u_max = u_max.max(speed);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let l = v.n as f64 * v.dx;
    u_max * l / nu
}

// ── Standard flow configurations ──

/// Taylor-Green vortex: v = (sin(x)cos(y), -cos(x)sin(y)).
/// Exact solution to Euler equations; decays exponentially under NS.
pub fn taylor_green_vortex(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let x = i as f64 * dx;
                                let y = j as f64 * dx;
                                v.v[i][j][0] = x.sin() * y.cos();
                                v.v[i][j][1] = -x.cos() * y.sin();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

/// Shear flow: v = (sin(2πy/L), 0). Tests viscous diffusion.
pub fn shear_flow(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let y = j as f64 * dx;
                                v.v[i][j][0] = y.sin();
                                v.v[i][j][1] = 0.0;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

/// Quiescent fluid: v = 0 everywhere. Trivial fixed point.
pub fn quiescent(n: usize) -> FluidState {
    let dx = 2.0 * std::f64::consts::PI / n as f64;
    FluidState {
        velocity: VelocityField::zeros(n, dx),
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu: 0.0,
        time: 0.0,
    }
}

/// Double shear layer: counter-propagating shear with perturbation.
pub fn double_shear_layer(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let delta = 0.05;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let x = i as f64 * dx;
                                let y = j as f64 * dx;
                                let vy_base = if y < std::f64::consts::PI {
                                    (y / delta).tanh()
                                } else {
                                    ((l - y) / delta).tanh()
                                };
                                v.v[i][j][0] = vy_base;
                                v.v[i][j][1] = delta * (2.0 * x).sin();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

// ── Full evaluation ──

/// Evaluate Navier-Stokes geodesic flow over n_steps time steps.
pub fn evaluate_navier_stokes(state: &FluidState, dt: f64, n_steps: usize) -> NavierStokesVerdict {
    let initial_energy = kinetic_energy(&state.velocity, state.rho);
    let mut current = state.clone();
    let mut total_dissipation = 0.0;

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let rate = viscous_dissipation_rate(&current.velocity, current.rho, current.nu);
                    total_dissipation += rate * dt;
                    current = step(&current, dt);
                }
                None => break,
            }
        }
    }

    let final_energy = kinetic_energy(&current.velocity, current.rho);
    let max_vort = max_vorticity(&current.velocity);
    let div_res = max_divergence(&current.velocity);
    let re = reynolds_number(&state.velocity, state.nu);

    NavierStokesVerdict {
        h1_obstruction: total_dissipation,
        initial_energy,
        final_energy,
        energy_dissipated: initial_energy - final_energy,
        max_vorticity: max_vort,
        incompressibility_residual: div_res,
        reynolds_number: re,
        n_steps,
        is_inviscid: state.nu == 0.0,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests (20)
// ═══════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const N: usize = 32;
    const TOL: f64 = 1e-6;

    // --- 1. Taylor-Green initial energy ---
    #[test]
    fn test_taylor_green_initial_energy() {
        let state = taylor_green_vortex(N, 0.0);
        let e = kinetic_energy(&state.velocity, state.rho);
        // E = (1/2) ∫∫ (sin²x cos²y + cos²x sin²y) dx dy = π²
        let expected = std::f64::consts::PI * std::f64::consts::PI;
        assert!(
            (e - expected).abs() / expected < 0.05,
            "Taylor-Green energy {e} should be near π² = {expected}"
        );
    }

    // --- 2. Quiescent fluid has zero energy ---
    #[test]
    fn test_quiescent_zero_energy() {
        let state = quiescent(N);
        let e = kinetic_energy(&state.velocity, state.rho);
        assert!(e.abs() < TOL, "Quiescent energy should be zero, got {e}");
    }

    // --- 3. Quiescent fluid stays quiescent ---
    #[test]
    fn test_quiescent_stays_quiescent() {
        let mut state = quiescent(N);
        state.nu = 0.1;
        let after = step(&state, 0.01);
        let e = kinetic_energy(&after.velocity, after.rho);
        assert!(e.abs() < TOL, "Quiescent should remain at zero energy");
    }

    // --- 4. Inviscid Euler conserves energy ---
    #[test]
    fn test_euler_conserves_energy() {
        let state = taylor_green_vortex(N, 0.0);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..20).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = euler_step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        let drift = (e1 - e0).abs() / e0;
        assert!(drift < 0.05, "Euler energy drift {drift} exceeds 5%");
    }

    // --- 5. Viscous NS dissipates energy ---
    #[test]
    fn test_viscous_dissipates_energy() {
        let state = taylor_green_vortex(N, 0.1);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..40).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        assert!(
            e1 < e0,
            "Viscous flow must dissipate: E_final {e1} >= E_initial {e0}"
        );
    }

    // --- 6. H¹ = 0 for inviscid ---
    #[test]
    fn test_h1_zero_inviscid() {
        let state = taylor_green_vortex(N, 0.0);
        let h1 = h1_viscous_dissipation(&state, 0.005, 10);
        assert!(h1.abs() < TOL, "H¹ should be 0 for inviscid, got {h1}");
    }

    // --- 7. H¹ > 0 for viscous ---
    #[test]
    fn test_h1_positive_viscous() {
        let state = taylor_green_vortex(N, 0.1);
        let h1 = h1_viscous_dissipation(&state, 0.005, 20);
        assert!(h1 > 0.0, "H¹ should be > 0 for viscous, got {h1}");
    }

    // --- 8. More viscosity = more dissipation ---
    #[test]
    fn test_more_viscosity_more_dissipation() {
        let dt = 0.005;
        let steps = 20;
        let s1 = taylor_green_vortex(N, 0.01);
        let s2 = taylor_green_vortex(N, 0.1);
        let h1_low = h1_viscous_dissipation(&s1, dt, steps);
        let h1_high = h1_viscous_dissipation(&s2, dt, steps);
        assert!(
            h1_high > h1_low,
            "H¹(ν=0.1) = {h1_high} should exceed H¹(ν=0.01) = {h1_low}"
        );
    }

    // --- 9. Taylor-Green divergence-free initially ---
    #[test]
    fn test_taylor_green_divergence_free() {
        let state = taylor_green_vortex(N, 0.0);
        let max_div = max_divergence(&state.velocity);
        assert!(
            max_div < 0.1,
            "Taylor-Green should be nearly div-free, got {max_div}"
        );
    }

    // --- 10. Taylor-Green vorticity matches analytic ---
    #[test]
    fn test_taylor_green_vorticity() {
        let state = taylor_green_vortex(N, 0.0);
        // ω = ∂v_y/∂x - ∂v_x/∂y = sin(x)sin(y) - (-sin(y)sin(x)) = 2sin(x)sin(y)
        let n = state.velocity.n;
        let dx = state.velocity.dx;
        let mid = n / 4; // x = π/2, y = π/2 => ω = 2
        let x = mid as f64 * dx;
        let y = mid as f64 * dx;
        let expected = 2.0 * x.sin() * y.sin();
        let computed = vorticity(&state.velocity, mid, mid);
        assert!(
            (computed - expected).abs() < 0.5,
            "Vorticity at ({x:.2},{y:.2}): computed {computed:.4} vs expected {expected:.4}"
        );
    }

    // --- 11. Shear flow viscous decay ---
    #[test]
    fn test_shear_flow_viscous_decay() {
        let state = shear_flow(N, 0.1);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..50).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        assert!(e1 < e0, "Shear flow must decay: {e1} >= {e0}");
    }

    // --- 12. Reynolds number computation ---
    #[test]
    fn test_reynolds_number() {
        let state = taylor_green_vortex(N, 0.1);
        let re = reynolds_number(&state.velocity, state.nu);
        // U_max ≈ 1, L = 2π, ν = 0.1 => Re ≈ 63
        assert!(re > 10.0 && re < 200.0, "Re = {re} out of expected range");
    }

    // --- 13. Reynolds infinite for inviscid ---
    #[test]
    fn test_reynolds_infinite_inviscid() {
        let state = taylor_green_vortex(N, 0.0);
        let re = reynolds_number(&state.velocity, 0.0);
        assert!(re.is_infinite(), "Re should be infinite for ν=0");
    }

    // --- 14. Enstrophy nonnegative ---
    #[test]
    fn test_enstrophy_nonnegative() {
        let state = taylor_green_vortex(N, 0.0);
        let omega = enstrophy(&state.velocity);
        assert!(omega >= 0.0, "Enstrophy must be ≥ 0, got {omega}");
    }

    // --- 15. Energy dissipated matches H¹ approximately ---
    #[test]
    fn test_energy_dissipated_matches_h1() {
        let state = taylor_green_vortex(N, 0.05);
        let dt = 0.005;
        let steps = 30;
        let verdict = evaluate_navier_stokes(&state, dt, steps);
        // Energy dissipated = E_initial - E_final should be close to H¹
        let direct_loss = verdict.initial_energy - verdict.final_energy;
        // They won't match exactly due to numerical scheme, but same order
        assert!(verdict.h1_obstruction > 0.0, "H¹ should be positive");
        assert!(direct_loss > 0.0, "Energy loss should be positive");
        // Both should be within factor of 5 of each other
        let ratio = if direct_loss > verdict.h1_obstruction {
            direct_loss / verdict.h1_obstruction
        } else {
            verdict.h1_obstruction / direct_loss
        };
        assert!(ratio < 10.0, "H¹ / energy loss ratio {ratio} too large");
    }

    // --- 16. Verdict inviscid flag ---
    #[test]
    fn test_verdict_inviscid_flag() {
        let state = taylor_green_vortex(N, 0.0);
        let verdict = evaluate_navier_stokes(&state, 0.005, 5);
        assert!(verdict.is_inviscid, "Should be flagged inviscid");
    }

    // --- 17. Verdict viscous flag ---
    #[test]
    fn test_verdict_viscous_flag() {
        let state = taylor_green_vortex(N, 0.1);
        let verdict = evaluate_navier_stokes(&state, 0.005, 5);
        assert!(!verdict.is_inviscid, "Should NOT be flagged inviscid");
    }

    // --- 18. Double shear layer has high vorticity ---
    #[test]
    fn test_double_shear_high_vorticity() {
        let state = double_shear_layer(N, 0.01);
        let max_vort = max_vorticity(&state.velocity);
        assert!(
            max_vort > 1.0,
            "Double shear should have high vorticity, got {max_vort}"
        );
    }

    // --- 19. Viscous dissipation rate zero for quiescent ---
    #[test]
    fn test_dissipation_rate_zero_quiescent() {
        let state = quiescent(N);
        let rate = viscous_dissipation_rate(&state.velocity, 1.0, 0.1);
        assert!(
            rate.abs() < TOL,
            "Dissipation rate for quiescent should be 0, got {rate}"
        );
    }

    // --- 20. Second law: H¹ ≥ 0 for all configurations ---
    #[test]
    fn test_second_law_h1_nonnegative() {
        let dt = 0.005;
        let steps = 10;
        let configs: Vec<FluidState> = vec![
            taylor_green_vortex(16, 0.0),
            taylor_green_vortex(16, 0.01),
            taylor_green_vortex(16, 0.1),
            shear_flow(16, 0.05),
            quiescent(16),
        ];
        {
            let mut __iter = (configs.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((idx, state)) => {
                        let h1 = h1_viscous_dissipation(state, dt, steps);
                        assert!(h1 >= -TOL, "Config {idx}: H¹ = {h1} violates H¹ ≥ 0");
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__navier_stokes.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__navier_stokes.rs bytes=28061 sha256=50138b43180bcc80870155255c085c959e9754fa018e05a025298e5d4131fba8

pub const DIM: usize = 2;

#[derive(Clone, Debug)]
pub struct VelocityField {
    pub n: usize,
    pub dx: f64,
    pub v: Vec<Vec<[f64; DIM]>>,
}

#[derive(Clone, Debug)]
pub struct PressureField {
    pub n: usize,
    pub p: Vec<Vec<f64>>,
}

#[derive(Clone, Debug)]
pub struct FluidState {
    pub velocity: VelocityField,
    pub pressure: PressureField,
    pub rho: f64,
    pub nu: f64,
    pub time: f64,
}

#[derive(Clone, Debug)]
pub struct NavierStokesVerdict {
    pub h1_obstruction: f64,
    pub initial_energy: f64,
    pub final_energy: f64,
    pub energy_dissipated: f64,
    pub max_vorticity: f64,
    pub incompressibility_residual: f64,
    pub reynolds_number: f64,
    pub n_steps: usize,
    pub is_inviscid: bool,
}

impl VelocityField {
    pub fn zeros(n: usize, dx: f64) -> Self {
        Self {
            n,
            dx,
            v: vec![vec![[0.0; DIM]; n]; n],
        }
    }
}

impl PressureField {
    pub fn zeros(n: usize) -> Self {
        Self {
            n,
            p: vec![vec![0.0; n]; n],
        }
    }
}

fn pidx(i: isize, n: usize) -> usize {
    ((i % n as isize) + n as isize) as usize % n
}

fn partial(v: &VelocityField, component: usize, dir: usize, i: usize, j: usize) -> f64 {
    let n = v.n;
    let inv2dx = 0.5 / v.dx;
    match dir {
        0 => {
            (v.v[pidx(i as isize + 1, n)][j][component]
                - v.v[pidx(i as isize - 1, n)][j][component])
                * inv2dx
        }
        1 => {
            (v.v[i][pidx(j as isize + 1, n)][component]
                - v.v[i][pidx(j as isize - 1, n)][component])
                * inv2dx
        }
        _ => 0.0,
    }
}

fn laplacian(v: &VelocityField, component: usize, i: usize, j: usize) -> f64 {
    let n = v.n;
    let inv_dx2 = 1.0 / (v.dx * v.dx);
    let c = v.v[i][j][component];
    let lap_x = v.v[pidx(i as isize + 1, n)][j][component]
        + v.v[pidx(i as isize - 1, n)][j][component]
        - 2.0 * c;
    let lap_y = v.v[i][pidx(j as isize + 1, n)][component]
        + v.v[i][pidx(j as isize - 1, n)][component]
        - 2.0 * c;
    (lap_x + lap_y) * inv_dx2
}

pub fn divergence(v: &VelocityField, i: usize, j: usize) -> f64 {
    partial(v, 0, 0, i, j) + partial(v, 1, 1, i, j)
}

pub fn vorticity(v: &VelocityField, i: usize, j: usize) -> f64 {
    partial(v, 1, 0, i, j) - partial(v, 0, 1, i, j)
}

fn advection(v: &VelocityField, component: usize, i: usize, j: usize) -> f64 {
    let vx = v.v[i][j][0];
    let vy = v.v[i][j][1];
    vx * partial(v, component, 0, i, j) + vy * partial(v, component, 1, i, j)
}

fn pressure_gradient(p: &PressureField, dir: usize, dx: f64, i: usize, j: usize) -> f64 {
    let n = p.n;
    let inv2dx = 0.5 / dx;
    match dir {
        0 => (p.p[pidx(i as isize + 1, n)][j] - p.p[pidx(i as isize - 1, n)][j]) * inv2dx,
        1 => (p.p[i][pidx(j as isize + 1, n)] - p.p[i][pidx(j as isize - 1, n)]) * inv2dx,
        _ => 0.0,
    }
}

fn solve_pressure(rhs: &[Vec<f64>], n: usize, dx: f64, max_iter: usize) -> PressureField {
    let mut p = PressureField::zeros(n);
    let dx2 = dx * dx;
    {
        let mut __iter = (0..max_iter).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let old = p.p.clone();
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(j) => {
                                                let neighbors = old[pidx(i as isize + 1, n)][j]
                                                    + old[pidx(i as isize - 1, n)][j]
                                                    + old[i][pidx(j as isize + 1, n)]
                                                    + old[i][pidx(j as isize - 1, n)];
                                                p.p[i][j] = 0.25 * (neighbors - dx2 * rhs[i][j]);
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
                None => break,
            }
        }
    }
    p
}

pub fn kinetic_energy(v: &VelocityField, rho: f64) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut e = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                e += v.v[i][j][0] * v.v[i][j][0] + v.v[i][j][1] * v.v[i][j][1];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    0.5 * rho * e * dx2
}

pub fn enstrophy(v: &VelocityField) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut omega = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let w = vorticity(v, i, j);
                                omega += w * w;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    0.5 * omega * dx2
}

pub fn max_vorticity(v: &VelocityField) -> f64 {
    let mut mx = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                mx = mx.max(vorticity(v, i, j).abs());
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    mx
}

pub fn max_divergence(v: &VelocityField) -> f64 {
    let mut mx = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                mx = mx.max(divergence(v, i, j).abs());
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    mx
}

pub fn viscous_dissipation_rate(v: &VelocityField, rho: f64, nu: f64) -> f64 {
    let dx2 = v.dx * v.dx;
    let mut rate = 0.0;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            let mut __iter = (0..DIM).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(d) => {
                                                        let dv = partial(v, c, d, i, j);
                                                        rate += dv * dv;
                                                    }
                                                    None => break,
                                                }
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
                None => break,
            }
        }
    }
    rho * nu * rate * dx2
}

pub fn step(state: &FluidState, dt: f64) -> FluidState {
    let n = state.velocity.n;
    let dx = state.velocity.dx;
    let rho = state.rho;
    let nu = state.nu;

    let mut v_star = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            let adv = advection(&state.velocity, c, i, j);
                                            let lap = laplacian(&state.velocity, c, i, j);
                                            v_star.v[i][j][c] =
                                                state.velocity.v[i][j][c] + dt * (-adv + nu * lap);
                                        }
                                        None => break,
                                    }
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

    let mut rhs = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                rhs[i][j] = (rho / dt) * divergence(&v_star, i, j);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let pressure = solve_pressure(&rhs, n, dx, 100);

    let mut v_new = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(c) => {
                                            v_new.v[i][j][c] = v_star.v[i][j][c]
                                                - (dt / rho)
                                                    * pressure_gradient(&pressure, c, dx, i, j);
                                        }
                                        None => break,
                                    }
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

    FluidState {
        velocity: v_new,
        pressure,
        rho,
        nu,
        time: state.time + dt,
    }
}

pub fn euler_step(state: &FluidState, dt: f64) -> FluidState {
    let mut inviscid = state.clone();
    inviscid.nu = 0.0;
    step(&inviscid, dt)
}

pub fn h1_viscous_dissipation(state: &FluidState, dt: f64, n_steps: usize) -> f64 {
    let mut current = state.clone();
    let mut total_dissipation = 0.0;
    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let rate = viscous_dissipation_rate(&current.velocity, current.rho, current.nu);
                    total_dissipation += rate * dt;
                    current = step(&current, dt);
                }
                None => break,
            }
        }
    }
    total_dissipation
}

pub fn reynolds_number(v: &VelocityField, nu: f64) -> f64 {
    if nu <= 0.0 {
        return f64::INFINITY;
    }
    let mut u_max = 0.0_f64;
    {
        let mut __iter = (0..v.n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..v.n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let speed = (v.v[i][j][0].powi(2) + v.v[i][j][1].powi(2)).sqrt();
                                u_max = u_max.max(speed);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let l = v.n as f64 * v.dx;
    u_max * l / nu
}

pub fn taylor_green_vortex(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let x = i as f64 * dx;
                                let y = j as f64 * dx;
                                v.v[i][j][0] = x.sin() * y.cos();
                                v.v[i][j][1] = -x.cos() * y.sin();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

pub fn shear_flow(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let y = j as f64 * dx;
                                v.v[i][j][0] = y.sin();
                                v.v[i][j][1] = 0.0;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

pub fn quiescent(n: usize) -> FluidState {
    let dx = 2.0 * std::f64::consts::PI / n as f64;
    FluidState {
        velocity: VelocityField::zeros(n, dx),
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu: 0.0,
        time: 0.0,
    }
}

pub fn double_shear_layer(n: usize, nu: f64) -> FluidState {
    let l = 2.0 * std::f64::consts::PI;
    let dx = l / n as f64;
    let delta = 0.05;
    let mut v = VelocityField::zeros(n, dx);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let x = i as f64 * dx;
                                let y = j as f64 * dx;
                                let vy_base = if y < std::f64::consts::PI {
                                    (y / delta).tanh()
                                } else {
                                    ((l - y) / delta).tanh()
                                };
                                v.v[i][j][0] = vy_base;
                                v.v[i][j][1] = delta * (2.0 * x).sin();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FluidState {
        velocity: v,
        pressure: PressureField::zeros(n),
        rho: 1.0,
        nu,
        time: 0.0,
    }
}

pub fn evaluate_navier_stokes(state: &FluidState, dt: f64, n_steps: usize) -> NavierStokesVerdict {
    let initial_energy = kinetic_energy(&state.velocity, state.rho);
    let mut current = state.clone();
    let mut total_dissipation = 0.0;

    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let rate = viscous_dissipation_rate(&current.velocity, current.rho, current.nu);
                    total_dissipation += rate * dt;
                    current = step(&current, dt);
                }
                None => break,
            }
        }
    }

    let final_energy = kinetic_energy(&current.velocity, current.rho);
    let max_vort = max_vorticity(&current.velocity);
    let div_res = max_divergence(&current.velocity);
    let re = reynolds_number(&state.velocity, state.nu);

    NavierStokesVerdict {
        h1_obstruction: total_dissipation,
        initial_energy,
        final_energy,
        energy_dissipated: initial_energy - final_energy,
        max_vorticity: max_vort,
        incompressibility_residual: div_res,
        reynolds_number: re,
        n_steps,
        is_inviscid: state.nu == 0.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const N: usize = 32;
    const TOL: f64 = 1e-6;

    #[test]
    fn test_taylor_green_initial_energy() {
        let state = taylor_green_vortex(N, 0.0);
        let e = kinetic_energy(&state.velocity, state.rho);
        let expected = std::f64::consts::PI * std::f64::consts::PI;
        assert!(
            (e - expected).abs() / expected < 0.05,
            "Taylor-Green energy {e} should be near π² = {expected}"
        );
    }

    #[test]
    fn test_quiescent_zero_energy() {
        let state = quiescent(N);
        let e = kinetic_energy(&state.velocity, state.rho);
        assert!(e.abs() < TOL, "Quiescent energy should be zero, got {e}");
    }

    #[test]
    fn test_quiescent_stays_quiescent() {
        let mut state = quiescent(N);
        state.nu = 0.1;
        let after = step(&state, 0.01);
        let e = kinetic_energy(&after.velocity, after.rho);
        assert!(e.abs() < TOL, "Quiescent should remain at zero energy");
    }

    #[test]
    fn test_euler_conserves_energy() {
        let state = taylor_green_vortex(N, 0.0);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..20).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = euler_step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        let drift = (e1 - e0).abs() / e0;
        assert!(drift < 0.05, "Euler energy drift {drift} exceeds 5%");
    }

    #[test]
    fn test_viscous_dissipates_energy() {
        let state = taylor_green_vortex(N, 0.1);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..40).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        assert!(
            e1 < e0,
            "Viscous flow must dissipate: E_final {e1} >= E_initial {e0}"
        );
    }

    #[test]
    fn test_h1_zero_inviscid() {
        let state = taylor_green_vortex(N, 0.0);
        let h1 = h1_viscous_dissipation(&state, 0.005, 10);
        assert!(h1.abs() < TOL, "H¹ should be 0 for inviscid, got {h1}");
    }

    #[test]
    fn test_h1_positive_viscous() {
        let state = taylor_green_vortex(N, 0.1);
        let h1 = h1_viscous_dissipation(&state, 0.005, 20);
        assert!(h1 > 0.0, "H¹ should be > 0 for viscous, got {h1}");
    }

    #[test]
    fn test_more_viscosity_more_dissipation() {
        let dt = 0.005;
        let steps = 20;
        let s1 = taylor_green_vortex(N, 0.01);
        let s2 = taylor_green_vortex(N, 0.1);
        let h1_low = h1_viscous_dissipation(&s1, dt, steps);
        let h1_high = h1_viscous_dissipation(&s2, dt, steps);
        assert!(
            h1_high > h1_low,
            "H¹(ν=0.1) = {h1_high} should exceed H¹(ν=0.01) = {h1_low}"
        );
    }

    #[test]
    fn test_taylor_green_divergence_free() {
        let state = taylor_green_vortex(N, 0.0);
        let max_div = max_divergence(&state.velocity);
        assert!(
            max_div < 0.1,
            "Taylor-Green should be nearly div-free, got {max_div}"
        );
    }

    #[test]
    fn test_taylor_green_vorticity() {
        let state = taylor_green_vortex(N, 0.0);
        let n = state.velocity.n;
        let dx = state.velocity.dx;
        let mid = n / 4; // x = π/2, y = π/2 => ω = 2
        let x = mid as f64 * dx;
        let y = mid as f64 * dx;
        let expected = 2.0 * x.sin() * y.sin();
        let computed = vorticity(&state.velocity, mid, mid);
        assert!(
            (computed - expected).abs() < 0.5,
            "Vorticity at ({x:.2},{y:.2}): computed {computed:.4} vs expected {expected:.4}"
        );
    }

    #[test]
    fn test_shear_flow_viscous_decay() {
        let state = shear_flow(N, 0.1);
        let e0 = kinetic_energy(&state.velocity, state.rho);
        let mut current = state;
        let dt = 0.005;
        {
            let mut __iter = (0..50).into_iter();
            loop {
                match __iter.next() {
                    Some(_) => {
                        current = step(&current, dt);
                    }
                    None => break,
                }
            }
        }
        let e1 = kinetic_energy(&current.velocity, current.rho);
        assert!(e1 < e0, "Shear flow must decay: {e1} >= {e0}");
    }

    #[test]
    fn test_reynolds_number() {
        let state = taylor_green_vortex(N, 0.1);
        let re = reynolds_number(&state.velocity, state.nu);
        assert!(re > 10.0 && re < 200.0, "Re = {re} out of expected range");
    }

    #[test]
    fn test_reynolds_infinite_inviscid() {
        let state = taylor_green_vortex(N, 0.0);
        let re = reynolds_number(&state.velocity, 0.0);
        assert!(re.is_infinite(), "Re should be infinite for ν=0");
    }

    #[test]
    fn test_enstrophy_nonnegative() {
        let state = taylor_green_vortex(N, 0.0);
        let omega = enstrophy(&state.velocity);
        assert!(omega >= 0.0, "Enstrophy must be ≥ 0, got {omega}");
    }

    #[test]
    fn test_energy_dissipated_matches_h1() {
        let state = taylor_green_vortex(N, 0.05);
        let dt = 0.005;
        let steps = 30;
        let verdict = evaluate_navier_stokes(&state, dt, steps);
        let direct_loss = verdict.initial_energy - verdict.final_energy;
        assert!(verdict.h1_obstruction > 0.0, "H¹ should be positive");
        assert!(direct_loss > 0.0, "Energy loss should be positive");
        let ratio = if direct_loss > verdict.h1_obstruction {
            direct_loss / verdict.h1_obstruction
        } else {
            verdict.h1_obstruction / direct_loss
        };
        assert!(ratio < 10.0, "H¹ / energy loss ratio {ratio} too large");
    }

    #[test]
    fn test_verdict_inviscid_flag() {
        let state = taylor_green_vortex(N, 0.0);
        let verdict = evaluate_navier_stokes(&state, 0.005, 5);
        assert!(verdict.is_inviscid, "Should be flagged inviscid");
    }

    #[test]
    fn test_verdict_viscous_flag() {
        let state = taylor_green_vortex(N, 0.1);
        let verdict = evaluate_navier_stokes(&state, 0.005, 5);
        assert!(!verdict.is_inviscid, "Should NOT be flagged inviscid");
    }

    #[test]
    fn test_double_shear_high_vorticity() {
        let state = double_shear_layer(N, 0.01);
        let max_vort = max_vorticity(&state.velocity);
        assert!(
            max_vort > 1.0,
            "Double shear should have high vorticity, got {max_vort}"
        );
    }

    #[test]
    fn test_dissipation_rate_zero_quiescent() {
        let state = quiescent(N);
        let rate = viscous_dissipation_rate(&state.velocity, 1.0, 0.1);
        assert!(
            rate.abs() < TOL,
            "Dissipation rate for quiescent should be 0, got {rate}"
        );
    }

    #[test]
    fn test_second_law_h1_nonnegative() {
        let dt = 0.005;
        let steps = 10;
        let configs: Vec<FluidState> = vec![
            taylor_green_vortex(16, 0.0),
            taylor_green_vortex(16, 0.01),
            taylor_green_vortex(16, 0.1),
            shear_flow(16, 0.05),
            quiescent(16),
        ];
        {
            let mut __iter = (configs.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((idx, state)) => {
                        let h1 = h1_viscous_dissipation(state, dt, steps);
                        assert!(h1 >= -TOL, "Config {idx}: H¹ = {h1} violates H¹ ≥ 0");
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__navier_stokes.rs
