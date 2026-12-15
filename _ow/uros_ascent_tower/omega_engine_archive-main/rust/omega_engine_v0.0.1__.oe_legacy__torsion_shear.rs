
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub enum ShaftSection {
    Solid { radius: f64 },
    Hollow { r_outer: f64, r_inner: f64 },
    Rectangular { b: f64, t: f64 },
}

impl ShaftSection {
    pub fn solid(radius: f64) -> Self {
        assert!(radius > 0.0, "Radius must be positive");
        ShaftSection::Solid { radius }
    }

    pub fn hollow(r_outer: f64, r_inner: f64) -> Self {
        assert!(
            r_outer > r_inner && r_inner >= 0.0,
            "Invalid hollow dimensions"
        );
        ShaftSection::Hollow { r_outer, r_inner }
    }

    pub fn rectangular(b: f64, t: f64) -> Self {
        assert!(b > 0.0 && t > 0.0, "Dimensions must be positive");
        if b >= t {
            ShaftSection::Rectangular { b, t }
        } else {
            ShaftSection::Rectangular { b: t, t: b }
        }
    }

    pub fn is_circular(&self) -> bool {
        matches!(
            self,
            ShaftSection::Solid { .. } | ShaftSection::Hollow { .. }
        )
    }

    pub fn max_radius(&self) -> f64 {
        match self {
            ShaftSection::Solid { radius } => *radius,
            ShaftSection::Hollow { r_outer, .. } => *r_outer,
            ShaftSection::Rectangular { b, t } => (*b * *b + *t * *t).sqrt() / 2.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct MaterialShear {
    pub e: f64,
    pub poisson: f64,
}

impl MaterialShear {
    pub fn new(e: f64, poisson: f64) -> Self {
        assert!(e > 0.0, "Young's modulus must be positive");
        assert!(
            poisson > -1.0 && poisson < 0.5,
            "Poisson ratio out of bounds"
        );
        Self { e, poisson }
    }

    pub fn steel() -> Self {
        Self {
            e: 200e9,
            poisson: 0.3,
        }
    }

    pub fn aluminum() -> Self {
        Self {
            e: 70e9,
            poisson: 0.33,
        }
    }

    pub fn titanium() -> Self {
        Self {
            e: 110e9,
            poisson: 0.34,
        }
    }

    pub fn shear_modulus(&self) -> f64 {
        self.e / (2.0 * (1.0 + self.poisson))
    }
}

pub fn shear_modulus(mat: &MaterialShear) -> f64 {
    mat.shear_modulus()
}

pub fn polar_moment_solid(r: f64) -> f64 {
    PI * r.powi(4) / 2.0
}

pub fn polar_moment_hollow(r_out: f64, r_in: f64) -> f64 {
    PI * (r_out.powi(4) - r_in.powi(4)) / 2.0
}

pub fn polar_moment(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { radius } => polar_moment_solid(*radius),
        ShaftSection::Hollow { r_outer, r_inner } => polar_moment_hollow(*r_outer, *r_inner),
        ShaftSection::Rectangular { b, t } => {
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            beta * (*b) * (*t).powi(3)
        }
    }
}

pub fn torsion_stress_circular(torque: f64, r: f64, j: f64) -> f64 {
    if j < 1e-30 {
        return f64::INFINITY;
    }
    torque * r / j
}

pub fn angle_of_twist(torque: f64, length: f64, g: f64, j: f64) -> f64 {
    if g * j < 1e-30 {
        return f64::INFINITY;
    }
    torque * length / (g * j)
}

pub fn rect_torsion_coeffs(b: f64, t: f64) -> (f64, f64) {
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    let ratio = b / t;

    let table: [(f64, f64, f64); 9] = [
        (1.0, 0.208, 0.141),
        (1.5, 0.231, 0.196),
        (2.0, 0.246, 0.229),
        (3.0, 0.267, 0.263),
        (4.0, 0.282, 0.281),
        (6.0, 0.299, 0.299),
        (8.0, 0.307, 0.307),
        (10.0, 0.313, 0.313),
        (100.0, 0.333, 0.333), // asymptotic
    ];

    let mut i = 0;
    {
        let mut __iter = (0..table.len() - 1).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    if table[idx + 1].0 > ratio {
                        i = idx;
                        break;
                    }
                    i = idx;
                }
                None => break,
            }
        }
    }

    let (r0, a0, b0) = table[i];
    let (r1, a1, b1) = table[(i + 1).min(table.len() - 1)];

    if (r1 - r0).abs() < 1e-10 {
        return (a0, b0);
    }

    let frac = (ratio - r0) / (r1 - r0);
    let frac = frac.clamp(0.0, 1.0);

    let alpha = a0 + frac * (a1 - a0);
    let beta = b0 + frac * (b1 - b0);

    (alpha, beta)
}

pub fn torsion_stress_rect(torque: f64, b: f64, t: f64) -> f64 {
    let (alpha, _) = rect_torsion_coeffs(b, t);
    let (b, t) = if b >= t { (b, t) } else { (t, b) };
    torque / (alpha * b * t * t)
}

#[derive(Debug, Clone)]
pub struct TorsionResult {
    pub max_shear_stress: f64,
    pub angle_of_twist: f64,
    pub polar_moment: f64,
    pub shear_modulus: f64,
}

pub fn solve_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionResult {
    let g = mat.shear_modulus();
    let j = polar_moment(section);

    let (max_stress, twist) = match section {
        ShaftSection::Solid { radius } => {
            let tau = torsion_stress_circular(torque, *radius, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Hollow { r_outer, .. } => {
            let tau = torsion_stress_circular(torque, *r_outer, j);
            let phi = angle_of_twist(torque, length, g, j);
            (tau, phi)
        }
        ShaftSection::Rectangular { b, t } => {
            let tau = torsion_stress_rect(torque, *b, *t);
            let (_, beta) = rect_torsion_coeffs(*b, *t);
            let (b_dim, t_dim) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let phi = torque * length / (beta * b_dim * t_dim.powi(3) * g);
            (tau, phi)
        }
    };

    TorsionResult {
        max_shear_stress: max_stress,
        angle_of_twist: twist,
        polar_moment: j,
        shear_modulus: g,
    }
}

#[derive(Debug, Clone, Copy)]
pub struct MohrState {
    pub sigma_x: f64,
    pub sigma_y: f64,
    pub tau_xy: f64,
}

impl MohrState {
    pub fn new(sigma_x: f64, sigma_y: f64, tau_xy: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy,
        }
    }

    pub fn uniaxial(sigma: f64) -> Self {
        Self {
            sigma_x: sigma,
            sigma_y: 0.0,
            tau_xy: 0.0,
        }
    }

    pub fn pure_shear(tau: f64) -> Self {
        Self {
            sigma_x: 0.0,
            sigma_y: 0.0,
            tau_xy: tau,
        }
    }

    pub fn biaxial(sigma_x: f64, sigma_y: f64) -> Self {
        Self {
            sigma_x,
            sigma_y,
            tau_xy: 0.0,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct PrincipalStresses {
    pub sigma_1: f64,
    pub sigma_2: f64,
    pub tau_max: f64,
    pub theta_p: f64,
}

pub fn mohr_circle(state: &MohrState) -> PrincipalStresses {
    let sigma_avg = (state.sigma_x + state.sigma_y) / 2.0;
    let delta_sigma = state.sigma_x - state.sigma_y;
    let r = ((delta_sigma / 2.0).powi(2) + state.tau_xy.powi(2)).sqrt();

    let sigma_1 = sigma_avg + r;
    let sigma_2 = sigma_avg - r;
    let tau_max = r;

    let theta_p = 0.5 * state.tau_xy.atan2(delta_sigma / 2.0);

    PrincipalStresses {
        sigma_1,
        sigma_2,
        tau_max,
        theta_p,
    }
}

pub fn von_mises_combined(sigma: f64, tau: f64) -> f64 {
    (sigma * sigma + 3.0 * tau * tau).sqrt()
}

pub fn tresca(sigma: f64, tau: f64) -> f64 {
    ((sigma / 2.0).powi(2) + tau.powi(2)).sqrt()
}

#[derive(Debug, Clone)]
pub struct CombinedResult {
    pub von_mises: f64,
    pub tresca: f64,
    pub max_principal: f64,
    pub is_yielded: bool,
}

pub fn combined_bending_torsion(
    sigma_bending: f64,
    tau_torsion: f64,
    yield_stress: f64,
) -> CombinedResult {
    let vm = von_mises_combined(sigma_bending, tau_torsion);
    let tr = tresca(sigma_bending, tau_torsion);

    let state = MohrState::new(sigma_bending, 0.0, tau_torsion);
    let principal = mohr_circle(&state);

    CombinedResult {
        von_mises: vm,
        tresca: tr,
        max_principal: principal.sigma_1,
        is_yielded: vm > yield_stress,
    }
}

pub fn bredt_batho(torque: f64, enclosed_area: f64, thickness: f64) -> f64 {
    if enclosed_area * thickness < 1e-30 {
        return f64::INFINITY;
    }
    torque / (2.0 * enclosed_area * thickness)
}

pub fn h1_warping(section: &ShaftSection) -> f64 {
    match section {
        ShaftSection::Solid { .. } => 0.0,  // Circular: no warping
        ShaftSection::Hollow { .. } => 0.0, // Circular: no warping
        ShaftSection::Rectangular { b, t } => {
            let (b, t) = if *b >= *t { (*b, *t) } else { (*t, *b) };
            let ratio = b / t;
            (ratio - 1.0) / (ratio + 1.0)
        }
    }
}

#[derive(Debug, Clone)]
pub struct TorsionVerdict {
    pub h1_obstruction: f64,
    pub max_shear: f64,
    pub angle_of_twist: f64,
    pub warping_defect: f64,
    pub is_circular: bool,
}

pub fn evaluate_torsion(
    section: &ShaftSection,
    mat: &MaterialShear,
    torque: f64,
    length: f64,
) -> TorsionVerdict {
    let result = solve_torsion(section, mat, torque, length);
    let h1 = h1_warping(section);
    let is_circ = section.is_circular();

    let warping = h1 * result.max_shear_stress / mat.shear_modulus();

    TorsionVerdict {
        h1_obstruction: h1,
        max_shear: result.max_shear_stress,
        angle_of_twist: result.angle_of_twist,
        warping_defect: warping,
        is_circular: is_circ,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const TOL_REL: f64 = 1e-6;

    fn steel() -> MaterialShear {
        MaterialShear::steel()
    }

    #[test]
    fn test_solid_shaft_shear_stress() {
        let r = 0.05; // 50 mm radius
        let t = 1000.0; // 1 kN-m torque
        let j = polar_moment_solid(r);
        let tau = torsion_stress_circular(t, r, j);

        let expected = 2.0 * t / (PI * r.powi(3));
        assert!(
            (tau - expected).abs() / expected < TOL_REL,
            "Solid shaft tau = {tau}, expected {expected}"
        );
    }

    #[test]
    fn test_hollow_shaft_polar_moment() {
        let r_out = 0.05;
        let r_in = 0.04;
        let j = polar_moment_hollow(r_out, r_in);
        let expected = PI * (r_out.powi(4) - r_in.powi(4)) / 2.0;
        assert!(
            (j - expected).abs() < TOL,
            "Hollow J = {j}, expected {expected}"
        );
    }

    #[test]
    fn test_angle_of_twist() {
        let mat = steel();
        let g = mat.shear_modulus();
        let r = 0.025; // 25 mm
        let length = 1.0; // 1 m
        let torque = 500.0; // 500 N-m
        let j = polar_moment_solid(r);

        let phi = angle_of_twist(torque, length, g, j);
        let expected = torque * length / (g * j);
        assert!(
            (phi - expected).abs() < TOL,
            "Angle of twist = {phi}, expected {expected}"
        );
    }

    #[test]
    fn test_mohr_uniaxial() {
        let state = MohrState::uniaxial(100.0);
        let principal = mohr_circle(&state);

        assert!(
            (principal.sigma_1 - 100.0).abs() < TOL,
            "sigma_1 should equal sigma_x for uniaxial"
        );
        assert!(
            principal.sigma_2.abs() < TOL,
            "sigma_2 should be 0 for uniaxial"
        );
        assert!(
            (principal.tau_max - 50.0).abs() < TOL,
            "tau_max = sigma/2 for uniaxial"
        );
    }

    #[test]
    fn test_mohr_pure_shear() {
        let tau = 60.0;
        let state = MohrState::pure_shear(tau);
        let principal = mohr_circle(&state);

        assert!(
            (principal.sigma_1 - tau).abs() < TOL,
            "sigma_1 = tau for pure shear"
        );
        assert!(
            (principal.sigma_2 + tau).abs() < TOL,
            "sigma_2 = -tau for pure shear"
        );
        assert!(
            (principal.tau_max - tau).abs() < TOL,
            "tau_max = tau for pure shear"
        );
    }

    #[test]
    fn test_von_mises_combined() {
        let sigma = 100.0;
        let tau = 50.0;
        let vm = von_mises_combined(sigma, tau);
        let expected = (sigma * sigma + 3.0 * tau * tau).sqrt();
        assert!(
            (vm - expected).abs() < TOL,
            "Von Mises = {vm}, expected {expected}"
        );
    }

    #[test]
    fn test_tresca_le_von_mises() {
        let test_cases = [
            (100.0, 0.0),
            (100.0, 50.0),
            (0.0, 50.0),
            (200.0, 100.0),
            (50.0, 75.0),
        ];

        {
            let mut __iter = test_cases.iter();
            loop {
                match __iter.next() {
                    Some(&(sigma, tau)) => {
                        let vm = von_mises_combined(sigma, tau);
                        let tr = tresca(sigma, tau);
                        assert!(
                            tr <= vm + TOL,
                            "Tresca {tr} should be <= Von Mises {vm} for ({sigma}, {tau})"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_bredt_batho() {
        let r_mean = 0.05;
        let t_wall = 0.002; // 2 mm wall
        let area = PI * r_mean * r_mean;
        let torque = 1000.0;

        let tau = bredt_batho(torque, area, t_wall);
        let expected = torque / (2.0 * area * t_wall);
        assert!(
            (tau - expected).abs() < TOL,
            "Bredt-Batho tau = {tau}, expected {expected}"
        );
    }

    #[test]
    fn test_rect_torsion_coeffs_square() {
        let (alpha, beta) = rect_torsion_coeffs(0.01, 0.01);
        assert!(
            (alpha - 0.208).abs() < 0.01,
            "Square alpha = {alpha}, expected ~0.208"
        );
        assert!(
            (beta - 0.141).abs() < 0.01,
            "Square beta = {beta}, expected ~0.141"
        );
    }

    #[test]
    fn test_h1_zero_circular() {
        let solid = ShaftSection::solid(0.05);
        let hollow = ShaftSection::hollow(0.05, 0.04);

        assert!(
            h1_warping(&solid).abs() < TOL,
            "Solid circular should have H^1 = 0"
        );
        assert!(
            h1_warping(&hollow).abs() < TOL,
            "Hollow circular should have H^1 = 0"
        );
    }

    #[test]
    fn test_h1_positive_rectangular() {
        let rect = ShaftSection::rectangular(0.1, 0.02); // 5:1 ratio
        let h1 = h1_warping(&rect);

        assert!(h1 > 0.0, "Rectangular should have H^1 > 0");
        assert!(
            (h1 - 0.6667).abs() < 0.01,
            "H^1 for 5:1 rect should be ~0.667, got {h1}"
        );
    }

    #[test]
    fn test_h1_square_zero() {
        let square = ShaftSection::rectangular(0.05, 0.05);
        let h1 = h1_warping(&square);
        assert!(
            h1.abs() < TOL,
            "Square section should have H^1 = 0, got {h1}"
        );
    }

    #[test]
    fn test_shear_modulus() {
        let mat = MaterialShear::new(200e9, 0.3);
        let g = shear_modulus(&mat);
        let expected = 200e9 / (2.0 * 1.3);
        assert!(
            (g - expected).abs() / expected < TOL_REL,
            "G = {g}, expected {expected}"
        );
    }

    #[test]
    fn test_solve_torsion_solid() {
        let mat = steel();
        let section = ShaftSection::solid(0.025);
        let result = solve_torsion(&section, &mat, 1000.0, 1.0);

        assert!(
            result.max_shear_stress > 0.0,
            "Shear stress must be positive"
        );
        assert!(result.angle_of_twist > 0.0, "Twist angle must be positive");
        assert!(result.polar_moment > 0.0, "Polar moment must be positive");
    }

    #[test]
    fn test_verdict_is_circular() {
        let mat = steel();
        let solid = ShaftSection::solid(0.03);
        let rect = ShaftSection::rectangular(0.06, 0.02);

        let v_solid = evaluate_torsion(&solid, &mat, 500.0, 0.5);
        let v_rect = evaluate_torsion(&rect, &mat, 500.0, 0.5);

        assert!(v_solid.is_circular, "Solid should be circular");
        assert!(!v_rect.is_circular, "Rectangular should not be circular");
    }

    #[test]
    fn test_combined_yields() {
        let yield_stress = 250e6; // 250 MPa
        let sigma = 200e6;
        let tau = 100e6;

        let result = combined_bending_torsion(sigma, tau, yield_stress);
        let expected_vm = (sigma * sigma + 3.0 * tau * tau).sqrt();

        assert!(
            (result.von_mises - expected_vm).abs() < 1.0,
            "Von Mises = {}, expected {expected_vm}",
            result.von_mises
        );
        assert!(result.is_yielded, "Should yield: VM > yield stress");
    }

    #[test]
    fn test_hollow_shaft_efficiency() {
        let r_solid = 0.03;
        let r_out = 0.04;
        let r_in = 0.03; // Same outer area approx

        let j_solid = polar_moment_solid(r_solid);
        let j_hollow = polar_moment_hollow(r_out, r_in);

        assert!(
            j_hollow > j_solid * 0.5,
            "Hollow J = {j_hollow}, Solid J = {j_solid}"
        );
    }

    #[test]
    fn test_rect_vs_circular_stress() {
        let mat = steel();
        let torque = 500.0;
        let length = 0.5;

        let r = 0.02;
        let b = 0.04;
        let t = 0.025; // area ~ pi*r^2

        let circular = ShaftSection::solid(r);
        let rect = ShaftSection::rectangular(b, t);

        let v_circ = evaluate_torsion(&circular, &mat, torque, length);
        let v_rect = evaluate_torsion(&rect, &mat, torque, length);

        assert!(
            v_circ.max_shear.is_finite(),
            "Circular stress should be finite"
        );
        assert!(
            v_rect.max_shear.is_finite(),
            "Rectangular stress should be finite"
        );
    }

    #[test]
    fn test_mohr_general() {
        let state = MohrState::new(80.0, 40.0, 30.0);
        let principal = mohr_circle(&state);

        let expected_avg = 60.0;
        let expected_r = (20.0_f64.powi(2) + 30.0_f64.powi(2)).sqrt();

        assert!(
            (principal.sigma_1 - (expected_avg + expected_r)).abs() < 0.1,
            "sigma_1 = {}, expected {}",
            principal.sigma_1,
            expected_avg + expected_r
        );
        assert!(
            (principal.tau_max - expected_r).abs() < 0.1,
            "tau_max = {}, expected {}",
            principal.tau_max,
            expected_r
        );
    }

    #[test]
    fn test_h1_thin_strip_limit() {
        let thin = ShaftSection::rectangular(1.0, 0.001); // 1000:1 ratio
        let h1 = h1_warping(&thin);

        assert!(h1 > 0.99, "Thin strip H^1 should approach 1, got {h1}");
    }
}
