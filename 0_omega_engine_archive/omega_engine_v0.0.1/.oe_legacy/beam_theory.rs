
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct BeamSection {
    pub e: f64,
    pub i_moment: f64,
    pub area: f64,
    pub kappa_ga: Option<f64>,
    pub y_max: f64,
}

impl BeamSection {
    pub fn flexural_rigidity(&self) -> f64 {
        self.e * self.i_moment
    }

    pub fn has_shear_data(&self) -> bool {
        self.kappa_ga.is_some()
    }
}

pub fn rect_section(b: f64, h: f64, e: f64) -> BeamSection {
    let i = b * h * h * h / 12.0;
    let a = b * h;
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 5.0 / 6.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: h / 2.0,
    }
}

pub fn circle_section(r: f64, e: f64) -> BeamSection {
    let i = PI * r * r * r * r / 4.0;
    let a = PI * r * r;
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 9.0 / 10.0;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r,
    }
}

pub fn hollow_circle_section(r_outer: f64, r_inner: f64, e: f64) -> BeamSection {
    assert!(r_outer > r_inner && r_inner >= 0.0);
    let ro4 = r_outer * r_outer * r_outer * r_outer;
    let ri4 = r_inner * r_inner * r_inner * r_inner;
    let i = PI * (ro4 - ri4) / 4.0;
    let a = PI * (r_outer * r_outer - r_inner * r_inner);
    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = 0.5;
    BeamSection {
        e,
        i_moment: i,
        area: a,
        kappa_ga: Some(kappa * g * a),
        y_max: r_outer,
    }
}

pub fn i_beam_section(flange_w: f64, flange_t: f64, web_h: f64, web_t: f64, e: f64) -> BeamSection {
    let h_total = web_h + 2.0 * flange_t;

    let a_flange = flange_w * flange_t;
    let a_web = web_t * web_h;
    let a_total = 2.0 * a_flange + a_web;

    let d_flange = (web_h + flange_t) / 2.0; // distance from neutral axis to flange centroid
    let i_flange_self = flange_w * flange_t * flange_t * flange_t / 12.0;
    let i_flange = i_flange_self + a_flange * d_flange * d_flange;

    let i_web = web_t * web_h * web_h * web_h / 12.0;

    let i_total = 2.0 * i_flange + i_web;

    let nu = 0.3;
    let g = e / (2.0 * (1.0 + nu));
    let kappa = a_web / a_total;

    BeamSection {
        e,
        i_moment: i_total,
        area: a_total,
        kappa_ga: Some(kappa * g * a_web), // shear mainly in web
        y_max: h_total / 2.0,
    }
}

#[derive(Debug, Clone)]
pub enum BeamLoad {
    Uniform(f64),
    PointCenter(f64),
    PointAt { p: f64, a: f64 },
    Moment(f64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupportType {
    SimplySupported,
    Cantilever,
    FixedFixed,
    Propped,
}

#[derive(Debug, Clone)]
pub struct BeamProblem {
    pub section: BeamSection,
    pub length: f64,
    pub load: BeamLoad,
    pub support: SupportType,
}

#[derive(Debug, Clone)]
pub struct BeamResult {
    pub max_deflection: f64,
    pub max_moment: f64,
    pub max_shear: f64,
    pub max_slope: f64,
    pub reactions: (f64, f64),
}

#[derive(Debug, Clone)]
pub struct BeamVerdict {
    pub h1_obstruction: f64,
    pub max_deflection: f64,
    pub max_stress: f64,
    pub deflection_span_ratio: f64,
    pub is_euler_bernoulli_valid: bool,
    pub timoshenko_correction: f64,
}

pub fn simply_supported_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = 5.0 * q * l4 / (384.0 * ei);
    let m_max = q * l2 / 8.0;
    let v_max = q * l / 2.0;
    let theta_max = q * l3 / (24.0 * ei);
    let r = q * l / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

pub fn simply_supported_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (48.0 * ei);
    let m_max = p * l / 4.0;
    let v_max = p / 2.0;
    let theta_max = p * l2 / (16.0 * ei);
    let r = p / 2.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (r, r),
    }
}

pub fn cantilever_point(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;

    let w_max = p * l3 / (3.0 * ei);
    let m_max = p * l;
    let v_max = p;
    let theta_max = p * l2 / (2.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p, 0.0), // reaction only at fixed end
    }
}

pub fn cantilever_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (8.0 * ei);
    let m_max = q * l2 / 2.0;
    let v_max = q * l;
    let theta_max = q * l3 / (6.0 * ei);

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l, 0.0),
    }
}

pub fn max_bending_stress(m: f64, section: &BeamSection, y_max: f64) -> f64 {
    m * y_max / section.i_moment
}

pub fn section_modulus(section: &BeamSection) -> f64 {
    section.i_moment / section.y_max
}

pub fn deflection_simply_supported_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    (q * x / (24.0 * ei)) * (l3 - 2.0 * l * x2 + x3)
}

pub fn deflection_cantilever_point(section: &BeamSection, l: f64, p: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let x2 = x * x;
    let x3 = x2 * x;
    (p / (6.0 * ei)) * (3.0 * l * x2 - x3)
}

pub fn deflection_cantilever_uniform(section: &BeamSection, l: f64, q: f64, x: f64) -> f64 {
    if x < 0.0 || x > l {
        return 0.0;
    }
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let x2 = x * x;
    let x3 = x2 * x;
    let x4 = x3 * x;
    (q / (24.0 * ei)) * (6.0 * l2 * x2 - 4.0 * l * x3 + x4)
}

pub fn deflection_at(beam: &BeamProblem, x: f64) -> f64 {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            deflection_simply_supported_uniform(&beam.section, beam.length, *q, x)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            deflection_cantilever_point(&beam.section, beam.length, *p, x)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            deflection_cantilever_uniform(&beam.section, beam.length, *q, x)
        }
        _ => {
            let result = evaluate_beam_result(beam);
            let center = beam.length / 2.0;
            let dist_from_max = (x - center).abs();
            let normalized = 1.0 - (dist_from_max / center).powi(2);
            result.max_deflection * normalized.max(0.0)
        }
    }
}

pub fn timoshenko_correction(section: &BeamSection, l: f64) -> f64 {
    match section.kappa_ga {
        Some(kga) if kga > 0.0 => {
            let ei = section.flexural_rigidity();
            12.0 * ei / (kga * l * l)
        }
        _ => 0.0, // No shear data: assume pure Euler-Bernoulli
    }
}

pub fn h1_beam(section: &BeamSection, l: f64) -> f64 {
    timoshenko_correction(section, l)
}

pub fn is_euler_bernoulli_valid(section: &BeamSection, l: f64) -> bool {
    let h_approx = 2.0 * section.y_max;
    let slenderness = l / h_approx;
    slenderness > 10.0
}

fn evaluate_beam_result(beam: &BeamProblem) -> BeamResult {
    match (&beam.load, beam.support) {
        (BeamLoad::Uniform(q), SupportType::SimplySupported) => {
            simply_supported_uniform(&beam.section, beam.length, *q)
        }
        (BeamLoad::PointCenter(p), SupportType::SimplySupported) => {
            simply_supported_point_center(&beam.section, beam.length, *p)
        }
        (BeamLoad::PointCenter(p), SupportType::Cantilever) => {
            cantilever_point(&beam.section, beam.length, *p)
        }
        (BeamLoad::Uniform(q), SupportType::Cantilever) => {
            cantilever_uniform(&beam.section, beam.length, *q)
        }
        _ => {
            BeamResult {
                max_deflection: 0.0,
                max_moment: 0.0,
                max_shear: 0.0,
                max_slope: 0.0,
                reactions: (0.0, 0.0),
            }
        }
    }
}

pub fn evaluate_beam(problem: &BeamProblem) -> BeamVerdict {
    let result = evaluate_beam_result(problem);
    let l = problem.length;

    let sigma_max = max_bending_stress(result.max_moment, &problem.section, problem.section.y_max);

    let tim_corr = timoshenko_correction(&problem.section, l);

    let h1 = h1_beam(&problem.section, l);

    let delta_l = result.max_deflection / l;

    let eb_valid = is_euler_bernoulli_valid(&problem.section, l);

    BeamVerdict {
        h1_obstruction: h1,
        max_deflection: result.max_deflection,
        max_stress: sigma_max,
        deflection_span_ratio: delta_l,
        is_euler_bernoulli_valid: eb_valid,
        timoshenko_correction: tim_corr,
    }
}

pub fn fixed_fixed_uniform(section: &BeamSection, l: f64, q: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l2 = l * l;
    let l3 = l2 * l;
    let l4 = l3 * l;

    let w_max = q * l4 / (384.0 * ei);
    let m_max_support = q * l2 / 12.0; // magnitude at supports
    let m_max_center = q * l2 / 24.0; // magnitude at center
    let m_max = m_max_support.max(m_max_center);
    let v_max = q * l / 2.0;
    let theta_max = 0.0; // zero slope at fixed ends

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (q * l / 2.0, q * l / 2.0),
    }
}

pub fn fixed_fixed_point_center(section: &BeamSection, l: f64, p: f64) -> BeamResult {
    let ei = section.flexural_rigidity();
    let l3 = l * l * l;

    let w_max = p * l3 / (192.0 * ei);
    let m_max = p * l / 8.0;
    let v_max = p / 2.0;
    let theta_max = 0.0;

    BeamResult {
        max_deflection: w_max,
        max_moment: m_max,
        max_shear: v_max,
        max_slope: theta_max,
        reactions: (p / 2.0, p / 2.0),
    }
}

pub const E_STEEL: f64 = 200e9;

pub const E_ALUMINUM: f64 = 70e9;

pub const E_TIMBER: f64 = 12e9;

pub const E_CONCRETE: f64 = 30e9;

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const REL_TOL: f64 = 0.01; // 1% relative tolerance for physics comparisons

    fn steel_rect() -> BeamSection {
        rect_section(0.1, 0.2, E_STEEL) // 100mm x 200mm steel
    }

    #[test]
    fn test_rect_section_moment() {
        let b = 0.1;
        let h = 0.2;
        let section = rect_section(b, h, E_STEEL);
        let expected_i = b * h * h * h / 12.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_circle_section_moment() {
        let r = 0.05;
        let section = circle_section(r, E_STEEL);
        let expected_i = PI * r * r * r * r / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() < TOL,
            "I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_hollow_circle_section() {
        let ro = 0.1;
        let ri = 0.08;
        let section = hollow_circle_section(ro, ri, E_STEEL);
        let expected_i = PI * (ro.powi(4) - ri.powi(4)) / 4.0;
        assert!(
            (section.i_moment - expected_i).abs() / expected_i < REL_TOL,
            "Hollow I = {}, expected {}",
            section.i_moment,
            expected_i
        );
    }

    #[test]
    fn test_i_beam_section() {
        let section = i_beam_section(0.15, 0.01, 0.18, 0.01, E_STEEL);
        assert!(section.i_moment > 0.0, "I-beam I must be positive");
        assert!(section.area > 0.0, "I-beam area must be positive");
    }

    #[test]
    fn test_ss_uniform_deflection() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0; // 10 kN/m
        let result = simply_supported_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = 5.0 * q * l.powi(4) / (384.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_ss_uniform_moment() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let result = simply_supported_uniform(&section, l, q);

        let expected = q * l * l / 8.0;
        assert!(
            (result.max_moment - expected).abs() / expected < REL_TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    #[test]
    fn test_cantilever_point_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected = p * l.powi(3) / (3.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_cantilever_point_moment() {
        let section = steel_rect();
        let l = 3.0;
        let p = 5000.0;
        let result = cantilever_point(&section, l, p);

        let expected = p * l;
        assert!(
            (result.max_moment - expected).abs() < TOL,
            "M_max = {}, expected {}",
            result.max_moment,
            expected
        );
    }

    #[test]
    fn test_cantilever_uniform_deflection() {
        let section = steel_rect();
        let l = 3.0;
        let q = 5000.0;
        let result = cantilever_uniform(&section, l, q);

        let ei = section.flexural_rigidity();
        let expected = q * l.powi(4) / (8.0 * ei);
        assert!(
            (result.max_deflection - expected).abs() / expected < REL_TOL,
            "w_max = {}, expected {}",
            result.max_deflection,
            expected
        );
    }

    #[test]
    fn test_ss_point_center() {
        let section = steel_rect();
        let l = 4.0;
        let p = 10000.0;
        let result = simply_supported_point_center(&section, l, p);

        let ei = section.flexural_rigidity();
        let expected_w = p * l.powi(3) / (48.0 * ei);
        let expected_m = p * l / 4.0;

        assert!((result.max_deflection - expected_w).abs() / expected_w < REL_TOL);
        assert!((result.max_moment - expected_m).abs() / expected_m < REL_TOL);
    }

    #[test]
    fn test_reactions_equilibrium() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;
        let total_load = q * l;
        let result = simply_supported_uniform(&section, l, q);

        let reaction_sum = result.reactions.0 + result.reactions.1;
        assert!(
            (reaction_sum - total_load).abs() / total_load < REL_TOL,
            "Sum of reactions = {}, total load = {}",
            reaction_sum,
            total_load
        );
    }

    #[test]
    fn test_bending_stress() {
        let section = steel_rect();
        let m = 50000.0; // 50 kN*m
        let sigma = max_bending_stress(m, &section, section.y_max);

        let expected = m * section.y_max / section.i_moment;
        assert!((sigma - expected).abs() < TOL);
    }

    #[test]
    fn test_deflection_along_span() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        let w_0 = deflection_simply_supported_uniform(&section, l, q, 0.0);
        assert!(w_0.abs() < TOL, "w(0) should be 0");

        let w_l = deflection_simply_supported_uniform(&section, l, q, l);
        assert!(w_l.abs() < TOL, "w(L) should be 0");

        let w_mid = deflection_simply_supported_uniform(&section, l, q, l / 2.0);
        let result = simply_supported_uniform(&section, l, q);
        assert!((w_mid - result.max_deflection).abs() / result.max_deflection < REL_TOL);
    }

    #[test]
    fn test_timoshenko_slender() {
        let section = rect_section(0.05, 0.1, E_STEEL); // h = 0.1m
        let l = 2.0; // L/h = 20 (slender)
        let corr = timoshenko_correction(&section, l);

        assert!(
            corr < 0.1,
            "Timoshenko correction = {} should be small for L/h=20",
            corr
        );
    }

    #[test]
    fn test_timoshenko_deep() {
        let section = rect_section(0.1, 0.5, E_STEEL); // h = 0.5m
        let l = 1.0; // L/h = 2 (deep)
        let corr = timoshenko_correction(&section, l);

        assert!(
            corr > 0.1,
            "Timoshenko correction = {} should be large for L/h=2",
            corr
        );
    }

    #[test]
    fn test_h1_equals_timoshenko() {
        let section = steel_rect();
        let l = 3.0;
        let h1 = h1_beam(&section, l);
        let tim = timoshenko_correction(&section, l);

        assert!((h1 - tim).abs() < TOL, "H1 = {}, Timoshenko = {}", h1, tim);
    }

    #[test]
    fn test_eb_validity() {
        let section_slender = rect_section(0.05, 0.1, E_STEEL);
        assert!(is_euler_bernoulli_valid(&section_slender, 2.0)); // L/h = 20

        let section_deep = rect_section(0.1, 0.5, E_STEEL);
        assert!(!is_euler_bernoulli_valid(&section_deep, 1.0)); // L/h = 2
    }

    #[test]
    fn test_evaluate_beam() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(10000.0),
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        assert!(verdict.max_deflection > 0.0);
        assert!(verdict.max_stress > 0.0);
        assert!(verdict.deflection_span_ratio < 1.0);
        assert!(verdict.h1_obstruction >= 0.0);
    }

    #[test]
    fn test_fixed_stiffer() {
        let section = steel_rect();
        let l = 5.0;
        let q = 10000.0;

        let ss = simply_supported_uniform(&section, l, q);
        let ff = fixed_fixed_uniform(&section, l, q);

        assert!(
            ff.max_deflection < ss.max_deflection,
            "Fixed w = {}, SS w = {}",
            ff.max_deflection,
            ss.max_deflection
        );
    }

    #[test]
    fn test_deflection_span_ratio() {
        let problem = BeamProblem {
            section: steel_rect(),
            length: 5.0,
            load: BeamLoad::Uniform(5000.0), // moderate load
            support: SupportType::SimplySupported,
        };

        let verdict = evaluate_beam(&problem);

        assert!(
            verdict.deflection_span_ratio < 0.01,
            "Deflection ratio = {} should be small",
            verdict.deflection_span_ratio
        );
    }
}
