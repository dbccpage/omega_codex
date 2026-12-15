
use std::f64::consts::PI;

#[derive(Debug, Clone, Copy)]
pub struct ColumnSection {
    pub e: f64,
    pub i_moment: f64,
    pub area: f64,
    pub yield_stress: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum EndCondition {
    PinnedPinned,
    FixedFree,
    FixedPinned,
    FixedFixed,
    Custom(f64),
}

#[derive(Debug, Clone)]
pub struct Column {
    pub section: ColumnSection,
    pub length: f64,
    pub end_condition: EndCondition,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum BucklingMode {
    Euler,
    Johnson,
    Crushing,
}

#[derive(Debug, Clone)]
pub struct BucklingResult {
    pub critical_load: f64,
    pub critical_stress: f64,
    pub slenderness: f64,
    pub effective_length: f64,
    pub k_factor: f64,
    pub mode: BucklingMode,
}

#[derive(Debug, Clone)]
pub struct BucklingVerdict {
    pub h1_obstruction: f64,
    pub critical_load: f64,
    pub applied_load: f64,
    pub safety_factor: f64,
    pub slenderness: f64,
    pub mode: BucklingMode,
    pub is_stable: bool,
}

pub fn solid_circular(diameter: f64, e: f64, yield_stress: f64) -> ColumnSection {
    let r = diameter / 2.0;
    let area = PI * r * r;
    let i_moment = PI * r.powi(4) / 4.0;
    ColumnSection {
        e,
        i_moment,
        area,
        yield_stress,
    }
}

pub fn solid_square(side: f64, e: f64, yield_stress: f64) -> ColumnSection {
    let area = side * side;
    let i_moment = side.powi(4) / 12.0;
    ColumnSection {
        e,
        i_moment,
        area,
        yield_stress,
    }
}

pub fn steel_section(i_moment: f64, area: f64) -> ColumnSection {
    ColumnSection {
        e: 200e9,
        i_moment,
        area,
        yield_stress: 250e6,
    }
}

pub fn aluminum_section(i_moment: f64, area: f64) -> ColumnSection {
    ColumnSection {
        e: 70e9,
        i_moment,
        area,
        yield_stress: 276e6,
    }
}

pub fn effective_length_factor(end: &EndCondition) -> f64 {
    match end {
        EndCondition::PinnedPinned => 1.0,
        EndCondition::FixedFree => 2.0,
        EndCondition::FixedPinned => 0.7,
        EndCondition::FixedFixed => 0.5,
        EndCondition::Custom(k) => *k,
    }
}

pub fn effective_length(col: &Column) -> f64 {
    effective_length_factor(&col.end_condition) * col.length
}

pub fn radius_of_gyration(section: &ColumnSection) -> f64 {
    (section.i_moment / section.area).sqrt()
}

pub fn slenderness_ratio(col: &Column) -> f64 {
    let k_l = effective_length(col);
    let r = radius_of_gyration(&col.section);
    k_l / r
}

pub fn transition_slenderness(section: &ColumnSection) -> f64 {
    (2.0 * PI * PI * section.e / section.yield_stress).sqrt()
}

pub fn euler_critical_load(col: &Column) -> f64 {
    let k_l = effective_length(col);
    let e = col.section.e;
    let i = col.section.i_moment;
    PI * PI * e * i / (k_l * k_l)
}

pub fn euler_critical_stress(col: &Column) -> f64 {
    let lambda = slenderness_ratio(col);
    let e = col.section.e;
    PI * PI * e / (lambda * lambda)
}

pub fn johnson_critical_stress(col: &Column) -> f64 {
    let lambda = slenderness_ratio(col);
    let e = col.section.e;
    let sigma_y = col.section.yield_stress;
    sigma_y - (sigma_y * sigma_y) / (4.0 * PI * PI * e) * (lambda * lambda)
}

pub fn determine_mode(col: &Column) -> BucklingMode {
    let lambda = slenderness_ratio(col);
    let lambda_t = transition_slenderness(&col.section);

    let crushing_threshold = 10.0;

    if lambda < crushing_threshold {
        BucklingMode::Crushing
    } else if lambda >= lambda_t {
        BucklingMode::Euler
    } else {
        BucklingMode::Johnson
    }
}

pub fn critical_load(col: &Column) -> f64 {
    let mode = determine_mode(col);
    let sigma_cr = match mode {
        BucklingMode::Euler => euler_critical_stress(col),
        BucklingMode::Johnson => johnson_critical_stress(col),
        BucklingMode::Crushing => col.section.yield_stress,
    };
    sigma_cr * col.section.area
}

pub fn critical_stress(col: &Column) -> f64 {
    let mode = determine_mode(col);
    match mode {
        BucklingMode::Euler => euler_critical_stress(col),
        BucklingMode::Johnson => johnson_critical_stress(col),
        BucklingMode::Crushing => col.section.yield_stress,
    }
}

pub fn safety_factor(col: &Column, applied_load: f64) -> f64 {
    if applied_load <= 0.0 {
        return f64::INFINITY;
    }
    critical_load(col) / applied_load
}

pub fn secant_formula_stress(col: &Column, p: f64, eccentricity: f64) -> f64 {
    if p <= 0.0 {
        return 0.0;
    }

    let area = col.section.area;
    let e_mod = col.section.e;
    let r = radius_of_gyration(&col.section);
    let k_l = effective_length(col);

    let c = r;

    let base_stress = p / area;
    let argument = (k_l / (2.0 * r)) * (p / (area * e_mod)).sqrt();

    let cos_arg = argument.cos();
    if cos_arg.abs() < 1e-10 {
        return f64::INFINITY;
    }

    let sec_term = 1.0 / cos_arg;
    let amplification = 1.0 + (eccentricity * c / (r * r)) * sec_term;

    base_stress * amplification
}

pub fn buckling_mode_shape(col: &Column, x: f64, n: usize) -> f64 {
    let l = col.length;
    if l <= 0.0 || n == 0 {
        return 0.0;
    }
    (n as f64 * PI * x / l).sin()
}

pub fn h1_buckling(col: &Column, applied_load: f64) -> f64 {
    let p_cr = critical_load(col);
    if applied_load < p_cr {
        0.0
    } else {
        applied_load / p_cr - 1.0
    }
}

pub fn evaluate_buckling(col: &Column, applied_load: f64) -> BucklingVerdict {
    let p_cr = critical_load(col);
    let mode = determine_mode(col);
    let lambda = slenderness_ratio(col);
    let h1 = h1_buckling(col, applied_load);
    let n = if applied_load > 0.0 {
        p_cr / applied_load
    } else {
        f64::INFINITY
    };

    BucklingVerdict {
        h1_obstruction: h1,
        critical_load: p_cr,
        applied_load,
        safety_factor: n,
        slenderness: lambda,
        mode,
        is_stable: applied_load < p_cr,
    }
}

pub fn analyze_buckling(col: &Column) -> BucklingResult {
    let k = effective_length_factor(&col.end_condition);
    let k_l = k * col.length;
    let lambda = slenderness_ratio(col);
    let mode = determine_mode(col);
    let sigma_cr = critical_stress(col);
    let p_cr = sigma_cr * col.section.area;

    BucklingResult {
        critical_load: p_cr,
        critical_stress: sigma_cr,
        slenderness: lambda,
        effective_length: k_l,
        k_factor: k,
        mode,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const REL_TOL: f64 = 1e-6;

    fn test_column() -> Column {
        let section = solid_circular(0.05, 200e9, 250e6);
        Column {
            section,
            length: 3.0,
            end_condition: EndCondition::PinnedPinned,
        }
    }

    fn long_slender_column() -> Column {
        let section = solid_circular(0.02, 200e9, 250e6);
        Column {
            section,
            length: 5.0,
            end_condition: EndCondition::PinnedPinned,
        }
    }

    fn short_stubby_column() -> Column {
        let section = solid_circular(0.1, 200e9, 250e6);
        Column {
            section,
            length: 0.3,
            end_condition: EndCondition::FixedFixed,
        }
    }

    #[test]
    fn test_effective_length_factors() {
        assert!((effective_length_factor(&EndCondition::PinnedPinned) - 1.0).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedFree) - 2.0).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedPinned) - 0.7).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedFixed) - 0.5).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::Custom(1.5)) - 1.5).abs() < TOL);
    }

    #[test]
    fn test_effective_length() {
        let col = test_column();
        let k_l = effective_length(&col);
        assert!((k_l - 3.0).abs() < TOL, "KL = {}, expected 3.0", k_l);
    }

    #[test]
    fn test_radius_of_gyration_circular() {
        let d = 0.05; // 50mm diameter
        let section = solid_circular(d, 200e9, 250e6);
        let r = radius_of_gyration(&section);
        let expected = d / 4.0;
        assert!(
            (r - expected).abs() < REL_TOL * expected,
            "r = {}, expected {}",
            r,
            expected
        );
    }

    #[test]
    fn test_radius_of_gyration_square() {
        let a = 0.05; // 50mm side
        let section = solid_square(a, 200e9, 250e6);
        let r = radius_of_gyration(&section);
        let expected = a / 12.0_f64.sqrt();
        assert!(
            (r - expected).abs() < REL_TOL * expected,
            "r = {}, expected {}",
            r,
            expected
        );
    }

    #[test]
    fn test_slenderness_ratio() {
        let col = test_column();
        let lambda = slenderness_ratio(&col);
        let expected = 3.0 / (0.05 / 4.0);
        assert!(
            (lambda - expected).abs() < REL_TOL * expected,
            "λ = {}, expected {}",
            lambda,
            expected
        );
    }

    #[test]
    fn test_transition_slenderness() {
        let section = steel_section(1e-6, 1e-3);
        let lambda_t = transition_slenderness(&section);
        let expected = (2.0 * PI * PI * 200e9 / 250e6).sqrt();
        assert!(
            (lambda_t - expected).abs() < TOL,
            "λ_t = {}, expected {}",
            lambda_t,
            expected
        );
    }

    #[test]
    fn test_euler_critical_load() {
        let col = long_slender_column();
        let p_cr = euler_critical_load(&col);
        let k_l = effective_length(&col);
        let expected = PI * PI * col.section.e * col.section.i_moment / (k_l * k_l);
        assert!(
            (p_cr - expected).abs() < TOL,
            "P_cr = {}, expected {}",
            p_cr,
            expected
        );
        assert!(p_cr > 0.0, "Critical load must be positive");
    }

    #[test]
    fn test_euler_critical_stress() {
        let col = long_slender_column();
        let sigma_cr = euler_critical_stress(&col);
        let lambda = slenderness_ratio(&col);
        let expected = PI * PI * col.section.e / (lambda * lambda);
        assert!(
            (sigma_cr - expected).abs() < TOL,
            "σ_cr = {}, expected {}",
            sigma_cr,
            expected
        );
    }

    #[test]
    fn test_johnson_critical_stress() {
        let section = solid_circular(0.05, 200e9, 250e6);
        let col = Column {
            section,
            length: 0.5, // Short
            end_condition: EndCondition::PinnedPinned,
        };
        let sigma_j = johnson_critical_stress(&col);
        let lambda = slenderness_ratio(&col);
        let e = section.e;
        let sigma_y = section.yield_stress;
        let expected = sigma_y - (sigma_y * sigma_y) / (4.0 * PI * PI * e) * (lambda * lambda);
        assert!(
            (sigma_j - expected).abs() < TOL,
            "σ_Johnson = {}, expected {}",
            sigma_j,
            expected
        );
        assert!(sigma_j > 0.0 && sigma_j < sigma_y);
    }

    #[test]
    fn test_mode_euler() {
        let col = long_slender_column();
        let mode = determine_mode(&col);
        assert_eq!(
            mode,
            BucklingMode::Euler,
            "Long column should be Euler mode"
        );
    }

    #[test]
    fn test_mode_johnson() {
        let section = solid_circular(0.05, 200e9, 250e6);
        let col = Column {
            section,
            length: 0.8, // Intermediate
            end_condition: EndCondition::PinnedPinned,
        };
        let lambda = slenderness_ratio(&col);
        let lambda_t = transition_slenderness(&section);
        if lambda < lambda_t && lambda > 10.0 {
            let mode = determine_mode(&col);
            assert_eq!(
                mode,
                BucklingMode::Johnson,
                "Intermediate column should be Johnson mode"
            );
        }
    }

    #[test]
    fn test_mode_crushing() {
        let col = short_stubby_column();
        let mode = determine_mode(&col);
        assert_eq!(
            mode,
            BucklingMode::Crushing,
            "Very short column should be Crushing mode"
        );
    }

    #[test]
    fn test_h1_subcritical() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 0.5 * p_cr; // 50% of critical
        let h1 = h1_buckling(&col, p);
        assert!(h1.abs() < TOL, "H¹ = {} should be 0 for P < P_cr", h1);
    }

    #[test]
    fn test_h1_supercritical() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 1.5 * p_cr; // 150% of critical
        let h1 = h1_buckling(&col, p);
        let expected = 0.5; // P/P_cr - 1 = 1.5 - 1 = 0.5
        assert!(
            (h1 - expected).abs() < TOL,
            "H¹ = {}, expected {}",
            h1,
            expected
        );
        assert!(h1 > 0.0, "H¹ should be > 0 for P > P_cr");
    }

    #[test]
    fn test_h1_at_critical() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let h1 = h1_buckling(&col, p_cr);
        assert!(h1.abs() < TOL, "H¹ at P_cr should be 0, got {}", h1);
    }

    #[test]
    fn test_safety_factor() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 0.25 * p_cr; // 25% of critical
        let n = safety_factor(&col, p);
        let expected = 4.0; // P_cr / P = 1 / 0.25 = 4
        assert!(
            (n - expected).abs() < REL_TOL * expected,
            "n = {}, expected {}",
            n,
            expected
        );
    }

    #[test]
    fn test_safety_factor_zero_load() {
        let col = test_column();
        let n = safety_factor(&col, 0.0);
        assert!(
            n.is_infinite(),
            "Safety factor should be infinite for zero load"
        );
    }

    #[test]
    fn test_evaluate_buckling_consistency() {
        let col = test_column();
        let p = 0.3 * critical_load(&col);
        let verdict = evaluate_buckling(&col, p);

        assert!(verdict.is_stable, "Should be stable at 30% critical");
        assert!(verdict.h1_obstruction < TOL, "H¹ should be 0 when stable");
        assert!(verdict.safety_factor > 1.0, "Safety factor should be > 1");
        assert!((verdict.safety_factor - 1.0 / 0.3).abs() < REL_TOL * verdict.safety_factor);
        assert!((verdict.applied_load - p).abs() < TOL);
    }

    #[test]
    fn test_mode_shape_boundaries() {
        let col = test_column();
        let n = 1;

        let y_0 = buckling_mode_shape(&col, 0.0, n);
        assert!(y_0.abs() < TOL, "Mode shape at x=0 should be 0");

        let y_l = buckling_mode_shape(&col, col.length, n);
        assert!(y_l.abs() < TOL, "Mode shape at x=L should be 0");

        let y_mid = buckling_mode_shape(&col, col.length / 2.0, n);
        assert!(
            (y_mid - 1.0).abs() < TOL,
            "Mode shape at x=L/2 should be 1 for n=1"
        );
    }

    #[test]
    fn test_fixed_vs_pinned_critical_load() {
        let section = solid_circular(0.05, 200e9, 250e6);

        let col_pinned = Column {
            section,
            length: 3.0,
            end_condition: EndCondition::PinnedPinned,
        };

        let col_fixed = Column {
            section,
            length: 3.0,
            end_condition: EndCondition::FixedFixed,
        };

        let p_pinned = euler_critical_load(&col_pinned);
        let p_fixed = euler_critical_load(&col_fixed);

        let ratio = p_fixed / p_pinned;
        let expected = 4.0;
        assert!(
            (ratio - expected).abs() < REL_TOL * expected,
            "P_fixed/P_pinned = {}, expected {}",
            ratio,
            expected
        );
    }

    #[test]
    fn test_secant_formula_amplification() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 0.5 * p_cr; // 50% of critical

        let sigma_0 = secant_formula_stress(&col, p, 0.0);
        let expected_base = p / col.section.area;
        assert!(
            (sigma_0 - expected_base).abs() < REL_TOL * expected_base,
            "σ with e=0 should be P/A"
        );

        let sigma_e = secant_formula_stress(&col, p, 0.01);
        assert!(sigma_e > sigma_0, "Eccentricity should amplify stress");
    }

    #[test]
    fn test_mode_shape_nodes() {
        let col = test_column();

        let y_quarter = buckling_mode_shape(&col, col.length / 4.0, 2);
        let y_half = buckling_mode_shape(&col, col.length / 2.0, 2);
        let y_3quarter = buckling_mode_shape(&col, 3.0 * col.length / 4.0, 2);

        assert!(y_half.abs() < TOL, "Mode 2 should have node at L/2");
        assert!(
            y_quarter * y_3quarter < 0.0,
            "Mode 2 should be antisymmetric about L/2"
        );
    }

    #[test]
    fn test_analyze_buckling_mode_consistency() {
        let col = long_slender_column();
        let result = analyze_buckling(&col);

        assert_eq!(result.mode, BucklingMode::Euler);
        assert!(result.slenderness > transition_slenderness(&col.section));
        assert!(result.critical_load > 0.0);
        assert!(result.k_factor > 0.0);
    }

    #[test]
    fn test_h1_nonnegative() {
        let col = test_column();
        let p_cr = critical_load(&col);

        let test_loads = [0.0, 0.1 * p_cr, 0.5 * p_cr, p_cr, 1.5 * p_cr, 10.0 * p_cr];

        {
            let mut __iter = (test_loads.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        let h1 = h1_buckling(&col, *p);
                        assert!(h1 >= -TOL, "H¹ = {} should be >= 0 for P = {}", h1, p);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_cantilever_weakest() {
        let section = solid_circular(0.05, 200e9, 250e6);

        let conditions = [
            EndCondition::PinnedPinned,
            EndCondition::FixedFree,
            EndCondition::FixedPinned,
            EndCondition::FixedFixed,
        ];

        let mut p_cantilever = 0.0;

        {
            let mut __iter = (conditions.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(cond) => {
                        let col = Column {
                            section,
                            length: 3.0,
                            end_condition: *cond,
                        };
                        let p = euler_critical_load(&col);

                        if *cond == EndCondition::FixedFree {
                            p_cantilever = p;
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (conditions.iter()).into_iter();
            loop {
                match __iter.next() {
                    Some(cond) => {
                        if *cond != EndCondition::FixedFree {
                            let col = Column {
                                section,
                                length: 3.0,
                                end_condition: *cond,
                            };
                            let p = euler_critical_load(&col);
                            assert!(
                                p > p_cantilever,
                                "Cantilever P_cr ({}) should be lowest, but {:?} has P_cr = {}",
                                p_cantilever,
                                cond,
                                p
                            );
                        }
                    }
                    None => break,
                }
            }
        }
    }
}
