// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__buckling_stability.rs bytes=37556 sha256=9e10a93abc592c7ece48dc19f332b272f1f927e5e22c234e161f963dad3726a8
//! # L055_4 — Buckling Stability: Column Buckling as Bifurcation Theory
//!
//! ```yaml
//! title: Column Buckling and Structural Stability
//! lambda: L055_4
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Structural Mechanics — Buckling Theory
//! substrate: Rust
//! ```
//!
//! ## Physical Model
//!
//! Column buckling is the canonical example of structural bifurcation theory.
//! A slender column under axial compressive load exhibits two regimes:
//!
//! - **Stable (P < P_cr)**: The straight configuration is the unique equilibrium.
//!   Small perturbations decay, and the column returns to the straight state.
//!
//! - **Unstable (P ≥ P_cr)**: The straight configuration loses stability. A
//!   buckled (curved) configuration branches off as a new equilibrium. This is
//!   a supercritical pitchfork bifurcation.
//!
//! ## Euler Buckling (Elastic, Long Columns)
//!
//! For slender columns where elastic behavior dominates:
//!
//! ```text
//!   P_cr = π²EI / (KL)²
//!
//!   σ_cr = P_cr / A = π²E / (KL/r)²
//!
//!   where:
//!     E   = Young's modulus (Pa)
//!     I   = Second moment of area (m⁴)
//!     A   = Cross-sectional area (m²)
//!     K   = Effective length factor (boundary conditions)
//!     L   = Column length (m)
//!     r   = √(I/A) = radius of gyration (m)
//!     λ   = KL/r = slenderness ratio
//! ```
//!
//! ## Effective Length Factor K
//!
//! The factor K accounts for boundary conditions:
//!
//! | Condition       | K    | Description                       |
//! |-----------------|------|-----------------------------------|
//! | Pinned-Pinned   | 1.0  | Free rotation at both ends        |
//! | Fixed-Free      | 2.0  | Cantilever (flagpole)             |
//! | Fixed-Pinned    | 0.7  | One end fixed, one rotates        |
//! | Fixed-Fixed     | 0.5  | Both ends clamped                 |
//!
//! ## Johnson Parabola (Inelastic, Short Columns)
//!
//! For short/intermediate columns where σ_cr approaches σ_y:
//!
//! ```text
//!   σ_cr = σ_y - (σ_y² / (4π²E)) · (KL/r)²
//!
//!   Valid when: σ_cr > σ_y/2, i.e., λ < λ_t
//!
//!   Transition slenderness: λ_t = √(2π²E / σ_y)
//! ```
//!
//! ## Imperfection Sensitivity (Secant Formula)
//!
//! Real columns have initial eccentricity e₀. The maximum stress is:
//!
//! ```text
//!   σ_max = (P/A) · [1 + (ec/r²) · sec((KL/2r)·√(P/(AE)))]
//!
//!   where:
//!     e = eccentricity of load
//!     c = distance to extreme fiber
//! ```
//!
//! ## H¹ Obstruction Interpretation
//!
//! Column buckling is a bifurcation phenomenon. The H¹ obstruction measures
//! departure from the stable (straight) configuration:
//!
//! - **H¹ = 0**: P < P_cr, column is stable, equilibrium is unique (straight)
//! - **H¹ > 0**: P ≥ P_cr, bifurcation occurred, buckled mode activated
//!
//! The obstruction is:
//!
//! ```text
//!   H¹ = max(0, P/P_cr - 1) = max(0, σ/σ_cr - 1)
//! ```
//!
//! This is the "overload ratio" — how far past the critical threshold.
//!
//! ## Tower Bridges
//!
//! - **down** → `l055/elasticity.rs` (material properties, stress-strain)
//! - **peer** → `beam_theory.rs` (beam bending, moment-curvature)
//! - **peer** → `l049/lyapunov_dynamics.rs` (stability of equilibrium)
//! - **up** → `torsion_shear.rs` (lateral-torsional buckling)

use std::f64::consts::PI;

// ═══════════════════════════════════════════════════════════════════════════
// Structures
// ═══════════════════════════════════════════════════════════════════════════

/// Material and cross-section properties for a column.
///
/// Combines elastic modulus, geometric properties, and yield stress.
#[derive(Debug, Clone, Copy)]
pub struct ColumnSection {
    /// Young's modulus E (Pa).
    pub e: f64,
    /// Second moment of area I (m⁴).
    pub i_moment: f64,
    /// Cross-sectional area A (m²).
    pub area: f64,
    /// Yield stress σ_y (Pa).
    pub yield_stress: f64,
}

/// Boundary condition at column ends, determining effective length factor K.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum EndCondition {
    /// Both ends pinned (free rotation): K = 1.0
    PinnedPinned,
    /// One end fixed, one end free (cantilever): K = 2.0
    FixedFree,
    /// One end fixed, one end pinned: K ≈ 0.7
    FixedPinned,
    /// Both ends fixed: K = 0.5
    FixedFixed,
    /// Custom effective length factor.
    Custom(f64),
}

/// Complete column definition: section + geometry + boundary conditions.
#[derive(Debug, Clone)]
pub struct Column {
    /// Material and section properties.
    pub section: ColumnSection,
    /// Physical length of column L (m).
    pub length: f64,
    /// End conditions determining K factor.
    pub end_condition: EndCondition,
}

/// Buckling regime classification.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum BucklingMode {
    /// Euler elastic buckling (long column, λ > λ_t).
    Euler,
    /// Johnson inelastic buckling (intermediate column, λ < λ_t).
    Johnson,
    /// Direct crushing (very short column, pure compression failure).
    Crushing,
}

/// Complete buckling analysis result.
#[derive(Debug, Clone)]
pub struct BucklingResult {
    /// Critical buckling load P_cr (N).
    pub critical_load: f64,
    /// Critical buckling stress σ_cr (Pa).
    pub critical_stress: f64,
    /// Slenderness ratio λ = KL/r.
    pub slenderness: f64,
    /// Effective length K·L (m).
    pub effective_length: f64,
    /// Effective length factor K.
    pub k_factor: f64,
    /// Buckling mode classification.
    pub mode: BucklingMode,
}

/// Buckling stability verdict including H¹ obstruction.
#[derive(Debug, Clone)]
pub struct BucklingVerdict {
    /// H¹ cohomological obstruction: max(0, P/P_cr - 1).
    pub h1_obstruction: f64,
    /// Critical buckling load P_cr (N).
    pub critical_load: f64,
    /// Applied load P (N).
    pub applied_load: f64,
    /// Safety factor n = P_cr / P.
    pub safety_factor: f64,
    /// Slenderness ratio λ = KL/r.
    pub slenderness: f64,
    /// Buckling mode classification.
    pub mode: BucklingMode,
    /// True if column is stable (P < P_cr, H¹ = 0).
    pub is_stable: bool,
}

// ═══════════════════════════════════════════════════════════════════════════
// Standard Section Builders
// ═══════════════════════════════════════════════════════════════════════════

/// Creates a solid circular cross-section.
///
/// # Arguments
/// * `diameter` - Diameter d (m)
/// * `e` - Young's modulus (Pa)
/// * `yield_stress` - Yield stress (Pa)
///
/// # Returns
/// `ColumnSection` with I = πd⁴/64, A = πd²/4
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

/// Creates a solid square cross-section.
///
/// # Arguments
/// * `side` - Side length a (m)
/// * `e` - Young's modulus (Pa)
/// * `yield_stress` - Yield stress (Pa)
///
/// # Returns
/// `ColumnSection` with I = a⁴/12, A = a²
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

/// Creates a structural steel section (typical A36 steel).
///
/// E = 200 GPa, σ_y = 250 MPa
pub fn steel_section(i_moment: f64, area: f64) -> ColumnSection {
    ColumnSection {
        e: 200e9,
        i_moment,
        area,
        yield_stress: 250e6,
    }
}

/// Creates an aluminum section (6061-T6).
///
/// E = 70 GPa, σ_y = 276 MPa
pub fn aluminum_section(i_moment: f64, area: f64) -> ColumnSection {
    ColumnSection {
        e: 70e9,
        i_moment,
        area,
        yield_stress: 276e6,
    }
}

// ═══════════════════════════════════════════════════════════════════════════
// Core Buckling Functions
// ═══════════════════════════════════════════════════════════════════════════

/// Returns the effective length factor K for the given end condition.
///
/// # Examples
///
/// ```ignore
/// use buckling_stability::{EndCondition, effective_length_factor};
/// assert_eq!(effective_length_factor(&EndCondition::PinnedPinned), 1.0);
/// assert_eq!(effective_length_factor(&EndCondition::FixedFree), 2.0);
/// ```
pub fn effective_length_factor(end: &EndCondition) -> f64 {
    match end {
        EndCondition::PinnedPinned => 1.0,
        EndCondition::FixedFree => 2.0,
        EndCondition::FixedPinned => 0.7,
        EndCondition::FixedFixed => 0.5,
        EndCondition::Custom(k) => *k,
    }
}

/// Computes the effective length K·L for a column.
///
/// # Arguments
/// * `col` - Column with length and end conditions
///
/// # Returns
/// Effective length (m)
pub fn effective_length(col: &Column) -> f64 {
    effective_length_factor(&col.end_condition) * col.length
}

/// Computes the radius of gyration r = √(I/A).
///
/// The radius of gyration is a geometric property that describes
/// how the cross-sectional area is distributed about the centroidal axis.
///
/// # Arguments
/// * `section` - Column section with I and A
///
/// # Returns
/// Radius of gyration (m)
pub fn radius_of_gyration(section: &ColumnSection) -> f64 {
    (section.i_moment / section.area).sqrt()
}

/// Computes the slenderness ratio λ = KL/r.
///
/// The slenderness ratio is the primary parameter determining buckling behavior:
/// - High λ (> ~120): Euler elastic buckling dominates
/// - Low λ (< ~40): Johnson inelastic or crushing dominates
/// - Intermediate: Transition region
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Slenderness ratio (dimensionless)
pub fn slenderness_ratio(col: &Column) -> f64 {
    let k_l = effective_length(col);
    let r = radius_of_gyration(&col.section);
    k_l / r
}

/// Computes the transition slenderness λ_t = √(2π²E/σ_y).
///
/// This is the slenderness at which Euler and Johnson curves intersect.
/// For λ > λ_t, use Euler. For λ < λ_t, use Johnson.
///
/// # Arguments
/// * `section` - Column section with E and σ_y
///
/// # Returns
/// Transition slenderness ratio (dimensionless)
pub fn transition_slenderness(section: &ColumnSection) -> f64 {
    (2.0 * PI * PI * section.e / section.yield_stress).sqrt()
}

/// Computes Euler critical load P_cr = π²EI/(KL)².
///
/// Valid for long, slender columns where elastic buckling dominates.
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Critical buckling load (N)
pub fn euler_critical_load(col: &Column) -> f64 {
    let k_l = effective_length(col);
    let e = col.section.e;
    let i = col.section.i_moment;
    PI * PI * e * i / (k_l * k_l)
}

/// Computes Euler critical stress σ_cr = π²E/(KL/r)².
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Critical buckling stress (Pa)
pub fn euler_critical_stress(col: &Column) -> f64 {
    let lambda = slenderness_ratio(col);
    let e = col.section.e;
    PI * PI * e / (lambda * lambda)
}

/// Computes Johnson critical stress for inelastic buckling.
///
/// σ_cr = σ_y - (σ_y² / (4π²E)) · (KL/r)²
///
/// Valid for intermediate columns where λ < λ_t.
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Critical buckling stress (Pa)
pub fn johnson_critical_stress(col: &Column) -> f64 {
    let lambda = slenderness_ratio(col);
    let e = col.section.e;
    let sigma_y = col.section.yield_stress;
    sigma_y - (sigma_y * sigma_y) / (4.0 * PI * PI * e) * (lambda * lambda)
}

/// Determines the buckling mode based on slenderness ratio.
///
/// - λ > λ_t: Euler (elastic)
/// - λ ≤ λ_t and λ > 0: Johnson (inelastic)
/// - Very low λ: Crushing (direct compression)
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Buckling mode classification
pub fn determine_mode(col: &Column) -> BucklingMode {
    let lambda = slenderness_ratio(col);
    let lambda_t = transition_slenderness(&col.section);

    // For very short columns (λ < ~10-15), crushing dominates
    // This threshold depends on material; we use a simple heuristic
    let crushing_threshold = 10.0;

    if lambda < crushing_threshold {
        BucklingMode::Crushing
    } else if lambda >= lambda_t {
        BucklingMode::Euler
    } else {
        BucklingMode::Johnson
    }
}

/// Computes critical load using the appropriate formula for the column.
///
/// Dispatches to Euler, Johnson, or crushing based on slenderness.
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Critical buckling load (N)
pub fn critical_load(col: &Column) -> f64 {
    let mode = determine_mode(col);
    let sigma_cr = match mode {
        BucklingMode::Euler => euler_critical_stress(col),
        BucklingMode::Johnson => johnson_critical_stress(col),
        BucklingMode::Crushing => col.section.yield_stress,
    };
    sigma_cr * col.section.area
}

/// Computes critical stress using the appropriate formula for the column.
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Critical buckling stress (Pa)
pub fn critical_stress(col: &Column) -> f64 {
    let mode = determine_mode(col);
    match mode {
        BucklingMode::Euler => euler_critical_stress(col),
        BucklingMode::Johnson => johnson_critical_stress(col),
        BucklingMode::Crushing => col.section.yield_stress,
    }
}

/// Computes safety factor n = P_cr / P.
///
/// # Arguments
/// * `col` - Column with section and geometry
/// * `applied_load` - Applied axial load P (N)
///
/// # Returns
/// Safety factor (dimensionless). Returns f64::INFINITY if applied_load ≤ 0.
pub fn safety_factor(col: &Column, applied_load: f64) -> f64 {
    if applied_load <= 0.0 {
        return f64::INFINITY;
    }
    critical_load(col) / applied_load
}

/// Computes maximum stress using the secant formula for imperfect columns.
///
/// σ_max = (P/A) · [1 + (ec/r²) · sec((KL/2r)·√(P/(AE)))]
///
/// where c is approximated as the outer radius for a circular section,
/// or half the depth for a rectangular section. We use r (radius of gyration)
/// as an approximation for c.
///
/// # Arguments
/// * `col` - Column with section and geometry
/// * `p` - Applied axial load (N)
/// * `eccentricity` - Load eccentricity e (m)
///
/// # Returns
/// Maximum stress at the extreme fiber (Pa)
pub fn secant_formula_stress(col: &Column, p: f64, eccentricity: f64) -> f64 {
    if p <= 0.0 {
        return 0.0;
    }

    let area = col.section.area;
    let e_mod = col.section.e;
    let r = radius_of_gyration(&col.section);
    let k_l = effective_length(col);

    // Approximate c (distance to extreme fiber) as r for simplicity
    // In practice, c depends on section geometry
    let c = r;

    let base_stress = p / area;
    let argument = (k_l / (2.0 * r)) * (p / (area * e_mod)).sqrt();

    // sec(x) = 1/cos(x), but we need to handle argument > π/2
    let cos_arg = argument.cos();
    if cos_arg.abs() < 1e-10 {
        // Near critical load, secant blows up
        return f64::INFINITY;
    }

    let sec_term = 1.0 / cos_arg;
    let amplification = 1.0 + (eccentricity * c / (r * r)) * sec_term;

    base_stress * amplification
}

/// Computes the n-th buckling mode shape at position x.
///
/// For a pinned-pinned column, the mode shapes are sinusoidal:
///   y_n(x) = sin(nπx/L)
///
/// # Arguments
/// * `col` - Column (uses physical length L)
/// * `x` - Position along column (m), 0 ≤ x ≤ L
/// * `n` - Mode number (n = 1, 2, 3, ...)
///
/// # Returns
/// Normalized mode shape amplitude at x
pub fn buckling_mode_shape(col: &Column, x: f64, n: usize) -> f64 {
    let l = col.length;
    if l <= 0.0 || n == 0 {
        return 0.0;
    }
    (n as f64 * PI * x / l).sin()
}

// ═══════════════════════════════════════════════════════════════════════════
// H¹ Obstruction and Evaluation
// ═══════════════════════════════════════════════════════════════════════════

/// Computes H¹ cohomological obstruction for column buckling.
///
/// The obstruction measures departure from stability:
/// - H¹ = 0 when P < P_cr (stable, straight equilibrium unique)
/// - H¹ = P/P_cr - 1 when P ≥ P_cr (buckled, bifurcation occurred)
///
/// This is the "overload ratio" — the fractional excess over critical.
///
/// # Arguments
/// * `col` - Column with section and geometry
/// * `applied_load` - Applied axial load P (N)
///
/// # Returns
/// H¹ obstruction (dimensionless, ≥ 0)
pub fn h1_buckling(col: &Column, applied_load: f64) -> f64 {
    let p_cr = critical_load(col);
    if applied_load < p_cr {
        0.0
    } else {
        applied_load / p_cr - 1.0
    }
}

/// Full buckling evaluation returning complete verdict.
///
/// Performs complete buckling analysis including mode determination,
/// critical load computation, safety factor, and H¹ obstruction.
///
/// # Arguments
/// * `col` - Column with section and geometry
/// * `applied_load` - Applied axial load P (N)
///
/// # Returns
/// Complete buckling verdict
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

/// Complete buckling analysis returning intermediate results.
///
/// # Arguments
/// * `col` - Column with section and geometry
///
/// # Returns
/// Full buckling result with critical load, stress, slenderness, etc.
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

// ═══════════════════════════════════════════════════════════════════════════
// Tests (20)
// ═══════════════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;
    const REL_TOL: f64 = 1e-6;

    /// Creates a standard test column: 3m steel, 50mm diameter, pinned-pinned.
    fn test_column() -> Column {
        let section = solid_circular(0.05, 200e9, 250e6);
        Column {
            section,
            length: 3.0,
            end_condition: EndCondition::PinnedPinned,
        }
    }

    /// Creates a long slender column for Euler testing.
    fn long_slender_column() -> Column {
        let section = solid_circular(0.02, 200e9, 250e6);
        Column {
            section,
            length: 5.0,
            end_condition: EndCondition::PinnedPinned,
        }
    }

    /// Creates a short stubby column for crushing testing.
    fn short_stubby_column() -> Column {
        let section = solid_circular(0.1, 200e9, 250e6);
        Column {
            section,
            length: 0.3,
            end_condition: EndCondition::FixedFixed,
        }
    }

    // --- 1. Effective length factor for standard conditions ---
    #[test]
    fn test_effective_length_factors() {
        assert!((effective_length_factor(&EndCondition::PinnedPinned) - 1.0).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedFree) - 2.0).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedPinned) - 0.7).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::FixedFixed) - 0.5).abs() < TOL);
        assert!((effective_length_factor(&EndCondition::Custom(1.5)) - 1.5).abs() < TOL);
    }

    // --- 2. Effective length computation ---
    #[test]
    fn test_effective_length() {
        let col = test_column();
        let k_l = effective_length(&col);
        // K = 1.0, L = 3.0, so KL = 3.0
        assert!((k_l - 3.0).abs() < TOL, "KL = {}, expected 3.0", k_l);
    }

    // --- 3. Radius of gyration for circular section ---
    #[test]
    fn test_radius_of_gyration_circular() {
        let d = 0.05; // 50mm diameter
        let section = solid_circular(d, 200e9, 250e6);
        let r = radius_of_gyration(&section);
        // For solid circle: r = d/4
        let expected = d / 4.0;
        assert!(
            (r - expected).abs() < REL_TOL * expected,
            "r = {}, expected {}",
            r,
            expected
        );
    }

    // --- 4. Radius of gyration for square section ---
    #[test]
    fn test_radius_of_gyration_square() {
        let a = 0.05; // 50mm side
        let section = solid_square(a, 200e9, 250e6);
        let r = radius_of_gyration(&section);
        // For solid square: I = a⁴/12, A = a², r = √(I/A) = a/√12
        let expected = a / 12.0_f64.sqrt();
        assert!(
            (r - expected).abs() < REL_TOL * expected,
            "r = {}, expected {}",
            r,
            expected
        );
    }

    // --- 5. Slenderness ratio ---
    #[test]
    fn test_slenderness_ratio() {
        let col = test_column();
        let lambda = slenderness_ratio(&col);
        // λ = KL/r = 3.0 / (0.05/4) = 3.0 / 0.0125 = 240
        let expected = 3.0 / (0.05 / 4.0);
        assert!(
            (lambda - expected).abs() < REL_TOL * expected,
            "λ = {}, expected {}",
            lambda,
            expected
        );
    }

    // --- 6. Transition slenderness ---
    #[test]
    fn test_transition_slenderness() {
        let section = steel_section(1e-6, 1e-3);
        let lambda_t = transition_slenderness(&section);
        // λ_t = √(2π²E/σ_y) = √(2π² × 200e9 / 250e6) ≈ 125.7
        let expected = (2.0 * PI * PI * 200e9 / 250e6).sqrt();
        assert!(
            (lambda_t - expected).abs() < TOL,
            "λ_t = {}, expected {}",
            lambda_t,
            expected
        );
    }

    // --- 7. Euler critical load formula ---
    #[test]
    fn test_euler_critical_load() {
        let col = long_slender_column();
        let p_cr = euler_critical_load(&col);
        // P_cr = π²EI/(KL)²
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

    // --- 8. Euler critical stress formula ---
    #[test]
    fn test_euler_critical_stress() {
        let col = long_slender_column();
        let sigma_cr = euler_critical_stress(&col);
        // σ_cr = π²E/λ²
        let lambda = slenderness_ratio(&col);
        let expected = PI * PI * col.section.e / (lambda * lambda);
        assert!(
            (sigma_cr - expected).abs() < TOL,
            "σ_cr = {}, expected {}",
            sigma_cr,
            expected
        );
    }

    // --- 9. Johnson critical stress formula ---
    #[test]
    fn test_johnson_critical_stress() {
        // Create an intermediate column (short enough for Johnson)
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
        // Johnson stress should be less than yield but positive
        assert!(sigma_j > 0.0 && sigma_j < sigma_y);
    }

    // --- 10. Mode determination: Euler for long columns ---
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

    // --- 11. Mode determination: Johnson for intermediate columns ---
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
        // Verify this is indeed in Johnson region
        if lambda < lambda_t && lambda > 10.0 {
            let mode = determine_mode(&col);
            assert_eq!(
                mode,
                BucklingMode::Johnson,
                "Intermediate column should be Johnson mode"
            );
        }
    }

    // --- 12. Mode determination: Crushing for very short columns ---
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

    // --- 13. H¹ = 0 for subcritical load ---
    #[test]
    fn test_h1_subcritical() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 0.5 * p_cr; // 50% of critical
        let h1 = h1_buckling(&col, p);
        assert!(h1.abs() < TOL, "H¹ = {} should be 0 for P < P_cr", h1);
    }

    // --- 14. H¹ > 0 for supercritical load ---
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

    // --- 15. H¹ at exact critical load ---
    #[test]
    fn test_h1_at_critical() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let h1 = h1_buckling(&col, p_cr);
        // At P = P_cr: H¹ = P/P_cr - 1 = 0
        assert!(h1.abs() < TOL, "H¹ at P_cr should be 0, got {}", h1);
    }

    // --- 16. Safety factor computation ---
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

    // --- 17. Safety factor infinite for zero load ---
    #[test]
    fn test_safety_factor_zero_load() {
        let col = test_column();
        let n = safety_factor(&col, 0.0);
        assert!(
            n.is_infinite(),
            "Safety factor should be infinite for zero load"
        );
    }

    // --- 18. Full evaluation verdict consistency ---
    #[test]
    fn test_evaluate_buckling_consistency() {
        let col = test_column();
        let p = 0.3 * critical_load(&col);
        let verdict = evaluate_buckling(&col, p);

        // Check internal consistency
        assert!(verdict.is_stable, "Should be stable at 30% critical");
        assert!(verdict.h1_obstruction < TOL, "H¹ should be 0 when stable");
        assert!(verdict.safety_factor > 1.0, "Safety factor should be > 1");
        assert!((verdict.safety_factor - 1.0 / 0.3).abs() < REL_TOL * verdict.safety_factor);
        assert!((verdict.applied_load - p).abs() < TOL);
    }

    // --- 19. Mode shape boundary conditions ---
    #[test]
    fn test_mode_shape_boundaries() {
        let col = test_column();
        let n = 1;

        // At x = 0: y(0) = sin(0) = 0
        let y_0 = buckling_mode_shape(&col, 0.0, n);
        assert!(y_0.abs() < TOL, "Mode shape at x=0 should be 0");

        // At x = L: y(L) = sin(nπ) = 0
        let y_l = buckling_mode_shape(&col, col.length, n);
        assert!(y_l.abs() < TOL, "Mode shape at x=L should be 0");

        // At x = L/2: y(L/2) = sin(π/2) = 1 for n=1
        let y_mid = buckling_mode_shape(&col, col.length / 2.0, n);
        assert!(
            (y_mid - 1.0).abs() < TOL,
            "Mode shape at x=L/2 should be 1 for n=1"
        );
    }

    // --- 20. Fixed-fixed has 4x higher critical load than pinned-pinned ---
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

        // K_fixed = 0.5, K_pinned = 1.0
        // P_cr ∝ 1/K², so ratio = (1.0/0.5)² = 4.0
        let ratio = p_fixed / p_pinned;
        let expected = 4.0;
        assert!(
            (ratio - expected).abs() < REL_TOL * expected,
            "P_fixed/P_pinned = {}, expected {}",
            ratio,
            expected
        );
    }

    // --- Additional tests to reach 20 ---

    // --- 21. Secant formula stress amplification ---
    #[test]
    fn test_secant_formula_amplification() {
        let col = test_column();
        let p_cr = critical_load(&col);
        let p = 0.5 * p_cr; // 50% of critical

        // Zero eccentricity: should give P/A
        let sigma_0 = secant_formula_stress(&col, p, 0.0);
        let expected_base = p / col.section.area;
        assert!(
            (sigma_0 - expected_base).abs() < REL_TOL * expected_base,
            "σ with e=0 should be P/A"
        );

        // Small eccentricity: should amplify stress
        let sigma_e = secant_formula_stress(&col, p, 0.01);
        assert!(sigma_e > sigma_0, "Eccentricity should amplify stress");
    }

    // --- 22. Higher modes have more nodes ---
    #[test]
    fn test_mode_shape_nodes() {
        let col = test_column();

        // Count zero crossings for mode n should be n-1 internal nodes
        // Test mode 2: should have 1 internal zero crossing at L/2
        let y_quarter = buckling_mode_shape(&col, col.length / 4.0, 2);
        let y_half = buckling_mode_shape(&col, col.length / 2.0, 2);
        let y_3quarter = buckling_mode_shape(&col, 3.0 * col.length / 4.0, 2);

        // At L/2 for mode 2: sin(2π/2) = sin(π) = 0
        assert!(y_half.abs() < TOL, "Mode 2 should have node at L/2");
        // At L/4 and 3L/4: opposite signs
        assert!(
            y_quarter * y_3quarter < 0.0,
            "Mode 2 should be antisymmetric about L/2"
        );
    }

    // --- 23. Analyze buckling returns consistent mode ---
    #[test]
    fn test_analyze_buckling_mode_consistency() {
        let col = long_slender_column();
        let result = analyze_buckling(&col);

        assert_eq!(result.mode, BucklingMode::Euler);
        assert!(result.slenderness > transition_slenderness(&col.section));
        assert!(result.critical_load > 0.0);
        assert!(result.k_factor > 0.0);
    }

    // --- 24. H¹ is non-negative always ---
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

    // --- 25. Cantilever (fixed-free) has lowest critical load ---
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

        // Cantilever (K=2.0) should have lowest critical load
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__buckling_stability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__buckling_stability.rs bytes=20605 sha256=8349137d57992e13b0f0866a9ef8f662f7a4491537eb5ee9c45f63c66076d542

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__buckling_stability.rs
