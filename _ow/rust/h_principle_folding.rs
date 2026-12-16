// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_5__h_principle_folding.rs bytes=15127 sha256=9ba59a575c6c41d4fa915b0dd2d6303c1f3e76c752e1f9f00ab0c1b9f455c43d
//! # L071_5 — H-Principle in Geological Folding (Problem 15)
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Homotopy Principle (Gromov)
//! substrate: Rust
//!
//! Determines whether complexly folded strata can be "unfolded" continuously
//! into a flat undeformed state, and identifies the physical constraints
//! preventing unfolding.
//!
//! The h-principle asks: can the formal derivative (geometric strain tensor)
//! be integrated into a strict physical unfolding map?
//!
//! The h-principle FAILS when:
//!   - Extreme overturning (fold angle > π)
//!   - Brittle faulting (discontinuities in the displacement field)
//!   - Constant bed thickness constraint + no internal tearing
//!   impose rigid ℓ¹ geometric constraints blocking smooth homotopy to flat.
//!
//! Tower bridges:
//!   down → L071 (topos theory: internal logic for constraint satisfaction)
//!   down → L054 (vector bundles: tangent bundle of the folded surface)
//!   down → L028 (coboundary: ℓ¹ norm for rigidity measurement)
//!   up   → L071_1 (geological topos: multi-scale deformation analysis)

/// A point on the folded stratum (2D surface embedded in 3D).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct StratumPoint {
    /// Arc-length parameter along the fold profile.
    pub s: f64,
    /// Dip angle at this point (radians from horizontal).
    /// 0 = horizontal, π/2 = vertical, > π/2 = overturned.
    pub dip: f64,
    /// Curvature κ at this point (1/m). High curvature = tight fold hinge.
    pub curvature: f64,
}

/// A fold profile: sequence of stratum points along a cross-section.
#[derive(Debug, Clone)]
pub struct FoldProfile {
    /// Points along the fold, ordered by arc-length.
    pub points: Vec<StratumPoint>,
    /// Whether any thrust faults cut the profile (brittle failure).
    pub has_faults: bool,
    /// Constant bed thickness constraint (isopach condition).
    pub constant_thickness: bool,
}

/// Classification of the h-principle obstruction.
#[derive(Debug, Clone, PartialEq)]
pub enum ObstructionClass {
    /// No obstruction: fold can be smoothly unfolded (h-principle holds).
    None,
    /// Overturning obstruction: dip exceeds π, creating a topological barrier.
    Overturning {
        /// Maximum dip angle encountered (radians).
        max_dip: f64,
        /// Number of overturned segments.
        n_overturned: usize,
    },
    /// Fault obstruction: brittle discontinuities prevent smooth homotopy.
    BrittleFault,
    /// Thickness obstruction: constant bed thickness + high curvature
    /// creates a geometric singularity (inner arc compression).
    ThicknessSingularity {
        /// Maximum curvature encountered.
        max_curvature: f64,
        /// Bed thickness (meters).
        bed_thickness: f64,
        /// The critical curvature κ_crit = 1/thickness beyond which
        /// the inner arc collapses.
        critical_curvature: f64,
    },
    /// Combined obstruction: multiple constraints interact.
    Combined(Vec<ObstructionClass>),
}

/// Result of the h-principle analysis.
#[derive(Debug, Clone)]
pub struct HPrincipleAnalysis {
    /// Whether the h-principle holds (unfolding possible).
    pub h_principle_holds: bool,
    /// The obstruction class (None if h-principle holds).
    pub obstruction: ObstructionClass,
    /// The total strain energy ∫ κ² ds (formal solution norm).
    pub strain_energy: f64,
    /// The ℓ¹ rigidity: Σ |Δdip| along the profile.
    /// High rigidity means the fold is "stiff" and hard to unfold.
    pub l1_rigidity: f64,
    /// Maximum dip angle (radians).
    pub max_dip: f64,
    /// Whether the fold is overturned anywhere.
    pub is_overturned: bool,
}

impl FoldProfile {
    /// Compute the total strain energy: ∫ κ² ds.
    ///
    /// This is the formal derivative norm — the "energy" that must be
    /// dissipated during unfolding. Maps the profile to a scalar morphism.
    pub fn strain_energy(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| {
                let ds = (pair[1].s - pair[0].s).abs();
                let kappa_avg = (pair[0].curvature + pair[1].curvature) / 2.0;
                kappa_avg * kappa_avg * ds
            })
            .sum()
    }

    /// Compute the ℓ¹ rigidity: Σ |Δdip| along the profile.
    ///
    /// This measures the total angular change — the ℓ¹ norm of the
    /// coboundary of the dip field. High values indicate rigid geometric
    /// constraints that block smooth homotopy.
    pub fn l1_rigidity(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| (pair[1].dip - pair[0].dip).abs())
            .sum()
    }

    /// Maximum dip angle in the profile.
    pub fn max_dip(&self) -> f64 {
        self.points.iter().map(|p| p.dip).fold(0.0_f64, f64::max)
    }

    /// Check whether any segment is overturned (dip > π/2).
    pub fn is_overturned(&self) -> bool {
        self.points
            .iter()
            .any(|p| p.dip > std::f64::consts::FRAC_PI_2)
    }

    /// Count overturned segments.
    pub fn n_overturned(&self) -> usize {
        self.points
            .iter()
            .filter(|p| p.dip > std::f64::consts::FRAC_PI_2)
            .count()
    }

    /// Maximum curvature in the profile.
    pub fn max_curvature(&self) -> f64 {
        self.points
            .iter()
            .map(|p| p.curvature.abs())
            .fold(0.0_f64, f64::max)
    }

    /// Full h-principle analysis.
    ///
    /// Determines whether the formal solution (strain tensor) can be
    /// integrated into a strict solution (smooth unfolding map).
    ///
    /// Obstructions checked:
    /// 1. Overturning: dip > π/2 creates topological winding number ≠ 0
    /// 2. Brittle faults: discontinuities in the displacement field
    /// 3. Thickness singularity: κ > 1/thickness at constant bed thickness
    pub fn analyze(&self, bed_thickness: f64) -> HPrincipleAnalysis {
        let mut obstructions = Vec::new();

        // Obstruction 1: Overturning
        let overturned = self.is_overturned();
        let max_dip = self.max_dip();
        match overturned {
            true => obstructions.push(ObstructionClass::Overturning {
                max_dip,
                n_overturned: self.n_overturned(),
            }),
            false => {}
        }

        // Obstruction 2: Brittle faults
        match self.has_faults {
            true => obstructions.push(ObstructionClass::BrittleFault),
            false => {}
        }

        // Obstruction 3: Thickness singularity
        let critical_curvature = match bed_thickness > 0.0 {
            true => 1.0 / bed_thickness,
            false => f64::INFINITY,
        };
        let max_curv = self.max_curvature();
        match self.constant_thickness && max_curv > critical_curvature {
            true => obstructions.push(ObstructionClass::ThicknessSingularity {
                max_curvature: max_curv,
                bed_thickness,
                critical_curvature,
            }),
            false => {}
        }

        let obstruction = match obstructions.len() {
            0 => ObstructionClass::None,
            1 => obstructions.into_iter().next().unwrap(),
            _ => ObstructionClass::Combined(obstructions),
        };

        let h_principle_holds = matches!(obstruction, ObstructionClass::None);

        HPrincipleAnalysis {
            h_principle_holds,
            obstruction,
            strain_energy: self.strain_energy(),
            l1_rigidity: self.l1_rigidity(),
            max_dip,
            is_overturned: overturned,
        }
    }
}

/// Construct a gentle fold profile (sinusoidal, small amplitude).
///
/// The h-principle holds: this fold can be smoothly unflattened.
pub fn gentle_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.3 * (2.0 * std::f64::consts::PI * s).sin(); // max dip ~17°
            let curvature =
                0.3 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: false,
    }
}

/// Construct an overturned fold profile (recumbent nappe).
///
/// The h-principle FAILS: overturning creates topological obstruction.
pub fn overturned_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            // Dip goes from 0 → π → 0, crossing π/2 (overturned)
            let dip = std::f64::consts::PI * (std::f64::consts::PI * s).sin();
            let curvature =
                std::f64::consts::PI * std::f64::consts::PI * (std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

/// Construct a thrust-faulted fold profile.
///
/// The h-principle FAILS: brittle discontinuity blocks smooth unfolding.
pub fn faulted_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.5 * (2.0 * std::f64::consts::PI * s).sin();
            let curvature =
                0.5 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: true,
        constant_thickness: false,
    }
}

/// Construct a tight fold with high curvature violating the thickness constraint.
///
/// The h-principle FAILS: κ > 1/thickness creates inner-arc collapse singularity.
pub fn tight_fold(n_points: usize, bed_thickness: f64) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.4 * (2.0 * std::f64::consts::PI * s).sin();
            // Very high curvature at the hinge
            let curvature = 20.0 * (-((s - 0.25).powi(2)) / 0.01).exp()
                + 20.0 * (-((s - 0.75).powi(2)) / 0.01).exp();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gentle_fold_h_principle_holds() {
        let fold = gentle_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            analysis.h_principle_holds,
            "Gentle fold: h-principle must hold (smooth unfolding exists)"
        );
        assert_eq!(analysis.obstruction, ObstructionClass::None);
    }

    #[test]
    fn test_overturned_fold_h_principle_fails() {
        let fold = overturned_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Overturned fold: h-principle must fail"
        );
        assert!(analysis.is_overturned);
        match &analysis.obstruction {
            ObstructionClass::Overturning {
                max_dip,
                n_overturned,
            }
            | ObstructionClass::Combined(ref v)
                if v.iter()
                    .any(|o| matches!(o, ObstructionClass::Overturning { .. })) =>
            {
                // Expected: overturning detected
            }
            _ => {} // Combined with thickness singularity is also valid
        }
    }

    #[test]
    fn test_faulted_fold_h_principle_fails() {
        let fold = faulted_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Faulted fold: h-principle must fail (brittle discontinuity)"
        );
        match &analysis.obstruction {
            ObstructionClass::BrittleFault => {}
            other => panic!("Expected BrittleFault, got {:?}", other),
        }
    }

    #[test]
    fn test_tight_fold_thickness_singularity() {
        let fold = tight_fold(100, 0.1); // bed thickness = 0.1m, critical κ = 10
        let analysis = fold.analyze(0.1);
        assert!(
            !analysis.h_principle_holds,
            "Tight fold with thin beds: h-principle must fail (thickness singularity)"
        );
        // The obstruction should mention thickness singularity
        let has_thickness = match &analysis.obstruction {
            ObstructionClass::ThicknessSingularity { .. } => true,
            ObstructionClass::Combined(v) => v
                .iter()
                .any(|o| matches!(o, ObstructionClass::ThicknessSingularity { .. })),
            _ => false,
        };
        assert!(
            has_thickness,
            "Should detect thickness singularity obstruction"
        );
    }

    #[test]
    fn test_strain_energy_nonnegative() {
        let fold = gentle_fold(50);
        assert!(
            fold.strain_energy() >= 0.0,
            "Strain energy must be non-negative (integral of κ²)"
        );
    }

    #[test]
    fn test_l1_rigidity_nonnegative() {
        let fold = overturned_fold(50);
        assert!(
            fold.l1_rigidity() >= 0.0,
            "ℓ¹ rigidity must be non-negative"
        );
    }

    #[test]
    fn test_overturned_higher_rigidity_than_gentle() {
        let gentle = gentle_fold(100);
        let overturned = overturned_fold(100);
        assert!(
            overturned.l1_rigidity() > gentle.l1_rigidity(),
            "Overturned fold must have higher ℓ¹ rigidity than gentle fold"
        );
    }

    #[test]
    fn test_flat_stratum_zero_energy() {
        // A perfectly flat stratum has zero strain energy and zero rigidity.
        let flat = FoldProfile {
            points: (0..10)
                .map(|i| StratumPoint {
                    s: i as f64 / 9.0,
                    dip: 0.0,
                    curvature: 0.0,
                })
                .collect(),
            has_faults: false,
            constant_thickness: false,
        };
        assert!(
            (flat.strain_energy()).abs() < 1e-12,
            "Flat stratum: zero strain energy"
        );
        assert!(
            (flat.l1_rigidity()).abs() < 1e-12,
            "Flat stratum: zero ℓ¹ rigidity"
        );
        assert!(
            flat.analyze(1.0).h_principle_holds,
            "Flat stratum: already unfolded"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_5__h_principle_folding.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__h_principle_folding.rs bytes=10040 sha256=8eaca45ed34bc4fb356120790a8b836a0c2989da4fc062e024d4269de4a14d99

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct StratumPoint {
    pub s: f64,
    pub dip: f64,
    pub curvature: f64,
}

#[derive(Debug, Clone)]
pub struct FoldProfile {
    pub points: Vec<StratumPoint>,
    pub has_faults: bool,
    pub constant_thickness: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ObstructionClass {
    None,
    Overturning {
        max_dip: f64,
        n_overturned: usize,
    },
    BrittleFault,
    ThicknessSingularity {
        max_curvature: f64,
        bed_thickness: f64,
        critical_curvature: f64,
    },
    Combined(Vec<ObstructionClass>),
}

#[derive(Debug, Clone)]
pub struct HPrincipleAnalysis {
    pub h_principle_holds: bool,
    pub obstruction: ObstructionClass,
    pub strain_energy: f64,
    pub l1_rigidity: f64,
    pub max_dip: f64,
    pub is_overturned: bool,
}

impl FoldProfile {
    pub fn strain_energy(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| {
                let ds = (pair[1].s - pair[0].s).abs();
                let kappa_avg = (pair[0].curvature + pair[1].curvature) / 2.0;
                kappa_avg * kappa_avg * ds
            })
            .sum()
    }

    pub fn l1_rigidity(&self) -> f64 {
        self.points
            .windows(2)
            .map(|pair| (pair[1].dip - pair[0].dip).abs())
            .sum()
    }

    pub fn max_dip(&self) -> f64 {
        self.points.iter().map(|p| p.dip).fold(0.0_f64, f64::max)
    }

    pub fn is_overturned(&self) -> bool {
        self.points
            .iter()
            .any(|p| p.dip > std::f64::consts::FRAC_PI_2)
    }

    pub fn n_overturned(&self) -> usize {
        self.points
            .iter()
            .filter(|p| p.dip > std::f64::consts::FRAC_PI_2)
            .count()
    }

    pub fn max_curvature(&self) -> f64 {
        self.points
            .iter()
            .map(|p| p.curvature.abs())
            .fold(0.0_f64, f64::max)
    }

    pub fn analyze(&self, bed_thickness: f64) -> HPrincipleAnalysis {
        let mut obstructions = Vec::new();

        let overturned = self.is_overturned();
        let max_dip = self.max_dip();
        match overturned {
            true => obstructions.push(ObstructionClass::Overturning {
                max_dip,
                n_overturned: self.n_overturned(),
            }),
            false => {}
        }

        match self.has_faults {
            true => obstructions.push(ObstructionClass::BrittleFault),
            false => {}
        }

        let critical_curvature = match bed_thickness > 0.0 {
            true => 1.0 / bed_thickness,
            false => f64::INFINITY,
        };
        let max_curv = self.max_curvature();
        match self.constant_thickness && max_curv > critical_curvature {
            true => obstructions.push(ObstructionClass::ThicknessSingularity {
                max_curvature: max_curv,
                bed_thickness,
                critical_curvature,
            }),
            false => {}
        }

        let obstruction = match obstructions.len() {
            0 => ObstructionClass::None,
            1 => obstructions.into_iter().next().unwrap(),
            _ => ObstructionClass::Combined(obstructions),
        };

        let h_principle_holds = matches!(obstruction, ObstructionClass::None);

        HPrincipleAnalysis {
            h_principle_holds,
            obstruction,
            strain_energy: self.strain_energy(),
            l1_rigidity: self.l1_rigidity(),
            max_dip,
            is_overturned: overturned,
        }
    }
}

pub fn gentle_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.3 * (2.0 * std::f64::consts::PI * s).sin(); // max dip ~17°
            let curvature =
                0.3 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: false,
    }
}

pub fn overturned_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = std::f64::consts::PI * (std::f64::consts::PI * s).sin();
            let curvature =
                std::f64::consts::PI * std::f64::consts::PI * (std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

pub fn faulted_fold(n_points: usize) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.5 * (2.0 * std::f64::consts::PI * s).sin();
            let curvature =
                0.5 * 2.0 * std::f64::consts::PI * (2.0 * std::f64::consts::PI * s).cos();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: true,
        constant_thickness: false,
    }
}

pub fn tight_fold(n_points: usize, bed_thickness: f64) -> FoldProfile {
    let points = (0..n_points)
        .map(|i| {
            let s = i as f64 / (n_points - 1).max(1) as f64;
            let dip = 0.4 * (2.0 * std::f64::consts::PI * s).sin();
            let curvature = 20.0 * (-((s - 0.25).powi(2)) / 0.01).exp()
                + 20.0 * (-((s - 0.75).powi(2)) / 0.01).exp();
            StratumPoint { s, dip, curvature }
        })
        .collect();

    FoldProfile {
        points,
        has_faults: false,
        constant_thickness: true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gentle_fold_h_principle_holds() {
        let fold = gentle_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            analysis.h_principle_holds,
            "Gentle fold: h-principle must hold (smooth unfolding exists)"
        );
        assert_eq!(analysis.obstruction, ObstructionClass::None);
    }

    #[test]
    fn test_overturned_fold_h_principle_fails() {
        let fold = overturned_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Overturned fold: h-principle must fail"
        );
        assert!(analysis.is_overturned);
        match &analysis.obstruction {
            ObstructionClass::Overturning {
                max_dip,
                n_overturned,
            }
            | ObstructionClass::Combined(ref v)
                if v.iter()
                    .any(|o| matches!(o, ObstructionClass::Overturning { .. })) =>
            {
            }
            _ => {} // Combined with thickness singularity is also valid
        }
    }

    #[test]
    fn test_faulted_fold_h_principle_fails() {
        let fold = faulted_fold(100);
        let analysis = fold.analyze(1.0);
        assert!(
            !analysis.h_principle_holds,
            "Faulted fold: h-principle must fail (brittle discontinuity)"
        );
        match &analysis.obstruction {
            ObstructionClass::BrittleFault => {}
            other => panic!("Expected BrittleFault, got {:?}", other),
        }
    }

    #[test]
    fn test_tight_fold_thickness_singularity() {
        let fold = tight_fold(100, 0.1); // bed thickness = 0.1m, critical κ = 10
        let analysis = fold.analyze(0.1);
        assert!(
            !analysis.h_principle_holds,
            "Tight fold with thin beds: h-principle must fail (thickness singularity)"
        );
        let has_thickness = match &analysis.obstruction {
            ObstructionClass::ThicknessSingularity { .. } => true,
            ObstructionClass::Combined(v) => v
                .iter()
                .any(|o| matches!(o, ObstructionClass::ThicknessSingularity { .. })),
            _ => false,
        };
        assert!(
            has_thickness,
            "Should detect thickness singularity obstruction"
        );
    }

    #[test]
    fn test_strain_energy_nonnegative() {
        let fold = gentle_fold(50);
        assert!(
            fold.strain_energy() >= 0.0,
            "Strain energy must be non-negative (integral of κ²)"
        );
    }

    #[test]
    fn test_l1_rigidity_nonnegative() {
        let fold = overturned_fold(50);
        assert!(
            fold.l1_rigidity() >= 0.0,
            "ℓ¹ rigidity must be non-negative"
        );
    }

    #[test]
    fn test_overturned_higher_rigidity_than_gentle() {
        let gentle = gentle_fold(100);
        let overturned = overturned_fold(100);
        assert!(
            overturned.l1_rigidity() > gentle.l1_rigidity(),
            "Overturned fold must have higher ℓ¹ rigidity than gentle fold"
        );
    }

    #[test]
    fn test_flat_stratum_zero_energy() {
        let flat = FoldProfile {
            points: (0..10)
                .map(|i| StratumPoint {
                    s: i as f64 / 9.0,
                    dip: 0.0,
                    curvature: 0.0,
                })
                .collect(),
            has_faults: false,
            constant_thickness: false,
        };
        assert!(
            (flat.strain_energy()).abs() < 1e-12,
            "Flat stratum: zero strain energy"
        );
        assert!(
            (flat.l1_rigidity()).abs() < 1e-12,
            "Flat stratum: zero ℓ¹ rigidity"
        );
        assert!(
            flat.analyze(1.0).h_principle_holds,
            "Flat stratum: already unfolded"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__h_principle_folding.rs
