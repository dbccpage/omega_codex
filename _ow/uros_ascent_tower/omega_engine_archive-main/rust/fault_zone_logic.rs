// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_2__fault_zone_logic.rs bytes=9884 sha256=346624c2270e7e84bebc2ddb2db5342e04701af650a7ca1f92d5e4fc55cf714d
//! # L071_2 — Fault Zone Logic (Problem 12)
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Grothendieck Topos Internal Logic
//! substrate: Rust
//!
//! Uses Topos internal logic to evaluate whether a coordinate x belongs
//! to the "Fault Core" when the fault damage zone has no sharp boundary.
//!
//! In a Grothendieck topos over continuous real space, define the fault core
//! as an open subobject. The Law of Excluded Middle fails:
//!   x ∈ Core ∨ x ∉ Core  is NOT universally true.
//! Points in the damage zone take truth values representing "partial membership",
//! capturing fractal decay of fracture density away from the slip surface.
//!
//! Tower bridges:
//!   down → L071 (topos theory: subobject classifier, LEM failure)
//!   down → L071_1 (geological topos: scale-relative truth)
//!   up   → L071_3 (seismic cohomology: spatial data on fault structures)

use std::collections::BTreeMap;

/// Position along a 1D transect perpendicular to the fault plane.
/// Measured in meters from the fault slip surface (x = 0).
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct Position(pub f64);

/// Membership grade in the fault core, valued in [0, 1].
///
/// This is the truth value from the topos subobject classifier Ω.
/// In a Grothendieck topos over ℝ, Ω is not {0, 1} but the locale
/// of open sets — we represent this numerically as the fracture
/// density normalized to [0, 1].
///
/// 1.0 = fully in fault core (slip surface)
/// 0.0 = fully outside (intact host rock)
/// intermediate = damage zone (partial membership)
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FaultMembership(pub f64);

impl FaultMembership {
    /// Clamp to [0, 1] to maintain valid truth value.
    pub fn new(v: f64) -> Self {
        Self(v.clamp(0.0, 1.0))
    }

    /// Conjunction ∧: min (Gödel t-norm, consistent with Heyting algebra).
    pub fn and(&self, other: &Self) -> Self {
        Self(self.0.min(other.0))
    }

    /// Disjunction ∨: max.
    pub fn or(&self, other: &Self) -> Self {
        Self(self.0.max(other.0))
    }

    /// Heyting implication →: a → b = 1 if a ≤ b, else b.
    pub fn implies(&self, other: &Self) -> Self {
        match self.0 <= other.0 {
            true => Self(1.0),
            false => Self(other.0),
        }
    }

    /// Heyting negation ¬a = a → 0.
    pub fn not(&self) -> Self {
        self.implies(&Self(0.0))
    }
}

/// Fracture density decay model.
///
/// Models the fractal decay of fracture density away from the slip surface.
/// The characteristic function χ_Core: X → Ω is:
///   χ(x) = exp(-|x| / λ)
/// where λ is the damage zone half-width.
#[derive(Debug, Clone)]
pub struct FaultDamageZone {
    /// Damage zone half-width (meters). Controls decay rate.
    pub lambda: f64,
    /// Threshold for "definitely in core" membership grade.
    pub core_threshold: f64,
    /// Threshold for "definitely outside" membership grade.
    pub host_threshold: f64,
}

impl FaultDamageZone {
    /// Standard damage zone: λ = 10m, core > 0.9, host < 0.1.
    pub fn standard() -> Self {
        Self {
            lambda: 10.0,
            core_threshold: 0.9,
            host_threshold: 0.1,
        }
    }

    /// Evaluate the characteristic morphism χ_Core: X → Ω.
    ///
    /// This is the morphism from the Grothendieck topos that assigns
    /// to each position its membership grade in the fault core subobject.
    pub fn characteristic_morphism(&self, pos: Position) -> FaultMembership {
        FaultMembership::new((-pos.0.abs() / self.lambda).exp())
    }

    /// Classify a position into one of three zones.
    pub fn classify(&self, pos: Position) -> FaultZone {
        let m = self.characteristic_morphism(pos);
        match () {
            _ if m.0 >= self.core_threshold => FaultZone::Core,
            _ if m.0 <= self.host_threshold => FaultZone::HostRock,
            _ => FaultZone::DamageZone(m),
        }
    }

    /// Demonstrate LEM failure at a damage-zone position.
    ///
    /// In the topos: (x ∈ Core) ∨ ¬(x ∈ Core) ≠ ⊤
    /// when the membership grade is strictly between 0 and 1.
    pub fn lem_fails_at(&self, pos: Position) -> bool {
        let m = self.characteristic_morphism(pos);
        let neg = m.not();
        let disj = m.or(&neg);
        // LEM holds iff a ∨ ¬a = 1.0
        // In Gödel logic with our Heyting negation:
        //   ¬a = 1 if a = 0, else 0
        //   a ∨ ¬a = max(a, ¬a)
        // For 0 < a < 1: ¬a = 0, so a ∨ ¬a = a < 1. LEM fails.
        (disj.0 - 1.0).abs() > 1e-12
    }

    /// Compute the profile: membership grades at uniformly sampled positions.
    ///
    /// Returns (position, membership) pairs as a morphism X → Ω.
    pub fn profile(&self, half_extent: f64, n_samples: usize) -> Vec<(Position, FaultMembership)> {
        (0..n_samples)
            .map(|i| {
                let frac = (i as f64) / ((n_samples - 1).max(1) as f64);
                let x = -half_extent + 2.0 * half_extent * frac;
                let pos = Position(x);
                (pos, self.characteristic_morphism(pos))
            })
            .collect()
    }
}

/// Classification of a position relative to the fault.
#[derive(Debug, Clone, PartialEq)]
pub enum FaultZone {
    /// Definitely in the fault core (membership ≥ threshold).
    Core,
    /// In the damage zone (intermediate membership — LEM fails here).
    DamageZone(FaultMembership),
    /// Definitely in intact host rock (membership ≤ threshold).
    HostRock,
}

/// Compute the "intuitionistic defect": the total deviation from LEM
/// across a transect, measuring how much the topos departs from Boolean.
///
/// Σ |1 - (a ∨ ¬a)| over all sampled positions.
/// This is zero iff the boundary is sharp (classical logic holds).
pub fn intuitionistic_defect(zone: &FaultDamageZone, half_extent: f64, n_samples: usize) -> f64 {
    zone.profile(half_extent, n_samples)
        .iter()
        .map(|(_, m)| {
            let neg = m.not();
            let disj = m.or(&neg);
            (1.0 - disj.0).abs()
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_slip_surface_is_core() {
        let zone = FaultDamageZone::standard();
        let m = zone.characteristic_morphism(Position(0.0));
        assert!((m.0 - 1.0).abs() < 1e-12, "Slip surface has membership 1.0");
        assert_eq!(zone.classify(Position(0.0)), FaultZone::Core);
    }

    #[test]
    fn test_distant_is_host_rock() {
        let zone = FaultDamageZone::standard();
        let m = zone.characteristic_morphism(Position(100.0));
        assert!(m.0 < zone.host_threshold, "Far from fault is host rock");
        assert_eq!(zone.classify(Position(100.0)), FaultZone::HostRock);
    }

    #[test]
    fn test_damage_zone_partial_membership() {
        let zone = FaultDamageZone::standard();
        // At x = λ = 10m: membership = exp(-1) ≈ 0.368
        let m = zone.characteristic_morphism(Position(10.0));
        assert!(m.0 > zone.host_threshold, "Within damage zone");
        assert!(m.0 < zone.core_threshold, "Not fully in core");
        match zone.classify(Position(10.0)) {
            FaultZone::DamageZone(_) => {} // expected
            other => panic!("Expected DamageZone, got {:?}", other),
        }
    }

    #[test]
    fn test_lem_fails_in_damage_zone() {
        let zone = FaultDamageZone::standard();
        // At x = 5m: membership ≈ 0.607, strictly between 0 and 1
        assert!(
            zone.lem_fails_at(Position(5.0)),
            "LEM must fail in the damage zone (intuitionistic truth)"
        );
    }

    #[test]
    fn test_lem_holds_at_extremes() {
        let zone = FaultDamageZone::standard();
        // At slip surface: membership = 1.0 exactly
        assert!(
            !zone.lem_fails_at(Position(0.0)),
            "LEM holds at the slip surface (membership = 1)"
        );
    }

    #[test]
    fn test_membership_symmetry() {
        let zone = FaultDamageZone::standard();
        let m_pos = zone.characteristic_morphism(Position(15.0));
        let m_neg = zone.characteristic_morphism(Position(-15.0));
        assert!(
            (m_pos.0 - m_neg.0).abs() < 1e-12,
            "Damage zone is symmetric about the fault plane"
        );
    }

    #[test]
    fn test_intuitionistic_defect_positive() {
        let zone = FaultDamageZone::standard();
        let defect = intuitionistic_defect(&zone, 50.0, 101);
        assert!(
            defect > 0.0,
            "Intuitionistic defect must be positive for smooth damage zone"
        );
    }

    #[test]
    fn test_heyting_algebra_laws() {
        let a = FaultMembership::new(0.6);
        let b = FaultMembership::new(0.3);

        // a ∧ b = min(a, b) = 0.3
        assert!((a.and(&b).0 - 0.3).abs() < 1e-12);
        // a ∨ b = max(a, b) = 0.6
        assert!((a.or(&b).0 - 0.6).abs() < 1e-12);
        // a → a = 1.0 (reflexivity)
        assert!((a.implies(&a).0 - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_monotone_decay() {
        let zone = FaultDamageZone::standard();
        let profile = zone.profile(50.0, 51);
        // On the positive half (indices 25..51), membership should be non-increasing
        let positive_half: Vec<f64> = profile[25..].iter().map(|(_, m)| m.0).collect();
        let monotone = positive_half.windows(2).all(|w| w[0] >= w[1] - 1e-12);
        assert!(
            monotone,
            "Membership must decay monotonically away from fault"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_2__fault_zone_logic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fault_zone_logic.rs bytes=5800 sha256=34a1cae21aadb48fb579ab3809b7d0d696d5b6dc9908a929a6f1ab3bf001ae19

use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct Position(pub f64);

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FaultMembership(pub f64);

impl FaultMembership {
    pub fn new(v: f64) -> Self {
        Self(v.clamp(0.0, 1.0))
    }

    pub fn and(&self, other: &Self) -> Self {
        Self(self.0.min(other.0))
    }

    pub fn or(&self, other: &Self) -> Self {
        Self(self.0.max(other.0))
    }

    pub fn implies(&self, other: &Self) -> Self {
        match self.0 <= other.0 {
            true => Self(1.0),
            false => Self(other.0),
        }
    }

    pub fn not(&self) -> Self {
        self.implies(&Self(0.0))
    }
}

#[derive(Debug, Clone)]
pub struct FaultDamageZone {
    pub lambda: f64,
    pub core_threshold: f64,
    pub host_threshold: f64,
}

impl FaultDamageZone {
    pub fn standard() -> Self {
        Self {
            lambda: 10.0,
            core_threshold: 0.9,
            host_threshold: 0.1,
        }
    }

    pub fn characteristic_morphism(&self, pos: Position) -> FaultMembership {
        FaultMembership::new((-pos.0.abs() / self.lambda).exp())
    }

    pub fn classify(&self, pos: Position) -> FaultZone {
        let m = self.characteristic_morphism(pos);
        match () {
            _ if m.0 >= self.core_threshold => FaultZone::Core,
            _ if m.0 <= self.host_threshold => FaultZone::HostRock,
            _ => FaultZone::DamageZone(m),
        }
    }

    pub fn lem_fails_at(&self, pos: Position) -> bool {
        let m = self.characteristic_morphism(pos);
        let neg = m.not();
        let disj = m.or(&neg);
        (disj.0 - 1.0).abs() > 1e-12
    }

    pub fn profile(&self, half_extent: f64, n_samples: usize) -> Vec<(Position, FaultMembership)> {
        (0..n_samples)
            .map(|i| {
                let frac = (i as f64) / ((n_samples - 1).max(1) as f64);
                let x = -half_extent + 2.0 * half_extent * frac;
                let pos = Position(x);
                (pos, self.characteristic_morphism(pos))
            })
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum FaultZone {
    Core,
    DamageZone(FaultMembership),
    HostRock,
}

pub fn intuitionistic_defect(zone: &FaultDamageZone, half_extent: f64, n_samples: usize) -> f64 {
    zone.profile(half_extent, n_samples)
        .iter()
        .map(|(_, m)| {
            let neg = m.not();
            let disj = m.or(&neg);
            (1.0 - disj.0).abs()
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_slip_surface_is_core() {
        let zone = FaultDamageZone::standard();
        let m = zone.characteristic_morphism(Position(0.0));
        assert!((m.0 - 1.0).abs() < 1e-12, "Slip surface has membership 1.0");
        assert_eq!(zone.classify(Position(0.0)), FaultZone::Core);
    }

    #[test]
    fn test_distant_is_host_rock() {
        let zone = FaultDamageZone::standard();
        let m = zone.characteristic_morphism(Position(100.0));
        assert!(m.0 < zone.host_threshold, "Far from fault is host rock");
        assert_eq!(zone.classify(Position(100.0)), FaultZone::HostRock);
    }

    #[test]
    fn test_damage_zone_partial_membership() {
        let zone = FaultDamageZone::standard();
        let m = zone.characteristic_morphism(Position(10.0));
        assert!(m.0 > zone.host_threshold, "Within damage zone");
        assert!(m.0 < zone.core_threshold, "Not fully in core");
        match zone.classify(Position(10.0)) {
            FaultZone::DamageZone(_) => {} // expected
            other => panic!("Expected DamageZone, got {:?}", other),
        }
    }

    #[test]
    fn test_lem_fails_in_damage_zone() {
        let zone = FaultDamageZone::standard();
        assert!(
            zone.lem_fails_at(Position(5.0)),
            "LEM must fail in the damage zone (intuitionistic truth)"
        );
    }

    #[test]
    fn test_lem_holds_at_extremes() {
        let zone = FaultDamageZone::standard();
        assert!(
            !zone.lem_fails_at(Position(0.0)),
            "LEM holds at the slip surface (membership = 1)"
        );
    }

    #[test]
    fn test_membership_symmetry() {
        let zone = FaultDamageZone::standard();
        let m_pos = zone.characteristic_morphism(Position(15.0));
        let m_neg = zone.characteristic_morphism(Position(-15.0));
        assert!(
            (m_pos.0 - m_neg.0).abs() < 1e-12,
            "Damage zone is symmetric about the fault plane"
        );
    }

    #[test]
    fn test_intuitionistic_defect_positive() {
        let zone = FaultDamageZone::standard();
        let defect = intuitionistic_defect(&zone, 50.0, 101);
        assert!(
            defect > 0.0,
            "Intuitionistic defect must be positive for smooth damage zone"
        );
    }

    #[test]
    fn test_heyting_algebra_laws() {
        let a = FaultMembership::new(0.6);
        let b = FaultMembership::new(0.3);

        assert!((a.and(&b).0 - 0.3).abs() < 1e-12);
        assert!((a.or(&b).0 - 0.6).abs() < 1e-12);
        assert!((a.implies(&a).0 - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_monotone_decay() {
        let zone = FaultDamageZone::standard();
        let profile = zone.profile(50.0, 51);
        let positive_half: Vec<f64> = profile[25..].iter().map(|(_, m)| m.0).collect();
        let monotone = positive_half.windows(2).all(|w| w[0] >= w[1] - 1e-12);
        assert!(
            monotone,
            "Membership must decay monotonically away from fault"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fault_zone_logic.rs
