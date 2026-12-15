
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
