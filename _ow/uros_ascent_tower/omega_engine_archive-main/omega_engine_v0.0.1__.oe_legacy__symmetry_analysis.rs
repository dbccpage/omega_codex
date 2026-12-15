
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l028::coboundary::z2_cohomology;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum HamiltonianSymmetry {
    ParticleHole,
    TimeReversal,
    MajoranaPositivity,
    ReflectionPositivity,
    BipartiteLattice,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Filling {
    HalfFilled,
    Doped(f64),
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianDescriptor {
    pub n_sites: usize,
    pub adjacency: Vec<(usize, usize)>,
    pub edge_signs: Option<Vec<u8>>,
    pub filling: Filling,
    pub hopping: Option<Vec<f64>>,
    pub interaction_u: f64,
    pub has_spin_orbit: bool,
    pub name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignFreeVerdict {
    pub is_sign_free: bool,
    pub symmetries: Vec<HamiltonianSymmetry>,
    pub is_bipartite: bool,
    pub h1_dimension: usize,
    pub bipartite_quality: f64,
    pub explanation: String,
}

fn bipartite_check(desc: &HamiltonianDescriptor) -> (bool, usize, f64) {
    let z2 = z2_cohomology(desc.n_sites, &desc.adjacency);
    (z2.is_bipartite, z2.h1_dimension, z2.bipartite_quality)
}

fn particle_hole_check(desc: &HamiltonianDescriptor, is_bipartite: bool) -> bool {
    if !is_bipartite {
        return false;
    }
    let is_half_filled = matches!(desc.filling, Filling::HalfFilled);
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    is_half_filled && has_real_hopping
}

fn kramers_check(desc: &HamiltonianDescriptor) -> bool {
    desc.has_spin_orbit
}

fn majorana_check(desc: &HamiltonianDescriptor) -> bool {
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    let attractive_u = desc.interaction_u < 0.0;
    has_real_hopping && attractive_u
}

pub fn analyze_symmetries(desc: &HamiltonianDescriptor) -> SignFreeVerdict {
    let mut symmetries = Vec::new();

    let (is_bipartite, h1_dimension, bipartite_quality) = bipartite_check(desc);
    if is_bipartite {
        symmetries.push(HamiltonianSymmetry::BipartiteLattice);
    }

    if particle_hole_check(desc, is_bipartite) {
        symmetries.push(HamiltonianSymmetry::ParticleHole);
    }

    if kramers_check(desc) {
        symmetries.push(HamiltonianSymmetry::TimeReversal);
    }

    if majorana_check(desc) {
        symmetries.push(HamiltonianSymmetry::MajoranaPositivity);
    }

    let is_sign_free = symmetries.iter().any(|s| {
        matches!(
            s,
            HamiltonianSymmetry::ParticleHole
                | HamiltonianSymmetry::TimeReversal
                | HamiltonianSymmetry::MajoranaPositivity
        )
    });

    let explanation = if is_sign_free {
        let sym_names: Vec<&str> = symmetries
            .iter()
            .map(|s| match s {
                HamiltonianSymmetry::ParticleHole => "particle-hole",
                HamiltonianSymmetry::TimeReversal => "time-reversal (Kramers)",
                HamiltonianSymmetry::MajoranaPositivity => "Majorana positivity",
                HamiltonianSymmetry::ReflectionPositivity => "reflection positivity",
                HamiltonianSymmetry::BipartiteLattice => "bipartite lattice",
            })
            .collect();
        format!(
            "SIGN-FREE: Detected symmetries [{}] guarantee det M(x) >= 0. \
             Use sign-free basis directly. No QMC sign problem.",
            sym_names.join(", ")
        )
    } else if is_bipartite {
        format!(
            "Bipartite lattice detected but NOT sign-free (not half-filled or has complex hopping). \
             H^1={}, bipartite_quality={:.3}. Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    } else {
        format!(
            "No sign-free symmetries detected. H^1={}, bipartite_quality={:.3}. \
             Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    };

    SignFreeVerdict {
        is_sign_free,
        symmetries,
        is_bipartite,
        h1_dimension,
        bipartite_quality,
        explanation,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hubbard_half_filled_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_half_filled".into(),
        }
    }

    fn hubbard_doped_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.85),
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_doped".into(),
        }
    }

    fn triangular_afm() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 3,
            adjacency: vec![(0, 1), (1, 2), (2, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "triangular_afm".into(),
        }
    }

    fn attractive_hubbard() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: -2.0,
            has_spin_orbit: false,
            name: "square_attractive_hubbard".into(),
        }
    }

    fn spin_orbit_system() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: 2.0,
            has_spin_orbit: true,
            name: "spin_orbit_square".into(),
        }
    }

    #[test]
    fn test_half_filled_bipartite_is_sign_free() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Half-filled bipartite Hubbard must be sign-free"
        );
        assert!(verdict.is_bipartite);
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::BipartiteLattice));
    }

    #[test]
    fn test_doped_bipartite_not_sign_free() {
        let desc = hubbard_doped_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            !verdict.is_sign_free,
            "Doped Hubbard should have sign problem"
        );
        assert!(verdict.is_bipartite);
        assert!(!verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
    }

    #[test]
    fn test_triangular_not_bipartite() {
        let desc = triangular_afm();
        let verdict = analyze_symmetries(&desc);
        assert!(!verdict.is_bipartite, "Triangle is not bipartite");
        assert!(!verdict.is_sign_free);
        assert!(verdict.h1_dimension >= 1);
    }

    #[test]
    fn test_attractive_hubbard_majorana() {
        let desc = attractive_hubbard();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Attractive Hubbard has Majorana positivity"
        );
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::MajoranaPositivity));
    }

    #[test]
    fn test_spin_orbit_kramers() {
        let desc = spin_orbit_system();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_sign_free, "Spin-orbit system has Kramers pairs");
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::TimeReversal));
    }

    #[test]
    fn test_verdict_explanation_contains_symmetry() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.explanation.contains("SIGN-FREE"));
        assert!(verdict.explanation.contains("particle-hole"));
    }

    #[test]
    fn test_chain_is_bipartite() {
        let desc = HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "chain".into(),
        };
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_bipartite);
        assert!(verdict.is_sign_free);
        assert_eq!(verdict.h1_dimension, 0);
    }
}
