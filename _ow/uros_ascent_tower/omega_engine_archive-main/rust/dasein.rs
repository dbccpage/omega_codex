// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_13__dasein.rs bytes=7316 sha256=d543832c9e301e091398dbb50afd5c33a817b3d099450bab4500762ecec41f24
//! --- yaml
//! title: dasein
//! lambda: L071_13
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Heidegger's Dasein as Existential Sheaf
//! substrate: Rust
//! ---
//!
//! # L071_13 — Heidegger's Dasein as Autopoietic Being-in-the-World
//!
//! **Bounty 548:** Formalize "thrownness" (Geworfenheit) as the initial
//! condition of the existential sheaf, "projection" (Entwurf) as section
//! extension, and "anxiety" (Angst) as awareness of the manifold's finitude.
//!
//! ## The Obstruction
//!
//! **Finitude Obstruction (Being-toward-death):** The existential sheaf
//! is defined on a finite manifold [birth, death]. Section extension
//! (projection) is bounded: at the boundary ∂M = {death}, no further
//! extension is possible. Anxiety is the awareness of this topological
//! boundary — the cohomological non-extendability of Dasein's sections
//! beyond ∂M. H¹(M, ∂M; F_dasein) ≠ 0.

// ============================================================================
// Core Types
// ============================================================================

/// A moment on the existential manifold [birth, death].
pub type ExistentialTime = f64;

/// Thrownness: the initial condition (Geworfenheit).
/// Dasein is always already thrown into a world.
#[derive(Debug, Clone)]
pub struct Thrownness {
    pub facticity: Vec<String>,   // unchosen conditions
    pub cultural_horizon: String, // pre-given interpretive framework
    pub birth_time: ExistentialTime,
}

/// Projection: section extension (Entwurf).
/// Dasein projects itself upon future possibilities.
#[derive(Debug, Clone)]
pub struct Projection {
    pub possibilities: Vec<String>,
    pub chosen_possibility: String,
    pub target_time: ExistentialTime,
}

/// Anxiety: awareness of the manifold's boundary (Angst).
#[derive(Debug, Clone)]
pub struct Anxiety {
    pub awareness_of_finitude: bool,
    pub distance_to_boundary: f64,
    pub authenticity: Authenticity,
}

/// Authenticity mode.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Authenticity {
    /// Authentic: owns finitude, projects resolutely.
    Authentic,
    /// Inauthentic: falls into das Man (the They), avoids finitude.
    Inauthentic,
}

/// Dasein: a section of the existential sheaf F over [birth, death].
#[derive(Debug, Clone)]
pub struct Dasein {
    pub thrownness: Thrownness,
    pub projections: Vec<Projection>,
    pub current_time: ExistentialTime,
    pub death_time: ExistentialTime,
}

/// Existential verdict.
#[derive(Debug, Clone)]
pub struct ExistentialVerdict {
    pub can_extend: bool,
    pub anxiety: Anxiety,
    pub finitude_obstruction: bool,
}

// ============================================================================
// Existential Sheaf Operations
// ============================================================================

/// **Theorem (Thrownness = Initial Condition):**
///
/// Thrownness is the germ of the existential sheaf at t = birth.
/// Dasein does not choose its initial stalk; it is "always already"
/// given. This is the initial object in the category of Dasein-sections.
pub fn initial_condition(thrownness: &Thrownness) -> Dasein {
    Dasein {
        thrownness: thrownness.clone(),
        projections: Vec::new(),
        current_time: thrownness.birth_time,
        death_time: thrownness.birth_time + 80.0, // finite manifold
    }
}

/// **Theorem (Projection = Section Extension):**
///
/// Projection extends the existential section from [birth, t] to
/// [birth, t']. Each projection chooses a possibility from the
/// stalk at time t, extending the section forward.
pub fn project(dasein: &Dasein, projection: Projection) -> Dasein {
    let mut new_projections = dasein.projections.clone();
    new_projections.push(projection.clone());
    Dasein {
        thrownness: dasein.thrownness.clone(),
        projections: new_projections,
        current_time: projection.target_time,
        death_time: dasein.death_time,
    }
}

/// **Theorem (Anxiety = Boundary Awareness):**
///
/// Anxiety arises when Dasein becomes aware of the topological
/// boundary ∂M = {death}. The closer to death, the more intense.
///
/// Authenticity: Dasein that owns its finitude and projects
/// resolutely despite the boundary is "authentic."
///
/// Inauthenticity: Dasein that flees into das Man (the They)
/// and ignores the boundary is "inauthentic."
pub fn existential_analysis(dasein: &Dasein) -> ExistentialVerdict {
    let distance = dasein.death_time - dasein.current_time;
    let can_extend = distance > 0.0;
    let authenticity = match distance < 10.0 && can_extend {
        true => Authenticity::Authentic,    // nearness to death → authentic
        false => Authenticity::Inauthentic, // far from death → falls into das Man
    };

    ExistentialVerdict {
        can_extend,
        anxiety: Anxiety {
            awareness_of_finitude: can_extend,
            distance_to_boundary: distance,
            authenticity,
        },
        finitude_obstruction: !can_extend,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thrown() -> Thrownness {
        Thrownness {
            facticity: vec!["german".into(), "1889".into()],
            cultural_horizon: "western_metaphysics".into(),
            birth_time: 0.0,
        }
    }

    #[test]
    fn test_thrownness_is_initial() {
        let d = initial_condition(&thrown());
        assert_eq!(
            d.current_time, 0.0,
            "Thrownness: initial condition at birth"
        );
        assert!(
            d.projections.is_empty(),
            "No projections yet (pre-existential)"
        );
    }

    #[test]
    fn test_projection_extends_section() {
        let d = initial_condition(&thrown());
        let d2 = project(
            &d,
            Projection {
                possibilities: vec!["philosophy".into(), "theology".into()],
                chosen_possibility: "philosophy".into(),
                target_time: 30.0,
            },
        );
        assert_eq!(d2.current_time, 30.0, "Projection extends section to t=30");
        assert_eq!(d2.projections.len(), 1);
    }

    #[test]
    fn test_anxiety_at_boundary() {
        let d = Dasein {
            thrownness: thrown(),
            projections: vec![],
            current_time: 75.0,
            death_time: 80.0,
        };
        let v = existential_analysis(&d);
        assert!(v.can_extend, "Still alive: can extend");
        assert_eq!(
            v.anxiety.authenticity,
            Authenticity::Authentic,
            "Near death → authentic being-toward-death"
        );
    }

    #[test]
    fn test_finitude_obstruction_at_death() {
        let d = Dasein {
            thrownness: thrown(),
            projections: vec![],
            current_time: 80.0,
            death_time: 80.0,
        };
        let v = existential_analysis(&d);
        assert!(!v.can_extend, "At death: section cannot extend");
        assert!(
            v.finitude_obstruction,
            "Finitude obstruction: H¹(M,∂M;F) ≠ 0"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_13__dasein.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dasein.rs bytes=4488 sha256=0edd0f8fd756333d9c6d1d2708c7747a3cc3b45f3b27613e543b397c4887cb1c


pub type ExistentialTime = f64;

#[derive(Debug, Clone)]
pub struct Thrownness {
    pub facticity: Vec<String>,   // unchosen conditions
    pub cultural_horizon: String, // pre-given interpretive framework
    pub birth_time: ExistentialTime,
}

#[derive(Debug, Clone)]
pub struct Projection {
    pub possibilities: Vec<String>,
    pub chosen_possibility: String,
    pub target_time: ExistentialTime,
}

#[derive(Debug, Clone)]
pub struct Anxiety {
    pub awareness_of_finitude: bool,
    pub distance_to_boundary: f64,
    pub authenticity: Authenticity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Authenticity {
    Authentic,
    Inauthentic,
}

#[derive(Debug, Clone)]
pub struct Dasein {
    pub thrownness: Thrownness,
    pub projections: Vec<Projection>,
    pub current_time: ExistentialTime,
    pub death_time: ExistentialTime,
}

#[derive(Debug, Clone)]
pub struct ExistentialVerdict {
    pub can_extend: bool,
    pub anxiety: Anxiety,
    pub finitude_obstruction: bool,
}

pub fn initial_condition(thrownness: &Thrownness) -> Dasein {
    Dasein {
        thrownness: thrownness.clone(),
        projections: Vec::new(),
        current_time: thrownness.birth_time,
        death_time: thrownness.birth_time + 80.0, // finite manifold
    }
}

pub fn project(dasein: &Dasein, projection: Projection) -> Dasein {
    let mut new_projections = dasein.projections.clone();
    new_projections.push(projection.clone());
    Dasein {
        thrownness: dasein.thrownness.clone(),
        projections: new_projections,
        current_time: projection.target_time,
        death_time: dasein.death_time,
    }
}

pub fn existential_analysis(dasein: &Dasein) -> ExistentialVerdict {
    let distance = dasein.death_time - dasein.current_time;
    let can_extend = distance > 0.0;
    let authenticity = match distance < 10.0 && can_extend {
        true => Authenticity::Authentic,    // nearness to death → authentic
        false => Authenticity::Inauthentic, // far from death → falls into das Man
    };

    ExistentialVerdict {
        can_extend,
        anxiety: Anxiety {
            awareness_of_finitude: can_extend,
            distance_to_boundary: distance,
            authenticity,
        },
        finitude_obstruction: !can_extend,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thrown() -> Thrownness {
        Thrownness {
            facticity: vec!["german".into(), "1889".into()],
            cultural_horizon: "western_metaphysics".into(),
            birth_time: 0.0,
        }
    }

    #[test]
    fn test_thrownness_is_initial() {
        let d = initial_condition(&thrown());
        assert_eq!(
            d.current_time, 0.0,
            "Thrownness: initial condition at birth"
        );
        assert!(
            d.projections.is_empty(),
            "No projections yet (pre-existential)"
        );
    }

    #[test]
    fn test_projection_extends_section() {
        let d = initial_condition(&thrown());
        let d2 = project(
            &d,
            Projection {
                possibilities: vec!["philosophy".into(), "theology".into()],
                chosen_possibility: "philosophy".into(),
                target_time: 30.0,
            },
        );
        assert_eq!(d2.current_time, 30.0, "Projection extends section to t=30");
        assert_eq!(d2.projections.len(), 1);
    }

    #[test]
    fn test_anxiety_at_boundary() {
        let d = Dasein {
            thrownness: thrown(),
            projections: vec![],
            current_time: 75.0,
            death_time: 80.0,
        };
        let v = existential_analysis(&d);
        assert!(v.can_extend, "Still alive: can extend");
        assert_eq!(
            v.anxiety.authenticity,
            Authenticity::Authentic,
            "Near death → authentic being-toward-death"
        );
    }

    #[test]
    fn test_finitude_obstruction_at_death() {
        let d = Dasein {
            thrownness: thrown(),
            projections: vec![],
            current_time: 80.0,
            death_time: 80.0,
        };
        let v = existential_analysis(&d);
        assert!(!v.can_extend, "At death: section cannot extend");
        assert!(
            v.finitude_obstruction,
            "Finitude obstruction: H¹(M,∂M;F) ≠ 0"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dasein.rs
