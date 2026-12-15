// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_6__falsifiability.rs bytes=6986 sha256=b5b5332e32bb0505f86f32c0301b70448625ebef48e6540685a59b60e52c9797
//! --- yaml
//! title: falsifiability
//! lambda: L071_6
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Popper's Falsifiability as Presheaf Obstruction
//! substrate: Rust
//! ---
//!
//! # L071_6 — Popper's Falsifiability Criterion
//!
//! **Bounty 541:** A scientific theory is a presheaf over the observation
//! site; it is scientific iff there exists at least one section of
//! observations that would obstruct its global extension.
//!
//! ## The Categorical Formulation
//!
//! **Observation Site:** $\mathcal{O}$ — objects are experimental contexts,
//! morphisms are refinements (more precise observations).
//!
//! **Theory Presheaf:** $T: \mathcal{O}^{op} \to \mathbf{Prop}$
//! assigns to each context a set of predictions (truth values).
//!
//! **Falsifiability:** $T$ is scientific iff $\exists U \in \mathcal{O}$
//! and $\exists s \in \Gamma(U)$ (an observation section) such that
//! $s$ is incompatible with $T$ — i.e., $T$ cannot extend $s$ to a
//! global section.
//!
//! ## The Obstruction
//!
//! **Duhem-Quine Obstruction:** No single observation can falsify a
//! theory in isolation; theories are tested as wholes (holism).
//! Categorically: the falsifying section $s$ must be a section of the
//! *entire* auxiliary hypothesis bundle, not just the target theory.
//! The obstruction is $H^1(\mathcal{O}, T \otimes A)$ where $A$ is
//! the auxiliary hypothesis sheaf.

use std::collections::BTreeSet;

// ============================================================================
// Core Types
// ============================================================================

/// An experimental context: an object in the observation site O.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExperimentalContext {
    pub name: String,
    pub precision_level: usize,
}

/// A prediction: what the theory says will happen in context U.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Prediction {
    pub context: String,
    pub predicted_outcome: String,
}

/// An observation: a local section s ∈ Γ(U).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Observation {
    pub context: String,
    pub observed_outcome: String,
}

/// A scientific theory as a presheaf T: O^op → Prop.
#[derive(Debug, Clone)]
pub struct Theory {
    pub name: String,
    pub predictions: Vec<Prediction>,
}

/// Falsifiability verdict.
#[derive(Debug, Clone)]
pub struct FalsifiabilityVerdict {
    pub theory_name: String,
    pub is_falsifiable: bool,
    pub potential_falsifiers: Vec<Observation>,
    pub is_scientific: bool,
}

/// Duhem-Quine obstruction verdict.
#[derive(Debug, Clone)]
pub struct DuhemQuineVerdict {
    pub theory_name: String,
    pub auxiliary_count: usize,
    pub holistic_obstruction: bool,
}

// ============================================================================
// Falsifiability Functor
// ============================================================================

/// **Theorem (Falsifiability Criterion):**
///
/// T is scientific iff there exists a context U and an observation s
/// such that s contradicts T(U).
///
/// Proof: A presheaf T: O^op → Prop is falsifiable iff the complement
/// ¬T has non-empty global sections. If ¬T has no sections anywhere,
/// then T is unfalsifiable (tautological or metaphysical).
///
/// Equivalently: T is falsifiable iff the natural transformation
/// T → 1 (constant presheaf "true") is NOT an isomorphism — there
/// exist contexts where T can be false. □
pub fn check_falsifiability(
    theory: &Theory,
    possible_observations: &[Observation],
) -> FalsifiabilityVerdict {
    let prediction_set: BTreeSet<(&str, &str)> = theory
        .predictions
        .iter()
        .map(|p| (p.context.as_str(), p.predicted_outcome.as_str()))
        .collect();

    let falsifiers: Vec<Observation> = possible_observations
        .iter()
        .filter(|obs| {
            // An observation falsifies T if T predicts something different
            // for the same context
            prediction_set.iter().any(|(ctx, pred)| {
                *ctx == obs.context.as_str() && *pred != obs.observed_outcome.as_str()
            })
        })
        .cloned()
        .collect();

    let is_falsifiable = !falsifiers.is_empty();

    FalsifiabilityVerdict {
        theory_name: theory.name.clone(),
        is_falsifiable,
        potential_falsifiers: falsifiers,
        is_scientific: is_falsifiable,
    }
}

/// **Obstruction (Duhem-Quine):**
///
/// Falsification requires testing the theory T together with all
/// auxiliary hypotheses A₁, ..., Aₙ. A falsifying observation only
/// shows T ∧ A₁ ∧ ... ∧ Aₙ is false — not which conjunct fails.
pub fn duhem_quine_obstruction(theory: &Theory, auxiliary_count: usize) -> DuhemQuineVerdict {
    DuhemQuineVerdict {
        theory_name: theory.name.clone(),
        auxiliary_count,
        holistic_obstruction: auxiliary_count > 0,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_falsifiable_theory() {
        let theory = Theory {
            name: "Newtonian Gravity".into(),
            predictions: vec![Prediction {
                context: "mercury_perihelion".into(),
                predicted_outcome: "classical_precession".into(),
            }],
        };
        let obs = vec![Observation {
            context: "mercury_perihelion".into(),
            observed_outcome: "anomalous_precession".into(),
        }];
        let v = check_falsifiability(&theory, &obs);
        assert!(v.is_scientific, "Newton is falsifiable (scientific)");
        assert_eq!(v.potential_falsifiers.len(), 1);
    }

    #[test]
    fn test_unfalsifiable_theory() {
        let theory = Theory {
            name: "Tautology".into(),
            predictions: vec![Prediction {
                context: "any".into(),
                predicted_outcome: "anything".into(),
            }],
        };
        let obs = vec![Observation {
            context: "any".into(),
            observed_outcome: "anything".into(),
        }];
        let v = check_falsifiability(&theory, &obs);
        assert!(
            !v.is_scientific,
            "Tautology is unfalsifiable (not scientific)"
        );
    }

    #[test]
    fn test_duhem_quine_obstruction() {
        let theory = Theory {
            name: "T".into(),
            predictions: vec![],
        };
        let v = duhem_quine_obstruction(&theory, 3);
        assert!(v.holistic_obstruction, "DQ obstruction with auxiliaries");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_6__falsifiability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__falsifiability.rs bytes=3746 sha256=1c5e3ceace9bd7a480053204dcd5880bfca49cbbc1ede9aed04bceb8dc2a65e9

use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExperimentalContext {
    pub name: String,
    pub precision_level: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Prediction {
    pub context: String,
    pub predicted_outcome: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Observation {
    pub context: String,
    pub observed_outcome: String,
}

#[derive(Debug, Clone)]
pub struct Theory {
    pub name: String,
    pub predictions: Vec<Prediction>,
}

#[derive(Debug, Clone)]
pub struct FalsifiabilityVerdict {
    pub theory_name: String,
    pub is_falsifiable: bool,
    pub potential_falsifiers: Vec<Observation>,
    pub is_scientific: bool,
}

#[derive(Debug, Clone)]
pub struct DuhemQuineVerdict {
    pub theory_name: String,
    pub auxiliary_count: usize,
    pub holistic_obstruction: bool,
}

pub fn check_falsifiability(
    theory: &Theory,
    possible_observations: &[Observation],
) -> FalsifiabilityVerdict {
    let prediction_set: BTreeSet<(&str, &str)> = theory
        .predictions
        .iter()
        .map(|p| (p.context.as_str(), p.predicted_outcome.as_str()))
        .collect();

    let falsifiers: Vec<Observation> = possible_observations
        .iter()
        .filter(|obs| {
            prediction_set.iter().any(|(ctx, pred)| {
                *ctx == obs.context.as_str() && *pred != obs.observed_outcome.as_str()
            })
        })
        .cloned()
        .collect();

    let is_falsifiable = !falsifiers.is_empty();

    FalsifiabilityVerdict {
        theory_name: theory.name.clone(),
        is_falsifiable,
        potential_falsifiers: falsifiers,
        is_scientific: is_falsifiable,
    }
}

pub fn duhem_quine_obstruction(theory: &Theory, auxiliary_count: usize) -> DuhemQuineVerdict {
    DuhemQuineVerdict {
        theory_name: theory.name.clone(),
        auxiliary_count,
        holistic_obstruction: auxiliary_count > 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_falsifiable_theory() {
        let theory = Theory {
            name: "Newtonian Gravity".into(),
            predictions: vec![Prediction {
                context: "mercury_perihelion".into(),
                predicted_outcome: "classical_precession".into(),
            }],
        };
        let obs = vec![Observation {
            context: "mercury_perihelion".into(),
            observed_outcome: "anomalous_precession".into(),
        }];
        let v = check_falsifiability(&theory, &obs);
        assert!(v.is_scientific, "Newton is falsifiable (scientific)");
        assert_eq!(v.potential_falsifiers.len(), 1);
    }

    #[test]
    fn test_unfalsifiable_theory() {
        let theory = Theory {
            name: "Tautology".into(),
            predictions: vec![Prediction {
                context: "any".into(),
                predicted_outcome: "anything".into(),
            }],
        };
        let obs = vec![Observation {
            context: "any".into(),
            observed_outcome: "anything".into(),
        }];
        let v = check_falsifiability(&theory, &obs);
        assert!(
            !v.is_scientific,
            "Tautology is unfalsifiable (not scientific)"
        );
    }

    #[test]
    fn test_duhem_quine_obstruction() {
        let theory = Theory {
            name: "T".into(),
            predictions: vec![],
        };
        let v = duhem_quine_obstruction(&theory, 3);
        assert!(v.holistic_obstruction, "DQ obstruction with auxiliaries");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__falsifiability.rs
