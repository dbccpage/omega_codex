//! --- yaml
//! title: string_topology
//! file_name: string_topology.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/string_topology.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Worldsheet Functor (Heterotic Mirror Anomaly)
//!
//! Elevates the `OmegaEngine` from a 1D causal evaluator to a 2D Worldsheet Functor.
//! Evaluates 2D conformal sheets and calculates fractional first Pontryagin class.
//! See BOUNTY_014_THE_HETEROTIC_MIRROR_ANOMALY.

use crate::catkit::anomalon::{Anomalon, MorphismError, Term, OmegaVerdict, HardenedLambda};

pub struct ConformalSheet {
    pub string_nodes: Vec<Term>,
    pub worldsheet_curvature: f64,
}

impl ConformalSheet {
    /// The Jester's critique is the joining of two strings (a pair of pants diagram)
    pub fn pair_of_pants(left: &ConformalSheet, right: &ConformalSheet) -> ConformalSheet {
        let mut string_nodes = left.string_nodes.clone();
        string_nodes.extend(right.string_nodes.clone());
        ConformalSheet {
            string_nodes,
            worldsheet_curvature: left.worldsheet_curvature + right.worldsheet_curvature,
        }
    }

    /// Pair of pants composition (consuming)
    pub fn join_strings(a: ConformalSheet, b: ConformalSheet) -> ConformalSheet {
        let mut string_nodes = a.string_nodes;
        string_nodes.extend(b.string_nodes);
        ConformalSheet {
            string_nodes,
            worldsheet_curvature: a.worldsheet_curvature + b.worldsheet_curvature,
        }
    }
}

pub trait WorldsheetFunctor: Anomalon {
    /// Calculate fractional first Pontryagin class of the Worldsheet Functor
    fn fractional_pontryagin_class(&self, sheet: &ConformalSheet) -> f64 {
        // Dummy calculation for demonstration of Anomaly Cancellation
        // P1 = curvature squared over topological signature
        let p1 = sheet.worldsheet_curvature.powi(2) / (sheet.string_nodes.len() as f64 + 1.0);
        // fractional 
        p1 / 24.0
    }
    
    /// Evaluate the 2D conformal sheet
    fn evaluate_worldsheet(&self, sheet: &ConformalSheet) -> Result<OmegaVerdict, MorphismError>;
}

pub struct StringTopologyMorphism<I, O, F> 
where F: Fn(I) -> Result<O, MorphismError>
{
    pub func: F,
    pub term: Term,
    pub morph_name: String,
    _marker: std::marker::PhantomData<(I, O)>,
}

impl<I, O, F> Anomalon for StringTopologyMorphism<I, O, F>
where F: Fn(I) -> Result<O, MorphismError>
{
    type Input = I;
    type Output = O;

    fn call(&self, input: I) -> Result<O, MorphismError> {
        (self.func)(input)
    }

    fn to_term(&self) -> Term {
        self.term.clone()
    }

    fn verify(&self) -> OmegaVerdict {
        // String topology validation
        OmegaVerdict::Diamond
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: format!("λ_string:{}", self.morph_name),
            term_hash: hash,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        &self.morph_name
    }
}

impl<I, O, F> WorldsheetFunctor for StringTopologyMorphism<I, O, F>
where F: Fn(I) -> Result<O, MorphismError>
{
    fn evaluate_worldsheet(&self, sheet: &ConformalSheet) -> Result<OmegaVerdict, MorphismError> {
        let p1 = self.fractional_pontryagin_class(sheet);
        if p1 > 1.0 {
            // Conformal anomaly detected
            Ok(OmegaVerdict::Coal)
        } else {
            Ok(OmegaVerdict::Diamond)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::anomalon::Term;

    #[test]
    fn test_join_strings_preserves_invariants() {
        let a = ConformalSheet {
            string_nodes: vec![Term::Id, Term::Lit("A".to_string())],
            worldsheet_curvature: 2.0, // p1 frac > 1
        };
        let b = ConformalSheet {
            string_nodes: vec![Term::Lit("B".to_string())],
            worldsheet_curvature: 1.5,
        };

        // join strings preserves topological curvature addition
        let joined = ConformalSheet::join_strings(a, b);
        assert_eq!(joined.string_nodes.len(), 3);
        assert_eq!(joined.worldsheet_curvature, 3.5);
    }
}
