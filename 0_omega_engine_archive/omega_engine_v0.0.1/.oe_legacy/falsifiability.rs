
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
