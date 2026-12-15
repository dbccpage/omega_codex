
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExistentialState {
    pub name: String,
    pub coordinates: Vec<i64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Valuation {
    Affirmed,
    Rejected,
    Indifferent,
}

#[derive(Debug, Clone)]
pub struct TemporalFlow {
    pub successor: BTreeMap<ExistentialState, ExistentialState>,
    pub period: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct ValuationSection {
    pub assignments: BTreeMap<ExistentialState, Valuation>,
}

#[derive(Debug, Clone)]
pub struct RecurrenceVerdict {
    pub is_periodic: bool,
    pub period: Option<usize>,
    pub ubermensch_exists: bool,
    pub h1_obstruction: f64,
    pub nihilistic_states: usize,
}

impl TemporalFlow {
    pub fn step(&self, state: &ExistentialState) -> Option<&ExistentialState> {
        self.successor.get(state)
    }

    pub fn detect_period(&self, start: &ExistentialState) -> Option<usize> {
        let max_steps = self.successor.len();
        (1..=max_steps)
            .try_fold(start, |current, step| {
                match self.successor.get(current) {
                    Some(next) => match next == start {
                        true => Err(step), // Found period
                        false => Ok(next), // Continue
                    },
                    None => Err(0), // Dead end, no period
                }
            })
            .err()
            .filter(|&p| p > 0)
    }

    pub fn fixed_points(&self) -> Vec<ExistentialState> {
        self.successor
            .iter()
            .filter(|(k, v)| *k == *v)
            .map(|(k, _)| k.clone())
            .collect()
    }
}

impl ValuationSection {
    pub fn affirmed_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Affirmed)
            .count()
    }

    pub fn rejected_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Rejected)
            .count()
    }

    pub fn has_global_affirmation(&self) -> bool {
        self.assignments.values().all(|v| *v == Valuation::Affirmed)
    }
}

pub fn analyze_recurrence(flow: &TemporalFlow, valuations: &ValuationSection) -> RecurrenceVerdict {
    let period = flow
        .successor
        .keys()
        .next()
        .and_then(|start| flow.detect_period(start));

    let is_periodic = period.is_some();

    let fixed = flow.fixed_points();
    let ubermensch_exists = fixed.iter().any(|fp| {
        valuations
            .assignments
            .get(fp)
            .map(|v| *v == Valuation::Affirmed)
            .unwrap_or(false)
    });

    let has_global = valuations.has_global_affirmation();
    let nihilistic = valuations.rejected_count();

    RecurrenceVerdict {
        is_periodic,
        period,
        ubermensch_exists,
        h1_obstruction: match has_global {
            true => 0.0,
            false => 1.0,
        },
        nihilistic_states: nihilistic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_flow() -> (TemporalFlow, Vec<ExistentialState>) {
        let states: Vec<ExistentialState> = (0..4)
            .map(|i| ExistentialState {
                name: format!("state_{}", i),
                coordinates: vec![i],
            })
            .collect();
        let successor: BTreeMap<ExistentialState, ExistentialState> = states
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), states[(i + 1) % states.len()].clone()))
            .collect();
        (
            TemporalFlow {
                successor,
                period: Some(4),
            },
            states,
        )
    }

    #[test]
    fn test_periodic_orbit_detected() {
        let (flow, states) = cycle_flow();
        let period = flow.detect_period(&states[0]);
        assert_eq!(period, Some(4), "Cycle of length 4 detected");
    }

    #[test]
    fn test_ubermensch_at_fixed_point() {
        let state = ExistentialState {
            name: "ubermensch".into(),
            coordinates: vec![0],
        };
        let flow = TemporalFlow {
            successor: [(state.clone(), state.clone())].into_iter().collect(),
            period: Some(1),
        };
        let valuations = ValuationSection {
            assignments: [(state.clone(), Valuation::Affirmed)].into_iter().collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.ubermensch_exists,
            "Übermensch exists at affirmed fixed point"
        );
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0: universal affirmation");
    }

    #[test]
    fn test_nihilistic_tear() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .enumerate()
                .map(|(i, s)| {
                    let v = match i % 2 == 0 {
                        true => Valuation::Affirmed,
                        false => Valuation::Rejected,
                    };
                    (s.clone(), v)
                })
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: nihilistic tear in the affirmation presheaf"
        );
        assert!(v.nihilistic_states > 0, "Nihilistic states exist");
    }

    #[test]
    fn test_no_fixed_point_no_ubermensch() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .map(|s| (s.clone(), Valuation::Affirmed))
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            !v.ubermensch_exists,
            "No fixed point in a pure cycle → no Übermensch"
        );
    }
}
