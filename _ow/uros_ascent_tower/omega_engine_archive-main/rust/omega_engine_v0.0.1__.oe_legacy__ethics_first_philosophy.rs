
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EthicalSubject {
    pub name: String,
    pub is_self: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Encounter {
    pub self_subject: EthicalSubject,
    pub other: EthicalSubject,
    pub demand_intensity: u64,
}

#[derive(Debug, Clone)]
pub struct TotalizationVerdict {
    pub is_totalizable: bool,
    pub demand_exceeds_categories: bool,
    pub h1_obstruction: f64,
    pub ethical_call_exists: bool,
}

pub fn analyze_encounter(encounter: &Encounter) -> TotalizationVerdict {
    let ontological_capacity: u64 = 100; // Finite categories have finite capacity

    let exceeds = encounter.demand_intensity > ontological_capacity;

    TotalizationVerdict {
        is_totalizable: !exceeds,
        demand_exceeds_categories: exceeds,
        h1_obstruction: match exceeds {
            true => 1.0,
            false => 0.0,
        },
        ethical_call_exists: true, // η always exists: the call precedes the answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_infinite_other_not_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "Other".into(),
                is_self: false,
            },
            demand_intensity: u64::MAX, // Infinite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            !v.is_totalizable,
            "The Other with infinite demand cannot be totalized"
        );
        assert!(
            v.demand_exceeds_categories,
            "Demand exceeds ontological categories"
        );
        assert!(v.h1_obstruction > 0.0, "H¹ > 0: totalization fails");
        assert!(v.ethical_call_exists, "η always exists");
    }

    #[test]
    fn test_finite_encounter_totalizable() {
        let encounter = Encounter {
            self_subject: EthicalSubject {
                name: "self".into(),
                is_self: true,
            },
            other: EthicalSubject {
                name: "acquaintance".into(),
                is_self: false,
            },
            demand_intensity: 50, // Finite demand
        };
        let v = analyze_encounter(&encounter);
        assert!(
            v.is_totalizable,
            "Finite demand can be ontologically captured"
        );
    }
}
