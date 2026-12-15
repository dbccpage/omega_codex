
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Phenomenon {
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependence {
    pub from: Phenomenon,
    pub to: Phenomenon,
}

#[derive(Debug, Clone)]
pub struct DependentOrigination {
    pub phenomena: Vec<Phenomenon>,
    pub dependencies: Vec<Dependence>,
}

#[derive(Debug, Clone)]
pub struct SunyataVerdict {
    pub phenomenon: Phenomenon,
    pub identity_factors: bool,
    pub mediators: Vec<Phenomenon>,
    pub is_empty: bool,
}

#[derive(Debug, Clone)]
pub struct GlobalSunyataVerdict {
    pub universal_emptiness: bool,
    pub svabhava_candidates: Vec<Phenomenon>,
    pub total_phenomena: usize,
}

pub fn check_sunyata(category: &DependentOrigination, phenomenon: &Phenomenon) -> SunyataVerdict {
    let mediators: Vec<Phenomenon> = category
        .phenomena
        .iter()
        .filter(|b| *b != phenomenon)
        .filter(|b| {
            let a_to_b = category
                .dependencies
                .iter()
                .any(|d| d.from == *phenomenon && d.to == **b);
            let b_to_a = category
                .dependencies
                .iter()
                .any(|d| d.from == **b && d.to == *phenomenon);
            a_to_b && b_to_a
        })
        .cloned()
        .collect();

    let factors = !mediators.is_empty();

    SunyataVerdict {
        phenomenon: phenomenon.clone(),
        identity_factors: factors,
        mediators,
        is_empty: factors, // Empty iff identity factors
    }
}

pub fn verify_universal_emptiness(category: &DependentOrigination) -> GlobalSunyataVerdict {
    let verdicts: Vec<SunyataVerdict> = category
        .phenomena
        .iter()
        .map(|p| check_sunyata(category, p))
        .collect();

    let svabhava: Vec<Phenomenon> = verdicts
        .iter()
        .filter(|v| !v.is_empty)
        .map(|v| v.phenomenon.clone())
        .collect();

    GlobalSunyataVerdict {
        universal_emptiness: svabhava.is_empty(),
        svabhava_candidates: svabhava,
        total_phenomena: category.phenomena.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mutual_dependence_category() -> DependentOrigination {
        let a = Phenomenon {
            name: "fire".into(),
        };
        let b = Phenomenon {
            name: "fuel".into(),
        };
        let c = Phenomenon {
            name: "heat".into(),
        };
        DependentOrigination {
            phenomena: vec![a.clone(), b.clone(), c.clone()],
            dependencies: vec![
                Dependence {
                    from: a.clone(),
                    to: b.clone(),
                }, // fire depends on fuel
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // fuel depends on fire
                Dependence {
                    from: a.clone(),
                    to: c.clone(),
                }, // fire depends on heat
                Dependence {
                    from: c.clone(),
                    to: a.clone(),
                }, // heat depends on fire
                Dependence {
                    from: b.clone(),
                    to: c.clone(),
                }, // fuel depends on heat
                Dependence {
                    from: c.clone(),
                    to: b.clone(),
                }, // heat depends on fuel
            ],
        }
    }

    #[test]
    fn test_universal_emptiness() {
        let cat = mutual_dependence_category();
        let v = verify_universal_emptiness(&cat);
        assert!(
            v.universal_emptiness,
            "All phenomena are empty (śūnya) in mutual dependence"
        );
        assert!(
            v.svabhava_candidates.is_empty(),
            "No phenomenon has inherent existence"
        );
    }

    #[test]
    fn test_isolated_phenomenon_has_svabhava() {
        let a = Phenomenon {
            name: "absolute".into(),
        };
        let b = Phenomenon {
            name: "relative".into(),
        };
        let cat = DependentOrigination {
            phenomena: vec![a.clone(), b.clone()],
            dependencies: vec![
                Dependence {
                    from: b.clone(),
                    to: a.clone(),
                }, // b depends on a
            ],
        };
        let v = verify_universal_emptiness(&cat);
        assert!(
            !v.universal_emptiness,
            "Isolated phenomenon has svabhāva (inherent existence)"
        );
        assert!(
            v.svabhava_candidates.contains(&a),
            "'absolute' has unfactored identity"
        );
    }
}
