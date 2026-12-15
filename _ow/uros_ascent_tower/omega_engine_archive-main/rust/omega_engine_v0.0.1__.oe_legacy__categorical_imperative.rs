
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Maxim {
    pub situation: String,
    pub action: String,
    pub agent: String,
}

#[derive(Debug, Clone)]
pub struct UniversalizedWorld {
    pub maxim: Maxim,
    pub agent_count: usize,
    pub is_contradictory: bool,
    pub contradiction_type: Option<ContradictionType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContradictionType {
    Logical,
    Pragmatic,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MoralStatus {
    Permissible,
    Impermissible,
    Duty,
}

#[derive(Debug, Clone)]
pub struct CategoricalVerdict {
    pub maxim: Maxim,
    pub universalized: UniversalizedWorld,
    pub moral_status: MoralStatus,
    pub h1_tear: bool,
}

pub fn universalize(maxim: &Maxim, agent_count: usize) -> UniversalizedWorld {
    let (is_contradictory, contradiction_type) = match maxim.action.as_str() {
        "lie" | "break_promise" | "false_promise" => {
            (true, Some(ContradictionType::Logical))
        }
        "steal" | "cheat" => {
            (true, Some(ContradictionType::Logical))
        }
        "never_help" | "cultivate_no_talents" => {
            (true, Some(ContradictionType::Pragmatic))
        }
        _ => {
            (false, None)
        }
    };

    UniversalizedWorld {
        maxim: maxim.clone(),
        agent_count,
        is_contradictory,
        contradiction_type,
    }
}

pub fn categorical_imperative(maxim: &Maxim) -> CategoricalVerdict {
    let universalized = universalize(maxim, 1_000_000);
    let moral_status = match universalized.is_contradictory {
        true => MoralStatus::Impermissible,
        false => MoralStatus::Permissible,
    };
    let h1_tear = universalized.is_contradictory;

    CategoricalVerdict {
        maxim: maxim.clone(),
        universalized,
        moral_status,
        h1_tear,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lying_fails_universalizability() {
        let m = Maxim {
            situation: "need_money".into(),
            action: "false_promise".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Impermissible,
            "False promising is impermissible"
        );
        assert!(
            v.h1_tear,
            "H¹ tear: universalized false promises collapse assertion"
        );
    }

    #[test]
    fn test_honesty_passes() {
        let m = Maxim {
            situation: "any".into(),
            action: "tell_truth".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(
            v.moral_status,
            MoralStatus::Permissible,
            "Truth-telling is universalizable"
        );
        assert!(!v.h1_tear);
    }

    #[test]
    fn test_never_help_pragmatic_contradiction() {
        let m = Maxim {
            situation: "others_in_need".into(),
            action: "never_help".into(),
            agent: "agent".into(),
        };
        let v = categorical_imperative(&m);
        assert_eq!(v.moral_status, MoralStatus::Impermissible);
        assert_eq!(
            v.universalized.contradiction_type,
            Some(ContradictionType::Pragmatic)
        );
    }
}
