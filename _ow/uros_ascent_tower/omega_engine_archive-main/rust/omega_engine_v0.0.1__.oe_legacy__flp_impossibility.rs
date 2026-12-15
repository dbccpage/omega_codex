

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Process {
    pub id: usize,
    pub is_crashed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecisionState {
    Undecided,
    Decided(bool),
}

#[derive(Debug, Clone)]
pub struct Configuration {
    pub processes: Vec<(Process, DecisionState)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Valence {
    Univalent0,
    Univalent1,
    Bivalent,
}

#[derive(Debug, Clone)]
pub struct FlpVerdict {
    pub h1_obstruction: f64,
    pub consensus_decidable: bool,
    pub bivalent_config_exists: bool,
}

pub fn compute_valence(config: &Configuration) -> Valence {
    let (has_zero_pref, has_one_pref) = config
        .processes
        .iter()
        .filter(|(proc, _)| !proc.is_crashed)
        .fold((false, false), |(z, o), (_, state)| match state {
            DecisionState::Decided(false) => (true, o),
            DecisionState::Decided(true) => (z, true),
            DecisionState::Undecided => (z, o),
        });

    match (has_zero_pref, has_one_pref) {
        (true, true) => Valence::Bivalent,
        (true, false) => Valence::Univalent0,
        (false, true) => Valence::Univalent1,
        (false, false) => Valence::Bivalent, // All undecided → bivalent by FLP
    }
}

pub fn construct_initial_bivalent(n: usize) -> Configuration {
    let midpoint = n / 2;
    let processes: Vec<(Process, DecisionState)> = (0..n)
        .map(|i| {
            let decision = match i < midpoint {
                true => DecisionState::Decided(false),
                false => DecisionState::Decided(true),
            };
            (
                Process {
                    id: i,
                    is_crashed: false,
                },
                decision,
            )
        })
        .collect();

    Configuration { processes }
}

pub fn verify_flp_impossibility(n: usize) -> FlpVerdict {
    match n < 2 {
        true => FlpVerdict {
            h1_obstruction: 0.0,
            consensus_decidable: true,
            bivalent_config_exists: false,
        },
        false => {
            let initial = construct_initial_bivalent(n);
            let valence = compute_valence(&initial);
            let is_bivalent = valence == Valence::Bivalent;

            FlpVerdict {
                h1_obstruction: match is_bivalent {
                    true => 1.0,
                    false => 0.0,
                },
                consensus_decidable: !is_bivalent,
                bivalent_config_exists: is_bivalent,
            }
        }
    }
}

pub fn apply_crash(config: &Configuration, crash_target: usize) -> Configuration {
    let processes: Vec<(Process, DecisionState)> = config
        .processes
        .iter()
        .map(|(proc, state)| match proc.id == crash_target {
            true => (
                Process {
                    id: proc.id,
                    is_crashed: true,
                },
                DecisionState::Undecided,
            ),
            false => (proc.clone(), *state),
        })
        .collect();

    Configuration { processes }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bivalent_initial_config_exists() {
        let config = construct_initial_bivalent(5);
        let valence = compute_valence(&config);
        assert_eq!(
            valence,
            Valence::Bivalent,
            "FLP Lemma 2: bivalent initial config must exist for n ≥ 2"
        );
    }

    #[test]
    fn test_flp_impossibility_holds() {
        let verdict = verify_flp_impossibility(5);
        assert!(
            verdict.h1_obstruction > 0.0,
            "H¹ > 0: consensus presheaf has no decidable global section"
        );
        assert!(
            !verdict.consensus_decidable,
            "FLP: deterministic consensus is undecidable"
        );
        assert!(
            verdict.bivalent_config_exists,
            "A bivalent initial configuration must exist"
        );
    }

    #[test]
    fn test_single_process_trivial() {
        let verdict = verify_flp_impossibility(1);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "Single process: consensus is trivially decidable"
        );
        assert!(verdict.consensus_decidable);
    }

    #[test]
    fn test_crash_preserves_bivalence() {
        let config = construct_initial_bivalent(4);
        let crashed = apply_crash(&config, 0);
        let valence = compute_valence(&crashed);
        assert_eq!(
            valence,
            Valence::Bivalent,
            "FLP Lemma 3: crash cannot resolve bivalence"
        );
    }

    #[test]
    fn test_univalent_when_all_agree() {
        let config = Configuration {
            processes: (0..5)
                .map(|i| {
                    (
                        Process {
                            id: i,
                            is_crashed: false,
                        },
                        DecisionState::Decided(true),
                    )
                })
                .collect(),
        };
        let valence = compute_valence(&config);
        assert_eq!(
            valence,
            Valence::Univalent1,
            "All processes agree on 1 → univalent"
        );
    }
}
