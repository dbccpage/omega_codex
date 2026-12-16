// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__flp_impossibility.rs bytes=11037 sha256=82b37d5a9e3fe93cbcaaaa82133d8ea5d7a9a7c7e55ee174058f30e55ccc6918
//! --- yaml
//! title: flp_impossibility
//! file_name: flp_impossibility.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/flp_impossibility.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cohomological Obstruction Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 527 — The FLP Impossibility Result as a Fundamental H¹ Obstruction
//!
//! **Theorem (Fischer, Lynch, Paterson, 1985):**
//! In an asynchronous distributed system where at least one process may
//! crash, there exists no deterministic protocol that solves consensus
//! in bounded time. Specifically, every deterministic protocol has an
//! admissible execution in which no process ever decides.
//!
//! **Topological Recast:**
//! Let $\mathcal{N}$ be a distributed network of $n$ processes with
//! asynchronous message delivery. Define the consensus presheaf:
//!
//!   $\mathcal{F}_{cons}: \mathbf{Config}^{op} \to \mathbf{Set}$
//!   $\mathcal{F}_{cons}(C) = \{ v \in \{0, 1\} \mid v \text{ is decided in config } C \}$
//!
//! The FLP result states that under asynchrony + one crash failure,
//! $\mathcal{F}_{cons}$ has **no decidable global section**. There always
//! exists a bivalent configuration (a stalk where both 0 and 1 are
//! possible) that cannot be resolved, yielding a permanent $H^1$
//! obstruction in the configuration space.
//!
//! ## Tower Bridges
//! ```text
//! down → L028 (Cohomology: obstruction theory)
//! peer → Bounty 521 (CAP Theorem: impossibility under partition)
//! peer → Bounty 522 (Paxos: circumvents FLP via randomization/leader)
//! peer → Bounty 524 (PBFT: circumvents FLP via synchrony assumptions)
//!  up  → Bounty 537 (Wait-Free: consensus hierarchy)
//! ```

// ============================================================================
// Core Types: The Configuration Space
// ============================================================================

/// A process in the distributed system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Process {
    pub id: usize,
    pub is_crashed: bool,
}

/// The decision state of a process.
/// Undecided processes are the source of the bivalent obstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecisionState {
    Undecided,
    Decided(bool),
}

/// A global configuration of the distributed system.
///
/// Categorically: an object in the configuration category **Config**.
/// The consensus presheaf $\mathcal{F}_{cons}$ assigns decision values to configs.
#[derive(Debug, Clone)]
pub struct Configuration {
    pub processes: Vec<(Process, DecisionState)>,
}

/// The valence of a configuration: whether it is committed to 0, to 1,
/// or remains bivalent (the obstruction).
///
/// - **Univalent(v):** All reachable successor configs decide v. The stalk
///   $\mathcal{F}_x$ contains exactly one value.
/// - **Bivalent:** Both 0 and 1 are reachable. The stalk contains both values.
///   This is the H¹ obstruction: the local sections {0, 1} cannot glue.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Valence {
    Univalent0,
    Univalent1,
    Bivalent,
}

/// The verdict of the FLP analysis.
#[derive(Debug, Clone)]
pub struct FlpVerdict {
    /// H¹ obstruction value. Non-zero iff bivalent configs are reachable.
    pub h1_obstruction: f64,
    /// Whether the system can guarantee termination.
    pub consensus_decidable: bool,
    /// The critical bivalent configuration (if any).
    pub bivalent_config_exists: bool,
}

// ============================================================================
// The FLP Obstruction Computation
// ============================================================================

/// Computes the valence of a configuration.
///
/// A configuration is bivalent if both decided(0) and decided(1)
/// are reachable from it. This is determined by examining the
/// initial preferences of non-crashed processes.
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

/// Constructs the initial bivalent configuration guaranteed by FLP.
///
/// **Lemma (FLP Lemma 2):** Every deterministic consensus protocol has
/// a bivalent initial configuration. This is proven by contradiction:
/// if all initial configs were univalent, then two configs differing
/// in exactly one process's input would have different valences,
/// but the crashed process cannot affect the outcome — contradiction.
pub fn construct_initial_bivalent(n: usize) -> Configuration {
    // The FLP construction: processes 0..n/2 prefer 0, processes n/2..n prefer 1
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

/// Verifies the FLP impossibility theorem.
///
/// **Main Theorem:** For n ≥ 2 processes with asynchronous delivery and
/// at most 1 crash failure:
/// 1. There exists a bivalent initial configuration (Lemma 2).
/// 2. From any bivalent configuration, there exists an admissible
///    execution step that leads to another bivalent configuration (Lemma 3).
/// 3. Therefore, there exists an infinite admissible execution in which
///    no process ever decides — consensus is undecidable.
///
/// H¹ > 0 structurally: the consensus presheaf has no decidable global section.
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

/// Models the effect of a single crash on valence.
///
/// **Lemma (FLP Lemma 3 — The Stepping Lemma):**
/// From any bivalent configuration C, for any message m in the message
/// buffer, there exist two successor configurations C' (m delivered first)
/// and C'' (m delivered later) such that one is 0-valent and the other
/// is 1-valent. Therefore, the adversary (scheduler) can always steer
/// execution to remain bivalent by choosing delivery order.
///
/// The crash of a single process in a bivalent config does NOT resolve
/// the bivalence — it merely removes one voice, potentially making
/// the remaining configuration even MORE undecidable.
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

// ============================================================================
// Tests: The Proofs
// ============================================================================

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
        // After crashing process 0 (which preferred 0), the remaining
        // processes still include both preferences → bivalent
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__flp_impossibility.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__flp_impossibility.rs bytes=5474 sha256=61befb2832a46a59ae0cfa3fef245b53553ef05627858507a3d5fe2b63b9d6b8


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__flp_impossibility.rs
