// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__pbft_adversarial.rs bytes=8610 sha256=86c182f6dc6777b6533e7f99a9fd5552f139ddfd226ae5c842e4586d3d419446
//! --- yaml
//! title: pbft_adversarial
//! file_name: pbft_adversarial.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/pbft_adversarial.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Adversarial Cohomological Bounds
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 524 — PBFT as Adversarial Cohomological Bound
//!
//! **Theorem (Castro & Liskov, 1999):**
//! Byzantine fault tolerance requires $f < n/3$ faulty nodes. This is
//! the exact cohomological bound for section recoverability under
//! adversarial site corruption.
//!
//! **Topological Recast:**
//! In the Paxos/Raft sheaf model (Bounties 522-523), faulty nodes are
//! sites that submit **adversarial sections** — local states that may
//! contradict the protocol. The question is: how many adversarial
//! sections can the sheaf tolerate before gluing fails?
//!
//! **The Bound:** For $n$ total nodes and $f$ Byzantine (adversarial):
//! - A quorum must contain $\lfloor (n + f + 1) / 2 \rfloor$ nodes.
//! - For two quorums to share at least $f + 1$ honest nodes (enough to
//!   outvote $f$ adversaries in the overlap), we need $n \geq 3f + 1$.
//! - Therefore $f < n/3$ is the **exact** cohomological bound.
//!
//! ## Tower Bridges
//! ```text
//! down → Bounty 522 (Paxos: sheaf condition without adversaries)
//! down → Bounty 523 (Raft: simplified non-adversarial sheaf)
//! peer → Bounty 521 (CAP: impossibility framework)
//! peer → Bounty 527 (FLP: asynchronous impossibility)
//!  up  → Bounty 533 (Nakamoto: PoW as adversarial-resistant colimit)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A node in the Byzantine cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ByzantineNode {
    pub id: usize,
    pub is_faulty: bool,
}

/// A message from a node (may be adversarial if node is faulty).
#[derive(Debug, Clone, PartialEq)]
pub struct ByzantineMessage {
    pub sender: usize,
    pub value: i64,
    pub is_authentic: bool,
}

/// The PBFT phase in the three-phase protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PbftPhase {
    /// Pre-prepare: leader proposes a section.
    PrePrepare,
    /// Prepare: nodes verify the section and echo agreement.
    Prepare,
    /// Commit: nodes commit if they received 2f+1 prepares.
    Commit,
}

/// The verdict of Byzantine fault analysis.
#[derive(Debug, Clone)]
pub struct ByzantineVerdict {
    /// Total number of nodes.
    pub n: usize,
    /// Maximum tolerable Byzantine faults.
    pub f_max: usize,
    /// Actual number of faulty nodes.
    pub f_actual: usize,
    /// Is the system safe? (f_actual ≤ f_max)
    pub is_safe: bool,
    /// H¹ obstruction: magnitude of the adversarial tear.
    pub h1_obstruction: f64,
    /// Minimum quorum size needed.
    pub quorum_size: usize,
}

// ============================================================================
// The Cohomological Bound
// ============================================================================

/// Computes the maximum number of Byzantine faults tolerable for n nodes.
///
/// **Theorem:** $f_{max} = \lfloor (n - 1) / 3 \rfloor$.
///
/// This follows from the requirement that any two quorums of size
/// $\lceil (n + f + 1) / 2 \rceil$ must share at least $f + 1$ honest nodes.
/// Solving: $2 \cdot \text{quorum} - n \geq f + 1$, with $\text{quorum} =
/// \lceil (n + f + 1) / 2 \rceil$, yields $n \geq 3f + 1$.
pub fn max_byzantine_faults(n: usize) -> usize {
    match n {
        0 => 0,
        _ => (n - 1) / 3,
    }
}

/// Computes the minimum quorum size for PBFT with n nodes and f faults.
///
/// Quorum = ⌈(n + f + 1) / 2⌉ = 2f + 1 (when n = 3f + 1).
pub fn pbft_quorum_size(n: usize, f: usize) -> usize {
    (n + f + 1 + 1) / 2 // Ceiling division
}

/// Analyzes the Byzantine safety of a cluster.
///
/// **Theorem (Main Result):**
/// The PBFT presheaf maintains the sheaf condition (consensus safety)
/// if and only if $f_{actual} < n/3$. When $f_{actual} \geq n/3$,
/// the adversarial sections can outvote honest sections in the quorum
/// overlap, creating an irrecoverable $H^1$ tear.
pub fn analyze_byzantine_safety(nodes: &[ByzantineNode]) -> ByzantineVerdict {
    let n = nodes.len();
    let f_actual = nodes.iter().filter(|node| node.is_faulty).count();
    let f_max = max_byzantine_faults(n);
    let is_safe = f_actual <= f_max;

    let h1 = match is_safe {
        true => 0.0,
        false => (f_actual - f_max) as f64,
    };

    ByzantineVerdict {
        n,
        f_max,
        f_actual,
        is_safe,
        h1_obstruction: h1,
        quorum_size: pbft_quorum_size(n, f_max),
    }
}

/// Simulates the PBFT prepare phase: counting matching messages.
///
/// A node commits if it receives ≥ 2f+1 matching prepare messages from
/// distinct nodes (including its own). This ensures that even if f nodes
/// send adversarial (conflicting) messages, the honest majority prevails.
pub fn prepare_phase_consensus(
    messages: &[ByzantineMessage],
    proposed_value: i64,
    f: usize,
) -> bool {
    let matching_count = messages
        .iter()
        .filter(|msg| msg.value == proposed_value && msg.is_authentic)
        .count();
    matching_count >= 2 * f + 1
}

/// Verifies the overlap theorem for Byzantine quorums.
///
/// **Theorem:** Any two PBFT quorums Q1, Q2 of size ≥ 2f+1 share at
/// least f+1 nodes. Since at most f are faulty, the overlap contains
/// at least 1 honest node — enough to detect conflicting sections.
pub fn verify_quorum_overlap(n: usize, f: usize) -> bool {
    let quorum = pbft_quorum_size(n, f);
    // Pigeonhole: |Q1 ∩ Q2| ≥ |Q1| + |Q2| - n ≥ 2(2f+1) - n
    let min_overlap = match 2 * quorum > n {
        true => 2 * quorum - n,
        false => 0,
    };
    // Must have at least f+1 in overlap to outvote adversaries
    min_overlap >= f + 1
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn cluster(n: usize, f: usize) -> Vec<ByzantineNode> {
        (0..n)
            .map(|i| ByzantineNode {
                id: i,
                is_faulty: i < f,
            })
            .collect()
    }

    #[test]
    fn test_max_faults_formula() {
        assert_eq!(max_byzantine_faults(4), 1, "n=4: tolerate 1 fault");
        assert_eq!(max_byzantine_faults(7), 2, "n=7: tolerate 2 faults");
        assert_eq!(max_byzantine_faults(10), 3, "n=10: tolerate 3 faults");
        assert_eq!(
            max_byzantine_faults(3),
            0,
            "n=3: cannot tolerate any faults"
        );
    }

    #[test]
    fn test_safe_cluster() {
        let nodes = cluster(7, 2); // 2 faulty out of 7 → f < n/3
        let verdict = analyze_byzantine_safety(&nodes);
        assert!(verdict.is_safe, "2 faults in 7 nodes: safe");
        assert_eq!(verdict.h1_obstruction, 0.0, "H¹ = 0: sheaf condition holds");
    }

    #[test]
    fn test_unsafe_cluster() {
        let nodes = cluster(7, 3); // 3 faulty out of 7 → f ≥ n/3
        let verdict = analyze_byzantine_safety(&nodes);
        assert!(!verdict.is_safe, "3 faults in 7 nodes: UNSAFE");
        assert!(verdict.h1_obstruction > 0.0, "H¹ > 0: adversarial tear");
    }

    #[test]
    fn test_prepare_phase_with_honest_majority() {
        let messages: Vec<ByzantineMessage> = (0..7)
            .map(|i| ByzantineMessage {
                sender: i,
                value: match i < 2 {
                    true => 999,
                    false => 42,
                }, // 2 adversarial
                is_authentic: i >= 2,
            })
            .collect();
        assert!(
            prepare_phase_consensus(&messages, 42, 2),
            "5 honest prepares ≥ 2f+1=5: consensus reached"
        );
    }

    #[test]
    fn test_quorum_overlap_theorem() {
        assert!(verify_quorum_overlap(4, 1), "n=4, f=1: overlap ≥ f+1");
        assert!(verify_quorum_overlap(7, 2), "n=7, f=2: overlap ≥ f+1");
        assert!(verify_quorum_overlap(10, 3), "n=10, f=3: overlap ≥ f+1");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__pbft_adversarial.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pbft_adversarial.rs bytes=4119 sha256=be35d4b19dfbb96dcb646f806963e04396a86683df789eb049f7a6fbb8215159


#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ByzantineNode {
    pub id: usize,
    pub is_faulty: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ByzantineMessage {
    pub sender: usize,
    pub value: i64,
    pub is_authentic: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PbftPhase {
    PrePrepare,
    Prepare,
    Commit,
}

#[derive(Debug, Clone)]
pub struct ByzantineVerdict {
    pub n: usize,
    pub f_max: usize,
    pub f_actual: usize,
    pub is_safe: bool,
    pub h1_obstruction: f64,
    pub quorum_size: usize,
}

pub fn max_byzantine_faults(n: usize) -> usize {
    match n {
        0 => 0,
        _ => (n - 1) / 3,
    }
}

pub fn pbft_quorum_size(n: usize, f: usize) -> usize {
    (n + f + 1 + 1) / 2 // Ceiling division
}

pub fn analyze_byzantine_safety(nodes: &[ByzantineNode]) -> ByzantineVerdict {
    let n = nodes.len();
    let f_actual = nodes.iter().filter(|node| node.is_faulty).count();
    let f_max = max_byzantine_faults(n);
    let is_safe = f_actual <= f_max;

    let h1 = match is_safe {
        true => 0.0,
        false => (f_actual - f_max) as f64,
    };

    ByzantineVerdict {
        n,
        f_max,
        f_actual,
        is_safe,
        h1_obstruction: h1,
        quorum_size: pbft_quorum_size(n, f_max),
    }
}

pub fn prepare_phase_consensus(
    messages: &[ByzantineMessage],
    proposed_value: i64,
    f: usize,
) -> bool {
    let matching_count = messages
        .iter()
        .filter(|msg| msg.value == proposed_value && msg.is_authentic)
        .count();
    matching_count >= 2 * f + 1
}

pub fn verify_quorum_overlap(n: usize, f: usize) -> bool {
    let quorum = pbft_quorum_size(n, f);
    let min_overlap = match 2 * quorum > n {
        true => 2 * quorum - n,
        false => 0,
    };
    min_overlap >= f + 1
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cluster(n: usize, f: usize) -> Vec<ByzantineNode> {
        (0..n)
            .map(|i| ByzantineNode {
                id: i,
                is_faulty: i < f,
            })
            .collect()
    }

    #[test]
    fn test_max_faults_formula() {
        assert_eq!(max_byzantine_faults(4), 1, "n=4: tolerate 1 fault");
        assert_eq!(max_byzantine_faults(7), 2, "n=7: tolerate 2 faults");
        assert_eq!(max_byzantine_faults(10), 3, "n=10: tolerate 3 faults");
        assert_eq!(
            max_byzantine_faults(3),
            0,
            "n=3: cannot tolerate any faults"
        );
    }

    #[test]
    fn test_safe_cluster() {
        let nodes = cluster(7, 2); // 2 faulty out of 7 → f < n/3
        let verdict = analyze_byzantine_safety(&nodes);
        assert!(verdict.is_safe, "2 faults in 7 nodes: safe");
        assert_eq!(verdict.h1_obstruction, 0.0, "H¹ = 0: sheaf condition holds");
    }

    #[test]
    fn test_unsafe_cluster() {
        let nodes = cluster(7, 3); // 3 faulty out of 7 → f ≥ n/3
        let verdict = analyze_byzantine_safety(&nodes);
        assert!(!verdict.is_safe, "3 faults in 7 nodes: UNSAFE");
        assert!(verdict.h1_obstruction > 0.0, "H¹ > 0: adversarial tear");
    }

    #[test]
    fn test_prepare_phase_with_honest_majority() {
        let messages: Vec<ByzantineMessage> = (0..7)
            .map(|i| ByzantineMessage {
                sender: i,
                value: match i < 2 {
                    true => 999,
                    false => 42,
                }, // 2 adversarial
                is_authentic: i >= 2,
            })
            .collect();
        assert!(
            prepare_phase_consensus(&messages, 42, 2),
            "5 honest prepares ≥ 2f+1=5: consensus reached"
        );
    }

    #[test]
    fn test_quorum_overlap_theorem() {
        assert!(verify_quorum_overlap(4, 1), "n=4, f=1: overlap ≥ f+1");
        assert!(verify_quorum_overlap(7, 2), "n=7, f=2: overlap ≥ f+1");
        assert!(verify_quorum_overlap(10, 3), "n=10, f=3: overlap ≥ f+1");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pbft_adversarial.rs
