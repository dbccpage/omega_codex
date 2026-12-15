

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
