
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Distribution {
    pub probs: Vec<f64>,
}

impl Distribution {
    #[must_use]
    pub fn new(probs: Vec<f64>) -> Self {
        let sum: f64 = probs.iter().sum();
        let normalized = probs.iter().map(|p| p / sum).collect();
        Self { probs: normalized }
    }

    #[must_use]
    pub fn uniform(n: usize) -> Self {
        let p = 1.0 / n as f64;
        Self { probs: vec![p; n] }
    }

    #[must_use]
    pub fn support_size(&self) -> usize {
        self.probs.len()
    }

    #[must_use]
    pub fn is_valid(&self) -> bool {
        let sum: f64 = self.probs.iter().sum();
        let all_non_negative = self.probs.iter().all(|&p| p >= 0.0);
        all_non_negative && (sum - 1.0).abs() < 1e-10
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JointDistribution {
    pub probs: Vec<Vec<f64>>,
    pub dim_x: usize,
    pub dim_y: usize,
}

impl JointDistribution {
    #[must_use]
    pub fn new(probs: Vec<Vec<f64>>) -> Option<Self> {
        let dim_x = probs.len();
        let dim_y = probs.first().map_or(0, |row| row.len());
        let all_same_width = probs.iter().all(|row| row.len() == dim_y);

        (!probs.is_empty() && dim_y > 0 && all_same_width).then(|| {
            let sum: f64 = probs.iter().flat_map(|row| row.iter()).sum();
            let normalized: Vec<Vec<f64>> = probs
                .iter()
                .map(|row| row.iter().map(|p| p / sum).collect())
                .collect();
            Self {
                probs: normalized,
                dim_x,
                dim_y,
            }
        })
    }

    #[must_use]
    pub fn marginal_x(&self) -> Distribution {
        let probs: Vec<f64> = self.probs.iter().map(|row| row.iter().sum()).collect();
        Distribution::new(probs)
    }

    #[must_use]
    pub fn marginal_y(&self) -> Distribution {
        let probs: Vec<f64> = (0..self.dim_y)
            .map(|j| self.probs.iter().map(|row| row[j]).sum())
            .collect();
        Distribution::new(probs)
    }

    #[must_use]
    pub fn conditional_x_given_y(&self, y: usize) -> Option<Distribution> {
        (y < self.dim_y).then(|| {
            let col_sum: f64 = self.probs.iter().map(|row| row[y]).sum();
            let probs: Vec<f64> = self
                .probs
                .iter()
                .map(|row| row[y] / col_sum.max(1e-15))
                .collect();
            Distribution::new(probs)
        })
    }

    #[must_use]
    pub fn conditional_y_given_x(&self, x: usize) -> Option<Distribution> {
        (x < self.dim_x).then(|| {
            let row_sum: f64 = self.probs[x].iter().sum();
            let probs: Vec<f64> = self.probs[x]
                .iter()
                .map(|p| p / row_sum.max(1e-15))
                .collect();
            Distribution::new(probs)
        })
    }
}

#[must_use]
pub fn shannon_entropy(dist: &Distribution) -> f64 {
    dist.probs
        .iter()
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.log2())
        .sum()
}

#[must_use]
pub fn shannon_entropy_nats(dist: &Distribution) -> f64 {
    dist.probs
        .iter()
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.ln())
        .sum()
}

#[must_use]
pub fn max_entropy(n: usize) -> f64 {
    (n as f64).log2()
}

#[must_use]
pub fn binary_entropy(p: f64) -> f64 {
    match (p <= 1e-15, p >= 1.0 - 1e-15) {
        (true, _) | (_, true) => 0.0,
        _ => -p * p.log2() - (1.0 - p) * (1.0 - p).log2(),
    }
}

#[must_use]
pub fn joint_entropy(joint: &JointDistribution) -> f64 {
    joint
        .probs
        .iter()
        .flat_map(|row| row.iter())
        .filter(|&&p| p > 1e-15)
        .map(|&p| -p * p.log2())
        .sum()
}

#[must_use]
pub fn conditional_entropy(joint: &JointDistribution) -> f64 {
    let h_xy = joint_entropy(joint);
    let h_y = shannon_entropy(&joint.marginal_y());
    h_xy - h_y
}

#[must_use]
pub fn conditional_entropy_yx(joint: &JointDistribution) -> f64 {
    let h_xy = joint_entropy(joint);
    let h_x = shannon_entropy(&joint.marginal_x());
    h_xy - h_x
}

#[must_use]
pub fn mutual_information(joint: &JointDistribution) -> f64 {
    let h_x = shannon_entropy(&joint.marginal_x());
    let h_x_given_y = conditional_entropy(joint);
    h_x - h_x_given_y
}

#[must_use]
pub fn normalized_mutual_info(joint: &JointDistribution) -> f64 {
    let mi = mutual_information(joint);
    let h_x = shannon_entropy(&joint.marginal_x());
    let h_y = shannon_entropy(&joint.marginal_y());
    let min_h = h_x.min(h_y);
    (min_h > 1e-15).then(|| mi / min_h).unwrap_or(0.0)
}

#[must_use]
pub fn kl_divergence(p: &Distribution, q: &Distribution) -> f64 {
    (p.probs.len() == q.probs.len())
        .then(|| {
            p.probs
                .iter()
                .zip(q.probs.iter())
                .filter(|(&pi, _)| pi > 1e-15)
                .map(|(&pi, &qi)| {
                    (qi > 1e-15)
                        .then(|| pi * (pi / qi).log2())
                        .unwrap_or(f64::INFINITY)
                })
                .sum()
        })
        .unwrap_or(f64::INFINITY)
}

#[must_use]
pub fn jensen_shannon_divergence(p: &Distribution, q: &Distribution) -> f64 {
    (p.probs.len() == q.probs.len())
        .then(|| {
            let m_probs: Vec<f64> = p
                .probs
                .iter()
                .zip(q.probs.iter())
                .map(|(&pi, &qi)| 0.5 * (pi + qi))
                .collect();
            let m = Distribution { probs: m_probs };
            0.5 * kl_divergence(p, &m) + 0.5 * kl_divergence(q, &m)
        })
        .unwrap_or(f64::INFINITY)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Channel {
    pub transition: Vec<Vec<f64>>,
    pub input_size: usize,
    pub output_size: usize,
}

impl Channel {
    #[must_use]
    pub fn new(transition: Vec<Vec<f64>>) -> Option<Self> {
        let input_size = transition.len();
        let output_size = transition.first().map_or(0, |row| row.len());
        let valid = transition
            .iter()
            .all(|row| row.len() == output_size && (row.iter().sum::<f64>() - 1.0).abs() < 1e-10);

        (input_size > 0 && output_size > 0 && valid).then(|| Self {
            transition,
            input_size,
            output_size,
        })
    }

    #[must_use]
    pub fn binary_symmetric(p: f64) -> Self {
        Self {
            transition: vec![vec![1.0 - p, p], vec![p, 1.0 - p]],
            input_size: 2,
            output_size: 2,
        }
    }

    #[must_use]
    pub fn binary_erasure(e: f64) -> Self {
        Self {
            transition: vec![vec![1.0 - e, 0.0, e], vec![0.0, 1.0 - e, e]],
            input_size: 2,
            output_size: 3,
        }
    }

    #[must_use]
    pub fn output_distribution(&self, input: &Distribution) -> Distribution {
        let probs: Vec<f64> = (0..self.output_size)
            .map(|j| {
                input
                    .probs
                    .iter()
                    .enumerate()
                    .map(|(i, &px)| px * self.transition[i][j])
                    .sum()
            })
            .collect();
        Distribution::new(probs)
    }

    #[must_use]
    pub fn joint_distribution(&self, input: &Distribution) -> JointDistribution {
        let probs: Vec<Vec<f64>> = input
            .probs
            .iter()
            .enumerate()
            .map(|(i, &px)| {
                self.transition[i]
                    .iter()
                    .map(|&py_given_x| px * py_given_x)
                    .collect()
            })
            .collect();
        JointDistribution {
            probs,
            dim_x: self.input_size,
            dim_y: self.output_size,
        }
    }

    #[must_use]
    pub fn mutual_info_for_input(&self, input: &Distribution) -> f64 {
        let joint = self.joint_distribution(input);
        mutual_information(&joint)
    }
}

#[must_use]
pub fn bsc_capacity(p: f64) -> f64 {
    1.0 - binary_entropy(p)
}

#[must_use]
pub fn bec_capacity(e: f64) -> f64 {
    1.0 - e
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DataProcessingVerdict {
    pub original_mi: f64,
    pub processed_mi: f64,
    pub inequality_holds: bool,
    pub information_lost: f64,
}

pub fn verify_data_processing(
    joint: &JointDistribution,
    f: &[usize],
) -> Option<DataProcessingVerdict> {
    (f.len() == joint.dim_y).then(|| {
        let original_mi = mutual_information(joint);

        let new_dim_y = f.iter().copied().max().map_or(0, |m| m + 1);
        let new_probs: Vec<Vec<f64>> = joint
            .probs
            .iter()
            .map(|row| {
                let mut new_row = vec![0.0; new_dim_y];
                row.iter()
                    .enumerate()
                    .for_each(|(j, &p)| new_row[f[j]] += p);
                new_row
            })
            .collect();

        let new_joint = JointDistribution {
            probs: new_probs,
            dim_x: joint.dim_x,
            dim_y: new_dim_y,
        };
        let processed_mi = mutual_information(&new_joint);

        DataProcessingVerdict {
            original_mi,
            processed_mi,
            inequality_holds: original_mi >= processed_mi - 1e-10,
            information_lost: original_mi - processed_mi,
        }
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FanoVerdict {
    pub conditional_entropy: f64,
    pub error_probability: f64,
    pub fano_bound: f64,
    pub fano_satisfied: bool,
}

pub fn fano_bound(pe: f64, alphabet_size: usize) -> f64 {
    match alphabet_size {
        0 | 1 => 0.0,
        n => binary_entropy(pe) + pe * ((n - 1) as f64).log2(),
    }
}

pub fn verify_fano(joint: &JointDistribution) -> FanoVerdict {
    let h_x_given_y = conditional_entropy(joint);

    let marginal_y = joint.marginal_y();
    let correct_prob: f64 = (0..joint.dim_y)
        .filter_map(|y| {
            joint.conditional_x_given_y(y).map(|cond| {
                let max_p = cond.probs.iter().copied().fold(0.0, f64::max);
                marginal_y.probs[y] * max_p
            })
        })
        .sum();
    let pe = 1.0 - correct_prob;

    let bound = fano_bound(pe, joint.dim_x);

    FanoVerdict {
        conditional_entropy: h_x_given_y,
        error_probability: pe,
        fano_bound: bound,
        fano_satisfied: h_x_given_y <= bound + 1e-10,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrefixCode {
    pub codewords: Vec<Vec<bool>>,
}

impl PrefixCode {
    #[must_use]
    pub fn expected_length(&self, dist: &Distribution) -> f64 {
        dist.probs
            .iter()
            .enumerate()
            .filter(|(i, _)| *i < self.codewords.len())
            .map(|(i, &p)| p * self.codewords[i].len() as f64)
            .sum()
    }

    #[must_use]
    pub fn is_prefix_free(&self) -> bool {
        self.codewords.iter().enumerate().all(|(i, cw_i)| {
            self.codewords
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .all(|(_, cw_j)| !cw_j.starts_with(cw_i))
        })
    }
}

#[derive(Debug, Clone)]
enum HuffmanNode {
    Leaf {
        symbol: usize,
        prob: f64,
    },
    Internal {
        left: Box<HuffmanNode>,
        right: Box<HuffmanNode>,
        prob: f64,
    },
}

impl HuffmanNode {
    fn prob(&self) -> f64 {
        match self {
            HuffmanNode::Leaf { prob, .. } => *prob,
            HuffmanNode::Internal { prob, .. } => *prob,
        }
    }

    fn assign_codes(&self, prefix: Vec<bool>, codes: &mut HashMap<usize, Vec<bool>>) {
        match self {
            HuffmanNode::Leaf { symbol, .. } => {
                let code = prefix.is_empty().then(|| vec![false]).unwrap_or(prefix);
                codes.insert(*symbol, code);
            }
            HuffmanNode::Internal { left, right, .. } => {
                let mut left_prefix = prefix.clone();
                left_prefix.push(false);
                left.assign_codes(left_prefix, codes);

                let mut right_prefix = prefix;
                right_prefix.push(true);
                right.assign_codes(right_prefix, codes);
            }
        }
    }
}

pub fn huffman_code(dist: &Distribution) -> PrefixCode {
    let n = dist.probs.len();
    match n {
        0 => PrefixCode { codewords: vec![] },
        1 => PrefixCode {
            codewords: vec![vec![false]],
        },
        _ => {
            let mut nodes: Vec<HuffmanNode> = dist
                .probs
                .iter()
                .enumerate()
                .map(|(i, &p)| HuffmanNode::Leaf { symbol: i, prob: p })
                .collect();

            let tree = (1..n)
                .fold(nodes, |mut ns, _| {
                    ns.sort_by(|a, b| a.prob().partial_cmp(&b.prob()).unwrap());

                    let left = ns.remove(0);
                    let right = ns.remove(0);
                    let combined = HuffmanNode::Internal {
                        prob: left.prob() + right.prob(),
                        left: Box::new(left),
                        right: Box::new(right),
                    };
                    ns.push(combined);
                    ns
                })
                .pop()
                .unwrap();

            let mut code_map = HashMap::new();
            tree.assign_codes(vec![], &mut code_map);

            let codewords: Vec<Vec<bool>> = (0..n)
                .map(|i| code_map.get(&i).cloned().unwrap_or_default())
                .collect();

            PrefixCode { codewords }
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SourceCodingVerdict {
    pub entropy: f64,
    pub expected_length: f64,
    pub redundancy: f64,
    pub bounds_satisfied: bool,
}

pub fn verify_source_coding(dist: &Distribution, code: &PrefixCode) -> SourceCodingVerdict {
    let h = shannon_entropy(dist);
    let l = code.expected_length(dist);
    let redundancy = l - h;

    SourceCodingVerdict {
        entropy: h,
        expected_length: l,
        redundancy,
        bounds_satisfied: l >= h - 1e-10 && redundancy < 1.0 + 1e-10,
    }
}

#[must_use]
pub fn hamming_distance(a: &[bool], b: &[bool]) -> usize {
    a.iter().zip(b.iter()).filter(|(ai, bi)| ai != bi).count()
}

#[must_use]
pub fn hamming_weight(v: &[bool]) -> usize {
    v.iter().filter(|&&b| b).count()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinearCode {
    pub n: usize,
    pub k: usize,
    pub d: usize,
    pub generator: Vec<Vec<bool>>,
    pub parity_check: Vec<Vec<bool>>,
}

impl LinearCode {
    #[must_use]
    pub fn rate(&self) -> f64 {
        self.k as f64 / self.n as f64
    }

    #[must_use]
    pub fn error_correcting_capability(&self) -> usize {
        (self.d - 1) / 2
    }

    #[must_use]
    pub fn singleton_bound(&self) -> usize {
        self.n - self.k + 1
    }

    #[must_use]
    pub fn is_mds(&self) -> bool {
        self.d == self.singleton_bound()
    }

    #[must_use]
    pub fn encode(&self, message: &[bool]) -> Option<Vec<bool>> {
        (message.len() == self.k).then(|| {
            (0..self.n)
                .map(|j| {
                    message
                        .iter()
                        .enumerate()
                        .filter(|(i, &m)| m && self.generator[*i][j])
                        .count()
                        % 2
                        == 1
                })
                .collect()
        })
    }

    #[must_use]
    pub fn syndrome(&self, received: &[bool]) -> Option<Vec<bool>> {
        (received.len() == self.n).then(|| {
            self.parity_check
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(received.iter())
                        .filter(|(&h, &r)| h && r)
                        .count()
                        % 2
                        == 1
                })
                .collect()
        })
    }

    #[must_use]
    pub fn is_valid_codeword(&self, word: &[bool]) -> bool {
        self.syndrome(word)
            .map(|s| s.iter().all(|&b| !b))
            .unwrap_or(false)
    }
}

#[must_use]
pub fn hamming_7_4_code() -> LinearCode {
    let generator = vec![
        vec![true, false, false, false, true, true, false],
        vec![false, true, false, false, true, false, true],
        vec![false, false, true, false, false, true, true],
        vec![false, false, false, true, true, true, true],
    ];

    let parity_check = vec![
        vec![true, true, false, true, true, false, false],
        vec![true, false, true, true, false, true, false],
        vec![false, true, true, true, false, false, true],
    ];

    LinearCode {
        n: 7,
        k: 4,
        d: 3,
        generator,
        parity_check,
    }
}

#[must_use]
pub fn binary_rate_distortion(source_prob: f64, distortion: f64) -> f64 {
    let p = source_prob.min(1.0 - source_prob);
    match distortion {
        d if d <= 0.0 => binary_entropy(source_prob),
        d if d >= p => 0.0,
        d => (binary_entropy(source_prob) - binary_entropy(d)).max(0.0),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RateDistortionVerdict {
    pub source_entropy: f64,
    pub target_distortion: f64,
    pub minimum_rate: f64,
    pub lossless_possible: bool,
}

pub fn analyze_rate_distortion(source_prob: f64, target_distortion: f64) -> RateDistortionVerdict {
    let h = binary_entropy(source_prob);
    let r = binary_rate_distortion(source_prob, target_distortion);

    RateDistortionVerdict {
        source_entropy: h,
        target_distortion,
        minimum_rate: r,
        lossless_possible: target_distortion <= 1e-10,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainRuleVerdict {
    pub joint_entropy: f64,
    pub h_x: f64,
    pub h_y: f64,
    pub h_x_given_y: f64,
    pub h_y_given_x: f64,
    pub chain_rule_error: f64,
    pub chain_rule_satisfied: bool,
}

pub fn verify_chain_rule(joint: &JointDistribution) -> ChainRuleVerdict {
    let h_xy = joint_entropy(joint);
    let h_x = shannon_entropy(&joint.marginal_x());
    let h_y = shannon_entropy(&joint.marginal_y());
    let h_x_given_y = conditional_entropy(joint);
    let h_y_given_x = conditional_entropy_yx(joint);

    let error_1 = (h_xy - h_x - h_y_given_x).abs();
    let error_2 = (h_xy - h_y - h_x_given_y).abs();
    let max_error = error_1.max(error_2);

    ChainRuleVerdict {
        joint_entropy: h_xy,
        h_x,
        h_y,
        h_x_given_y,
        h_y_given_x,
        chain_rule_error: max_error,
        chain_rule_satisfied: max_error < 1e-10,
    }
}

#[must_use]
pub fn cross_entropy(p: &Distribution, q: &Distribution) -> f64 {
    (p.probs.len() == q.probs.len())
        .then(|| {
            p.probs
                .iter()
                .zip(q.probs.iter())
                .filter(|(&pi, &qi)| pi > 1e-15 && qi > 1e-15)
                .map(|(&pi, &qi)| -pi * qi.log2())
                .sum()
        })
        .unwrap_or(f64::INFINITY)
}

#[must_use]
pub fn cross_entropy_decomposition(p: &Distribution, q: &Distribution) -> (f64, f64, f64) {
    let h_p = shannon_entropy(p);
    let d_kl = kl_divergence(p, q);
    let ce = cross_entropy(p, q);
    (ce, h_p, d_kl)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fair_coin_entropy() {
        let dist = Distribution::uniform(2);
        let h = shannon_entropy(&dist);
        assert!(
            (h - 1.0).abs() < 1e-10,
            "Fair coin entropy should be 1.0 bit, got {}",
            h
        );
    }

    #[test]
    fn test_certain_outcome_entropy() {
        let dist = Distribution::new(vec![1.0, 0.0, 0.0]);
        let h = shannon_entropy(&dist);
        assert!(
            h.abs() < 1e-10,
            "Certain outcome entropy should be 0.0 bits, got {}",
            h
        );
    }

    #[test]
    fn test_uniform_4_entropy() {
        let dist = Distribution::uniform(4);
        let h = shannon_entropy(&dist);
        assert!(
            (h - 2.0).abs() < 1e-10,
            "Uniform(4) entropy should be 2.0 bits, got {}",
            h
        );
    }

    #[test]
    fn test_binary_entropy_symmetric() {
        assert!((binary_entropy(0.5) - 1.0).abs() < 1e-10);
        assert!(binary_entropy(0.0).abs() < 1e-10);
        assert!(binary_entropy(1.0).abs() < 1e-10);
        assert!((binary_entropy(0.3) - binary_entropy(0.7)).abs() < 1e-10);
    }

    #[test]
    fn test_kl_divergence_same_distribution() {
        let p = Distribution::new(vec![0.5, 0.3, 0.2]);
        let d = kl_divergence(&p, &p);
        assert!(d.abs() < 1e-10, "D_KL(P||P) should be 0, got {}", d);
    }

    #[test]
    fn test_kl_divergence_asymmetric() {
        let p = Distribution::new(vec![0.9, 0.1]);
        let q = Distribution::new(vec![0.5, 0.5]);
        let d_pq = kl_divergence(&p, &q);
        let d_qp = kl_divergence(&q, &p);
        assert!(
            (d_pq - d_qp).abs() > 0.01,
            "KL divergence should be asymmetric"
        );
    }

    #[test]
    fn test_jensen_shannon_symmetric() {
        let p = Distribution::new(vec![0.9, 0.1]);
        let q = Distribution::new(vec![0.5, 0.5]);
        let js_pq = jensen_shannon_divergence(&p, &q);
        let js_qp = jensen_shannon_divergence(&q, &p);
        assert!(
            (js_pq - js_qp).abs() < 1e-10,
            "JS divergence should be symmetric: {} vs {}",
            js_pq,
            js_qp
        );
    }

    #[test]
    fn test_mutual_information_independent() {
        let joint = JointDistribution::new(vec![vec![0.25, 0.25], vec![0.25, 0.25]]).unwrap();
        let mi = mutual_information(&joint);
        assert!(
            mi.abs() < 1e-10,
            "Independent vars should have MI = 0, got {}",
            mi
        );
    }

    #[test]
    fn test_mutual_information_identical() {
        let joint = JointDistribution::new(vec![vec![0.5, 0.0], vec![0.0, 0.5]]).unwrap();
        let mi = mutual_information(&joint);
        let h_x = shannon_entropy(&joint.marginal_x());
        assert!(
            (mi - h_x).abs() < 1e-10,
            "Identical vars: MI = {} should equal H(X) = {}",
            mi,
            h_x
        );
    }

    #[test]
    fn test_entropy_chain_rule() {
        let joint = JointDistribution::new(vec![vec![0.3, 0.1], vec![0.2, 0.4]]).unwrap();
        let verdict = verify_chain_rule(&joint);
        assert!(
            verdict.chain_rule_satisfied,
            "Chain rule should be satisfied, error = {}",
            verdict.chain_rule_error
        );
    }

    #[test]
    fn test_bsc_capacity() {
        assert!((bsc_capacity(0.0) - 1.0).abs() < 1e-10);
        assert!(bsc_capacity(0.5).abs() < 1e-10);
    }

    #[test]
    fn test_bec_capacity() {
        assert!((bec_capacity(0.0) - 1.0).abs() < 1e-10);
        assert!(bec_capacity(1.0).abs() < 1e-10);
        assert!((bec_capacity(0.5) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_huffman_code_optimality() {
        let dist = Distribution::new(vec![0.5, 0.25, 0.125, 0.125]);
        let code = huffman_code(&dist);
        let verdict = verify_source_coding(&dist, &code);

        assert!(
            verdict.bounds_satisfied,
            "Huffman code should satisfy source coding bounds"
        );
        assert!(code.is_prefix_free(), "Huffman code should be prefix-free");
    }

    #[test]
    fn test_hamming_distance() {
        let a = vec![true, false, true, false];
        let b = vec![true, true, false, false];
        let d = hamming_distance(&a, &b);
        assert_eq!(d, 2, "Hamming distance should be 2");
    }

    #[test]
    fn test_hamming_7_4_code_properties() {
        let code = hamming_7_4_code();
        assert_eq!(code.n, 7);
        assert_eq!(code.k, 4);
        assert_eq!(code.d, 3);
        assert_eq!(code.error_correcting_capability(), 1);
        assert!((code.rate() - 4.0 / 7.0).abs() < 1e-10);
    }

    #[test]
    fn test_hamming_code_encode_decode() {
        let code = hamming_7_4_code();
        let message = vec![true, false, true, true];
        let codeword = code.encode(&message).unwrap();

        assert_eq!(codeword.len(), 7);
        assert!(code.is_valid_codeword(&codeword));

        let syndrome = code.syndrome(&codeword).unwrap();
        assert!(syndrome.iter().all(|&b| !b));
    }

    #[test]
    fn test_data_processing_inequality() {
        let joint = JointDistribution::new(vec![vec![0.4, 0.1], vec![0.1, 0.4]]).unwrap();

        let f = vec![0, 0];
        let verdict = verify_data_processing(&joint, &f).unwrap();

        assert!(
            verdict.inequality_holds,
            "Data processing inequality should hold"
        );
        assert!(
            verdict.information_lost >= -1e-10,
            "Information should not increase"
        );
    }

    #[test]
    fn test_fano_inequality() {
        let joint = JointDistribution::new(vec![vec![0.45, 0.05], vec![0.05, 0.45]]).unwrap();
        let verdict = verify_fano(&joint);

        assert!(
            verdict.fano_satisfied,
            "Fano's inequality should be satisfied"
        );
    }

    #[test]
    fn test_rate_distortion() {
        let verdict = analyze_rate_distortion(0.5, 0.0);
        assert!((verdict.minimum_rate - 1.0).abs() < 1e-10);
        assert!(verdict.lossless_possible);

        let verdict2 = analyze_rate_distortion(0.5, 0.5);
        assert!(verdict2.minimum_rate.abs() < 1e-10);
    }

    #[test]
    fn test_cross_entropy_decomposition() {
        let p = Distribution::new(vec![0.7, 0.3]);
        let q = Distribution::new(vec![0.5, 0.5]);
        let (ce, h_p, d_kl) = cross_entropy_decomposition(&p, &q);

        assert!(
            (ce - h_p - d_kl).abs() < 1e-10,
            "Cross entropy = H(P) + D_KL: {} != {} + {}",
            ce,
            h_p,
            d_kl
        );
    }

    #[test]
    fn test_distribution_normalization() {
        let dist = Distribution::new(vec![2.0, 3.0, 5.0]);
        assert!(dist.is_valid());
        assert!((dist.probs[0] - 0.2).abs() < 1e-10);
        assert!((dist.probs[1] - 0.3).abs() < 1e-10);
        assert!((dist.probs[2] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_channel_output_distribution() {
        let bsc = Channel::binary_symmetric(0.1);
        let input = Distribution::uniform(2);
        let output = bsc.output_distribution(&input);

        assert!((output.probs[0] - 0.5).abs() < 1e-10);
        assert!((output.probs[1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_marginal_distributions() {
        let joint = JointDistribution::new(vec![vec![0.2, 0.3], vec![0.1, 0.4]]).unwrap();

        let marg_x = joint.marginal_x();
        let marg_y = joint.marginal_y();

        assert!((marg_x.probs[0] - 0.5).abs() < 1e-10);
        assert!((marg_x.probs[1] - 0.5).abs() < 1e-10);
        assert!((marg_y.probs[0] - 0.3).abs() < 1e-10);
        assert!((marg_y.probs[1] - 0.7).abs() < 1e-10);
    }

    #[test]
    fn test_entropy_nats_vs_bits() {
        let dist = Distribution::uniform(2);
        let h_bits = shannon_entropy(&dist);
        let h_nats = shannon_entropy_nats(&dist);

        assert!(
            (h_nats - h_bits * std::f64::consts::LN_2).abs() < 1e-10,
            "H(nats) = {} should equal H(bits) * ln(2) = {}",
            h_nats,
            h_bits * std::f64::consts::LN_2
        );
    }

    #[test]
    fn test_singleton_bound() {
        let code = hamming_7_4_code();
        assert_eq!(code.singleton_bound(), 4);
        assert!(!code.is_mds());
    }
}
