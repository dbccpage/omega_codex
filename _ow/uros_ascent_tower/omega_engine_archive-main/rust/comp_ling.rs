// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_1__comp_ling.rs bytes=22428 sha256=005a71e1a18166780817711c2a4a8158a8cab9886b0f7a32c83f1a382e2b134b
//! # L034_1 — Computational Linguistics
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Information-Theoretic NLP
//! substrate: Rust
//!
//! # Problem 1: BPE Tokenization as Categorical Colimit
//! Given a corpus, compute Byte-Pair Encoding merge operations as a sequence
//! of coequalizer arrows in the free category of character bigrams.
//! Each merge operation is a pushout that identifies the most frequent pair.
//!
//! # Problem 2: TF-IDF as Sheaf Section
//! Model term frequency–inverse document frequency as a presheaf over the
//! document lattice. TF is a local section on each document; IDF is the
//! global correction that normalizes across the cover.
//!
//! # Problem 3: BLEU Score as Precision Functor
//! Define the BLEU metric as a composed functor: n-gram extraction → clipped
//! precision → geometric mean → brevity penalty. Prove that BLEU is not a
//! metric (violates triangle inequality) but is a valid presheaf-valued score.
//!
//! # Problem 4: Perplexity as Exponential of Cross-Entropy
//! Compute the perplexity of a language model over a test corpus.
//! PP(W) = 2^{H(W)} where H is the cross-entropy with the true distribution.
//!
//! Tower bridges:
//!   down → L034 (semantic manifolds: syntax trees, embeddings)
//!   down → L050 (Fisher information: distribution distances)
//!   up   → L034_2 (semantic manifold geometry: embedding spaces)

use std::collections::BTreeMap;

// ═══════════════════════════════════════════════════════════════════
// Problem 1: BPE Tokenization
// ═══════════════════════════════════════════════════════════════════

/// A BPE vocabulary entry: either a single byte or a merged pair.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BPEToken {
    /// A single character (initial vocabulary).
    Char(char),
    /// A merged pair of tokens (coequalizer arrow).
    Merged(Box<BPEToken>, Box<BPEToken>),
}

impl BPEToken {
    /// Render this token as a string.
    pub fn to_string_repr(&self) -> String {
        match self {
            BPEToken::Char(c) => c.to_string(),
            BPEToken::Merged(a, b) => {
                format!("{}{}", a.to_string_repr(), b.to_string_repr())
            }
        }
    }
}

/// A BPE merge operation: identifies the most frequent adjacent pair.
/// This is a coequalizer arrow in the category of token sequences.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BPEMerge {
    /// Left token of the merged pair.
    pub left: String,
    /// Right token of the merged pair.
    pub right: String,
    /// Frequency of this pair before merge.
    pub frequency: usize,
    /// Merge rank (order in which merges were applied).
    pub rank: usize,
}

/// Count all adjacent token pairs in a tokenized corpus.
fn count_pairs(corpus: &[Vec<String>]) -> BTreeMap<(String, String), usize> {
    corpus
        .iter()
        .flat_map(|word| {
            word.windows(2)
                .map(|pair| (pair[0].clone(), pair[1].clone()))
        })
        .fold(BTreeMap::new(), |mut acc, pair| {
            *acc.entry(pair).or_insert(0) += 1;
            acc
        })
}

/// Apply a single BPE merge to the corpus.
fn apply_merge(corpus: &[Vec<String>], left: &str, right: &str) -> Vec<Vec<String>> {
    corpus
        .iter()
        .map(|word| {
            let mut result = Vec::new();
            let mut i = 0;
            let n = word.len();
            // Scan through tokens, merging adjacent (left, right) pairs
            (0..n).fold((&mut result, &mut i), |(res, idx), _| {
                match *idx < n {
                    true => match *idx + 1 < n && word[*idx] == left && word[*idx + 1] == right {
                        true => {
                            res.push(format!("{}{}", left, right));
                            *idx += 2;
                        }
                        false => {
                            res.push(word[*idx].clone());
                            *idx += 1;
                        }
                    },
                    false => {}
                }
                (res, idx)
            });
            result
        })
        .collect()
}

/// Run BPE tokenization for `n_merges` steps.
///
/// Returns the merge history (sequence of coequalizer arrows) and the
/// final tokenized corpus.
pub fn bpe_tokenize(words: &[&str], n_merges: usize) -> (Vec<BPEMerge>, Vec<Vec<String>>) {
    // Initialize: split each word into individual characters
    let mut corpus: Vec<Vec<String>> = words
        .iter()
        .map(|w| w.chars().map(|c| c.to_string()).collect())
        .collect();

    let merges: Vec<BPEMerge> = (0..n_merges)
        .filter_map(|rank| {
            let pairs = count_pairs(&corpus);
            pairs
                .into_iter()
                .max_by_key(|&(_, count)| count)
                .and_then(|((left, right), freq)| match freq >= 2 {
                    true => {
                        corpus = apply_merge(&corpus, &left, &right);
                        Some(BPEMerge {
                            left,
                            right,
                            frequency: freq,
                            rank,
                        })
                    }
                    false => None,
                })
        })
        .collect();

    (merges, corpus)
}

// ═══════════════════════════════════════════════════════════════════
// Problem 2: TF-IDF as Presheaf
// ═══════════════════════════════════════════════════════════════════

/// A document in the corpus (an object in the document category).
#[derive(Debug, Clone)]
pub struct Document {
    /// Document identifier.
    pub id: usize,
    /// Token sequence (bag of words).
    pub tokens: Vec<String>,
}

/// TF-IDF presheaf: assigns a term-weight vector to each document.
///
/// TF(t, d) = count(t in d) / |d|  (local section)
/// IDF(t) = ln(N / df(t))          (global correction from the cover)
/// TF-IDF(t, d) = TF(t, d) × IDF(t)  (section product)
#[derive(Debug, Clone)]
pub struct TfIdfPresheaf {
    /// Vocabulary: all unique terms across the corpus.
    pub vocabulary: Vec<String>,
    /// Document frequency: number of documents containing each term.
    pub doc_freq: BTreeMap<String, usize>,
    /// Total number of documents.
    pub n_docs: usize,
}

impl TfIdfPresheaf {
    /// Construct the TF-IDF presheaf from a corpus.
    pub fn from_corpus(docs: &[Document]) -> Self {
        let vocabulary: Vec<String> = {
            let mut v: Vec<String> = docs
                .iter()
                .flat_map(|d| d.tokens.iter().cloned())
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect();
            v.sort();
            v
        };

        let doc_freq = vocabulary
            .iter()
            .map(|term| {
                let df = docs.iter().filter(|d| d.tokens.contains(term)).count();
                (term.clone(), df)
            })
            .collect();

        Self {
            vocabulary,
            doc_freq,
            n_docs: docs.len(),
        }
    }

    /// Compute the TF local section for a document.
    pub fn tf(&self, doc: &Document) -> Vec<f64> {
        let doc_len = doc.tokens.len().max(1) as f64;
        self.vocabulary
            .iter()
            .map(|term| {
                let count = doc.tokens.iter().filter(|t| *t == term).count() as f64;
                count / doc_len
            })
            .collect()
    }

    /// Compute the IDF global correction vector.
    pub fn idf(&self) -> Vec<f64> {
        let n = self.n_docs.max(1) as f64;
        self.vocabulary
            .iter()
            .map(|term| {
                let df = *self.doc_freq.get(term).unwrap_or(&1) as f64;
                (n / df).ln()
            })
            .collect()
    }

    /// Compute TF-IDF section for a document (TF × IDF pointwise).
    pub fn tfidf(&self, doc: &Document) -> Vec<f64> {
        let tf = self.tf(doc);
        let idf = self.idf();
        tf.iter().zip(idf.iter()).map(|(&t, &i)| t * i).collect()
    }
}

// ═══════════════════════════════════════════════════════════════════
// Problem 3: BLEU Score
// ═══════════════════════════════════════════════════════════════════

/// Extract n-grams from a token sequence.
fn extract_ngrams(tokens: &[String], n: usize) -> BTreeMap<Vec<String>, usize> {
    match tokens.len() >= n {
        true => tokens
            .windows(n)
            .map(|w| w.to_vec())
            .fold(BTreeMap::new(), |mut acc, ng| {
                *acc.entry(ng).or_insert(0) += 1;
                acc
            }),
        false => BTreeMap::new(),
    }
}

/// Compute clipped n-gram precision: p_n = clipped_matches / candidate_ngrams.
///
/// Clipped: each candidate n-gram count is clipped to the reference maximum.
fn clipped_precision(candidate: &[String], reference: &[String], n: usize) -> f64 {
    let cand_ngrams = extract_ngrams(candidate, n);
    let ref_ngrams = extract_ngrams(reference, n);

    let clipped_count: usize = cand_ngrams
        .iter()
        .map(|(ng, &count)| {
            let ref_count = ref_ngrams.get(ng).copied().unwrap_or(0);
            count.min(ref_count)
        })
        .sum();

    let total_count: usize = cand_ngrams.values().sum();
    match total_count > 0 {
        true => clipped_count as f64 / total_count as f64,
        false => 0.0,
    }
}

/// Brevity penalty: BP = min(1, e^{1 - r/c}) where r = reference length, c = candidate length.
fn brevity_penalty(candidate_len: usize, reference_len: usize) -> f64 {
    match candidate_len >= reference_len {
        true => 1.0,
        false => (1.0 - reference_len as f64 / candidate_len.max(1) as f64).exp(),
    }
}

/// Compute BLEU score (BLEU-4 by default).
///
/// BLEU = BP × exp(Σ w_n × ln(p_n)) for n = 1..N.
/// Standard weights: w_n = 1/N (uniform).
///
/// Returns (bleu_score, brevity_penalty, [p1, p2, p3, p4]).
pub fn bleu_score(
    candidate: &[String],
    reference: &[String],
    max_n: usize,
) -> (f64, f64, Vec<f64>) {
    let bp = brevity_penalty(candidate.len(), reference.len());

    let precisions: Vec<f64> = (1..=max_n)
        .map(|n| clipped_precision(candidate, reference, n))
        .collect();

    // Geometric mean of precisions (in log space)
    let weight = 1.0 / max_n as f64;
    let log_avg: f64 = precisions
        .iter()
        .map(|&p| match p > 0.0 {
            true => weight * p.ln(),
            false => -100.0, // Large negative → BLEU ≈ 0
        })
        .sum();

    let bleu = bp * log_avg.exp();
    (bleu, bp, precisions)
}

// ═══════════════════════════════════════════════════════════════════
// Problem 4: Perplexity
// ═══════════════════════════════════════════════════════════════════

/// A simple unigram language model: P(w) = count(w) / total.
#[derive(Debug, Clone)]
pub struct UnigramModel {
    /// Log probabilities for each token.
    pub log_probs: BTreeMap<String, f64>,
    /// Log probability for unknown tokens.
    pub unk_log_prob: f64,
}

impl UnigramModel {
    /// Train a unigram model from a token sequence.
    pub fn train(tokens: &[String], smoothing: f64) -> Self {
        let vocab: std::collections::BTreeSet<String> = tokens.iter().cloned().collect();
        let total = tokens.len() as f64 + smoothing * vocab.len() as f64;

        let log_probs = vocab
            .iter()
            .map(|w| {
                let count = tokens.iter().filter(|t| *t == w).count() as f64;
                (w.clone(), ((count + smoothing) / total).ln())
            })
            .collect();

        let unk_log_prob = (smoothing / total).ln();

        Self {
            log_probs,
            unk_log_prob,
        }
    }

    /// Log probability of a token.
    pub fn log_prob(&self, token: &str) -> f64 {
        self.log_probs
            .get(token)
            .copied()
            .unwrap_or(self.unk_log_prob)
    }
}

/// Compute cross-entropy H(W) = -(1/N) Σ log₂ P(w_i).
pub fn cross_entropy(model: &UnigramModel, test_tokens: &[String]) -> f64 {
    let n = test_tokens.len().max(1) as f64;
    let log2_e = std::f64::consts::E.log2();

    let sum_log: f64 = test_tokens
        .iter()
        .map(|t| model.log_prob(t) * log2_e) // Convert ln → log₂
        .sum();

    -sum_log / n
}

/// Compute perplexity: PP = 2^{H(W)}.
///
/// Lower perplexity = better model (less "surprised" by the test data).
pub fn perplexity(model: &UnigramModel, test_tokens: &[String]) -> f64 {
    let h = cross_entropy(model, test_tokens);
    2.0_f64.powf(h)
}

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Problem 1: BPE ═══

    #[test]
    fn test_bpe_merge_most_frequent() {
        let words = &["ab", "ab", "ab", "cd"];
        let (merges, _) = bpe_tokenize(words, 1);
        assert_eq!(merges.len(), 1);
        assert_eq!(merges[0].left, "a");
        assert_eq!(merges[0].right, "b");
        assert_eq!(merges[0].frequency, 3);
    }

    #[test]
    fn test_bpe_reduces_token_count() {
        let words = &["abc", "abc", "abc"];
        let (_, initial) = bpe_tokenize(words, 0);
        let (_, merged) = bpe_tokenize(words, 2);

        let initial_count: usize = initial.iter().map(|w| w.len()).sum();
        let merged_count: usize = merged.iter().map(|w| w.len()).sum();
        assert!(
            merged_count <= initial_count,
            "BPE merges should reduce or maintain token count"
        );
    }

    #[test]
    fn test_bpe_merge_sequence_is_ordered() {
        let words = &["aabb", "aabb", "aabb"];
        let (merges, _) = bpe_tokenize(words, 3);
        let ranks: Vec<usize> = merges.iter().map(|m| m.rank).collect();
        let is_ordered = ranks.windows(2).all(|w| w[0] < w[1]);
        assert!(is_ordered, "Merge ranks must be strictly increasing");
    }

    // ═══ Problem 2: TF-IDF ═══

    #[test]
    fn test_tfidf_common_term_low_weight() {
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["the".into(), "cat".into(), "sat".into()],
            },
            Document {
                id: 1,
                tokens: vec!["the".into(), "dog".into(), "ran".into()],
            },
            Document {
                id: 2,
                tokens: vec!["the".into(), "bird".into(), "flew".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let v0 = presheaf.tfidf(&docs[0]);

        // "the" appears in all 3 docs → IDF = ln(3/3) = 0 → TF-IDF = 0
        let the_idx = presheaf.vocabulary.iter().position(|t| t == "the").unwrap();
        assert!(
            v0[the_idx].abs() < 1e-10,
            "Common term 'the' should have TF-IDF ≈ 0"
        );
    }

    #[test]
    fn test_tfidf_unique_term_high_weight() {
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["cat".into(), "sat".into()],
            },
            Document {
                id: 1,
                tokens: vec!["dog".into(), "ran".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let v0 = presheaf.tfidf(&docs[0]);

        let cat_idx = presheaf.vocabulary.iter().position(|t| t == "cat").unwrap();
        assert!(
            v0[cat_idx] > 0.0,
            "Unique term 'cat' should have positive TF-IDF"
        );
    }

    #[test]
    fn test_idf_monotonicity() {
        // Terms in fewer documents should have higher IDF
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["a".into(), "b".into(), "c".into()],
            },
            Document {
                id: 1,
                tokens: vec!["a".into(), "b".into()],
            },
            Document {
                id: 2,
                tokens: vec!["a".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let idf = presheaf.idf();

        let a_idx = presheaf.vocabulary.iter().position(|t| t == "a").unwrap();
        let c_idx = presheaf.vocabulary.iter().position(|t| t == "c").unwrap();
        assert!(
            idf[c_idx] > idf[a_idx],
            "Rarer term 'c' should have higher IDF than common 'a'"
        );
    }

    // ═══ Problem 3: BLEU ═══

    #[test]
    fn test_bleu_perfect_match() {
        let reference: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let candidate = reference.clone();

        let (score, bp, _) = bleu_score(&candidate, &reference, 4);
        assert!((bp - 1.0).abs() < 1e-10, "Brevity penalty should be 1.0");
        assert!(
            (score - 1.0).abs() < 1e-10,
            "Perfect match should have BLEU = 1.0"
        );
    }

    #[test]
    fn test_bleu_no_match() {
        let reference: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();
        let candidate: Vec<String> = "a dog ran".split_whitespace().map(String::from).collect();

        let (score, _, precisions) = bleu_score(&candidate, &reference, 4);
        assert!(score < 0.01, "No n-gram overlap should give BLEU ≈ 0");
        assert!(
            (precisions[0]).abs() < 1e-10,
            "Unigram precision should be 0"
        );
    }

    #[test]
    fn test_bleu_brevity_penalty() {
        let reference: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let candidate: Vec<String> = "the cat".split_whitespace().map(String::from).collect();

        let (_, bp, _) = bleu_score(&candidate, &reference, 4);
        assert!(bp < 1.0, "Short candidate should have brevity penalty < 1");
    }

    #[test]
    fn test_bleu_not_metric() {
        // BLEU(A, B) ≠ BLEU(B, A) in general → not a metric
        let a: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let b: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();

        let (bleu_ab, _, _) = bleu_score(&a, &b, 4);
        let (bleu_ba, _, _) = bleu_score(&b, &a, 4);
        // These will differ because brevity penalty is asymmetric
        assert!(
            (bleu_ab - bleu_ba).abs() > 1e-10 || bleu_ab < 1e-10,
            "BLEU should be asymmetric (not a metric)"
        );
    }

    // ═══ Problem 4: Perplexity ═══

    #[test]
    fn test_perplexity_lower_for_training_data() {
        let train: Vec<String> = "the cat sat on the mat the cat ran"
            .split_whitespace()
            .map(String::from)
            .collect();
        let model = UnigramModel::train(&train, 0.1);

        let test_in: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();
        let test_out: Vec<String> = "foo bar baz".split_whitespace().map(String::from).collect();

        let pp_in = perplexity(&model, &test_in);
        let pp_out = perplexity(&model, &test_out);

        assert!(
            pp_in < pp_out,
            "Perplexity on training-like data ({}) should be lower than OOV data ({})",
            pp_in,
            pp_out
        );
    }

    #[test]
    fn test_perplexity_positive() {
        let train: Vec<String> = "a b c a b".split_whitespace().map(String::from).collect();
        let model = UnigramModel::train(&train, 0.1);
        let test: Vec<String> = "a b c".split_whitespace().map(String::from).collect();

        let pp = perplexity(&model, &test);
        assert!(pp > 0.0, "Perplexity must be positive");
        assert!(pp.is_finite(), "Perplexity must be finite");
    }

    #[test]
    fn test_cross_entropy_nonnegative() {
        let train: Vec<String> = "a b c d".split_whitespace().map(String::from).collect();
        let model = UnigramModel::train(&train, 0.1);
        let test: Vec<String> = "a b".split_whitespace().map(String::from).collect();

        let h = cross_entropy(&model, &test);
        assert!(h >= 0.0, "Cross-entropy must be non-negative");
    }

    #[test]
    fn test_uniform_model_perplexity_equals_vocab_size() {
        // For a uniform model over V tokens, PP = V.
        let tokens: Vec<String> = (0..10).map(|i| format!("w{}", i)).collect();
        // Each token appears exactly once → uniform distribution
        let model = UnigramModel::train(&tokens, 0.0);
        let pp = perplexity(&model, &tokens);
        assert!(
            (pp - 10.0).abs() < 0.5,
            "Uniform model perplexity ≈ |V| = 10, got {}",
            pp
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_1__comp_ling.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__comp_ling.rs bytes=15909 sha256=25a4494c635decbdf50e443cf58bd7630db6d4deeb49caa69a68cf775f4f8bc3

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BPEToken {
    Char(char),
    Merged(Box<BPEToken>, Box<BPEToken>),
}

impl BPEToken {
    pub fn to_string_repr(&self) -> String {
        match self {
            BPEToken::Char(c) => c.to_string(),
            BPEToken::Merged(a, b) => {
                format!("{}{}", a.to_string_repr(), b.to_string_repr())
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BPEMerge {
    pub left: String,
    pub right: String,
    pub frequency: usize,
    pub rank: usize,
}

fn count_pairs(corpus: &[Vec<String>]) -> BTreeMap<(String, String), usize> {
    corpus
        .iter()
        .flat_map(|word| {
            word.windows(2)
                .map(|pair| (pair[0].clone(), pair[1].clone()))
        })
        .fold(BTreeMap::new(), |mut acc, pair| {
            *acc.entry(pair).or_insert(0) += 1;
            acc
        })
}

fn apply_merge(corpus: &[Vec<String>], left: &str, right: &str) -> Vec<Vec<String>> {
    corpus
        .iter()
        .map(|word| {
            let mut result = Vec::new();
            let mut i = 0;
            let n = word.len();
            (0..n).fold((&mut result, &mut i), |(res, idx), _| {
                match *idx < n {
                    true => match *idx + 1 < n && word[*idx] == left && word[*idx + 1] == right {
                        true => {
                            res.push(format!("{}{}", left, right));
                            *idx += 2;
                        }
                        false => {
                            res.push(word[*idx].clone());
                            *idx += 1;
                        }
                    },
                    false => {}
                }
                (res, idx)
            });
            result
        })
        .collect()
}

pub fn bpe_tokenize(words: &[&str], n_merges: usize) -> (Vec<BPEMerge>, Vec<Vec<String>>) {
    let mut corpus: Vec<Vec<String>> = words
        .iter()
        .map(|w| w.chars().map(|c| c.to_string()).collect())
        .collect();

    let merges: Vec<BPEMerge> = (0..n_merges)
        .filter_map(|rank| {
            let pairs = count_pairs(&corpus);
            pairs
                .into_iter()
                .max_by_key(|&(_, count)| count)
                .and_then(|((left, right), freq)| match freq >= 2 {
                    true => {
                        corpus = apply_merge(&corpus, &left, &right);
                        Some(BPEMerge {
                            left,
                            right,
                            frequency: freq,
                            rank,
                        })
                    }
                    false => None,
                })
        })
        .collect();

    (merges, corpus)
}

#[derive(Debug, Clone)]
pub struct Document {
    pub id: usize,
    pub tokens: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct TfIdfPresheaf {
    pub vocabulary: Vec<String>,
    pub doc_freq: BTreeMap<String, usize>,
    pub n_docs: usize,
}

impl TfIdfPresheaf {
    pub fn from_corpus(docs: &[Document]) -> Self {
        let vocabulary: Vec<String> = {
            let mut v: Vec<String> = docs
                .iter()
                .flat_map(|d| d.tokens.iter().cloned())
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect();
            v.sort();
            v
        };

        let doc_freq = vocabulary
            .iter()
            .map(|term| {
                let df = docs.iter().filter(|d| d.tokens.contains(term)).count();
                (term.clone(), df)
            })
            .collect();

        Self {
            vocabulary,
            doc_freq,
            n_docs: docs.len(),
        }
    }

    pub fn tf(&self, doc: &Document) -> Vec<f64> {
        let doc_len = doc.tokens.len().max(1) as f64;
        self.vocabulary
            .iter()
            .map(|term| {
                let count = doc.tokens.iter().filter(|t| *t == term).count() as f64;
                count / doc_len
            })
            .collect()
    }

    pub fn idf(&self) -> Vec<f64> {
        let n = self.n_docs.max(1) as f64;
        self.vocabulary
            .iter()
            .map(|term| {
                let df = *self.doc_freq.get(term).unwrap_or(&1) as f64;
                (n / df).ln()
            })
            .collect()
    }

    pub fn tfidf(&self, doc: &Document) -> Vec<f64> {
        let tf = self.tf(doc);
        let idf = self.idf();
        tf.iter().zip(idf.iter()).map(|(&t, &i)| t * i).collect()
    }
}

fn extract_ngrams(tokens: &[String], n: usize) -> BTreeMap<Vec<String>, usize> {
    match tokens.len() >= n {
        true => tokens
            .windows(n)
            .map(|w| w.to_vec())
            .fold(BTreeMap::new(), |mut acc, ng| {
                *acc.entry(ng).or_insert(0) += 1;
                acc
            }),
        false => BTreeMap::new(),
    }
}

fn clipped_precision(candidate: &[String], reference: &[String], n: usize) -> f64 {
    let cand_ngrams = extract_ngrams(candidate, n);
    let ref_ngrams = extract_ngrams(reference, n);

    let clipped_count: usize = cand_ngrams
        .iter()
        .map(|(ng, &count)| {
            let ref_count = ref_ngrams.get(ng).copied().unwrap_or(0);
            count.min(ref_count)
        })
        .sum();

    let total_count: usize = cand_ngrams.values().sum();
    match total_count > 0 {
        true => clipped_count as f64 / total_count as f64,
        false => 0.0,
    }
}

fn brevity_penalty(candidate_len: usize, reference_len: usize) -> f64 {
    match candidate_len >= reference_len {
        true => 1.0,
        false => (1.0 - reference_len as f64 / candidate_len.max(1) as f64).exp(),
    }
}

pub fn bleu_score(
    candidate: &[String],
    reference: &[String],
    max_n: usize,
) -> (f64, f64, Vec<f64>) {
    let bp = brevity_penalty(candidate.len(), reference.len());

    let precisions: Vec<f64> = (1..=max_n)
        .map(|n| clipped_precision(candidate, reference, n))
        .collect();

    let weight = 1.0 / max_n as f64;
    let log_avg: f64 = precisions
        .iter()
        .map(|&p| match p > 0.0 {
            true => weight * p.ln(),
            false => -100.0, // Large negative → BLEU ≈ 0
        })
        .sum();

    let bleu = bp * log_avg.exp();
    (bleu, bp, precisions)
}

#[derive(Debug, Clone)]
pub struct UnigramModel {
    pub log_probs: BTreeMap<String, f64>,
    pub unk_log_prob: f64,
}

impl UnigramModel {
    pub fn train(tokens: &[String], smoothing: f64) -> Self {
        let vocab: std::collections::BTreeSet<String> = tokens.iter().cloned().collect();
        let total = tokens.len() as f64 + smoothing * vocab.len() as f64;

        let log_probs = vocab
            .iter()
            .map(|w| {
                let count = tokens.iter().filter(|t| *t == w).count() as f64;
                (w.clone(), ((count + smoothing) / total).ln())
            })
            .collect();

        let unk_log_prob = (smoothing / total).ln();

        Self {
            log_probs,
            unk_log_prob,
        }
    }

    pub fn log_prob(&self, token: &str) -> f64 {
        self.log_probs
            .get(token)
            .copied()
            .unwrap_or(self.unk_log_prob)
    }
}

pub fn cross_entropy(model: &UnigramModel, test_tokens: &[String]) -> f64 {
    let n = test_tokens.len().max(1) as f64;
    let log2_e = std::f64::consts::E.log2();

    let sum_log: f64 = test_tokens
        .iter()
        .map(|t| model.log_prob(t) * log2_e) // Convert ln → log₂
        .sum();

    -sum_log / n
}

pub fn perplexity(model: &UnigramModel, test_tokens: &[String]) -> f64 {
    let h = cross_entropy(model, test_tokens);
    2.0_f64.powf(h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bpe_merge_most_frequent() {
        let words = &["ab", "ab", "ab", "cd"];
        let (merges, _) = bpe_tokenize(words, 1);
        assert_eq!(merges.len(), 1);
        assert_eq!(merges[0].left, "a");
        assert_eq!(merges[0].right, "b");
        assert_eq!(merges[0].frequency, 3);
    }

    #[test]
    fn test_bpe_reduces_token_count() {
        let words = &["abc", "abc", "abc"];
        let (_, initial) = bpe_tokenize(words, 0);
        let (_, merged) = bpe_tokenize(words, 2);

        let initial_count: usize = initial.iter().map(|w| w.len()).sum();
        let merged_count: usize = merged.iter().map(|w| w.len()).sum();
        assert!(
            merged_count <= initial_count,
            "BPE merges should reduce or maintain token count"
        );
    }

    #[test]
    fn test_bpe_merge_sequence_is_ordered() {
        let words = &["aabb", "aabb", "aabb"];
        let (merges, _) = bpe_tokenize(words, 3);
        let ranks: Vec<usize> = merges.iter().map(|m| m.rank).collect();
        let is_ordered = ranks.windows(2).all(|w| w[0] < w[1]);
        assert!(is_ordered, "Merge ranks must be strictly increasing");
    }

    #[test]
    fn test_tfidf_common_term_low_weight() {
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["the".into(), "cat".into(), "sat".into()],
            },
            Document {
                id: 1,
                tokens: vec!["the".into(), "dog".into(), "ran".into()],
            },
            Document {
                id: 2,
                tokens: vec!["the".into(), "bird".into(), "flew".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let v0 = presheaf.tfidf(&docs[0]);

        let the_idx = presheaf.vocabulary.iter().position(|t| t == "the").unwrap();
        assert!(
            v0[the_idx].abs() < 1e-10,
            "Common term 'the' should have TF-IDF ≈ 0"
        );
    }

    #[test]
    fn test_tfidf_unique_term_high_weight() {
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["cat".into(), "sat".into()],
            },
            Document {
                id: 1,
                tokens: vec!["dog".into(), "ran".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let v0 = presheaf.tfidf(&docs[0]);

        let cat_idx = presheaf.vocabulary.iter().position(|t| t == "cat").unwrap();
        assert!(
            v0[cat_idx] > 0.0,
            "Unique term 'cat' should have positive TF-IDF"
        );
    }

    #[test]
    fn test_idf_monotonicity() {
        let docs = vec![
            Document {
                id: 0,
                tokens: vec!["a".into(), "b".into(), "c".into()],
            },
            Document {
                id: 1,
                tokens: vec!["a".into(), "b".into()],
            },
            Document {
                id: 2,
                tokens: vec!["a".into()],
            },
        ];
        let presheaf = TfIdfPresheaf::from_corpus(&docs);
        let idf = presheaf.idf();

        let a_idx = presheaf.vocabulary.iter().position(|t| t == "a").unwrap();
        let c_idx = presheaf.vocabulary.iter().position(|t| t == "c").unwrap();
        assert!(
            idf[c_idx] > idf[a_idx],
            "Rarer term 'c' should have higher IDF than common 'a'"
        );
    }

    #[test]
    fn test_bleu_perfect_match() {
        let reference: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let candidate = reference.clone();

        let (score, bp, _) = bleu_score(&candidate, &reference, 4);
        assert!((bp - 1.0).abs() < 1e-10, "Brevity penalty should be 1.0");
        assert!(
            (score - 1.0).abs() < 1e-10,
            "Perfect match should have BLEU = 1.0"
        );
    }

    #[test]
    fn test_bleu_no_match() {
        let reference: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();
        let candidate: Vec<String> = "a dog ran".split_whitespace().map(String::from).collect();

        let (score, _, precisions) = bleu_score(&candidate, &reference, 4);
        assert!(score < 0.01, "No n-gram overlap should give BLEU ≈ 0");
        assert!(
            (precisions[0]).abs() < 1e-10,
            "Unigram precision should be 0"
        );
    }

    #[test]
    fn test_bleu_brevity_penalty() {
        let reference: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let candidate: Vec<String> = "the cat".split_whitespace().map(String::from).collect();

        let (_, bp, _) = bleu_score(&candidate, &reference, 4);
        assert!(bp < 1.0, "Short candidate should have brevity penalty < 1");
    }

    #[test]
    fn test_bleu_not_metric() {
        let a: Vec<String> = "the cat sat on the mat"
            .split_whitespace()
            .map(String::from)
            .collect();
        let b: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();

        let (bleu_ab, _, _) = bleu_score(&a, &b, 4);
        let (bleu_ba, _, _) = bleu_score(&b, &a, 4);
        assert!(
            (bleu_ab - bleu_ba).abs() > 1e-10 || bleu_ab < 1e-10,
            "BLEU should be asymmetric (not a metric)"
        );
    }

    #[test]
    fn test_perplexity_lower_for_training_data() {
        let train: Vec<String> = "the cat sat on the mat the cat ran"
            .split_whitespace()
            .map(String::from)
            .collect();
        let model = UnigramModel::train(&train, 0.1);

        let test_in: Vec<String> = "the cat sat".split_whitespace().map(String::from).collect();
        let test_out: Vec<String> = "foo bar baz".split_whitespace().map(String::from).collect();

        let pp_in = perplexity(&model, &test_in);
        let pp_out = perplexity(&model, &test_out);

        assert!(
            pp_in < pp_out,
            "Perplexity on training-like data ({}) should be lower than OOV data ({})",
            pp_in,
            pp_out
        );
    }

    #[test]
    fn test_perplexity_positive() {
        let train: Vec<String> = "a b c a b".split_whitespace().map(String::from).collect();
        let model = UnigramModel::train(&train, 0.1);
        let test: Vec<String> = "a b c".split_whitespace().map(String::from).collect();

        let pp = perplexity(&model, &test);
        assert!(pp > 0.0, "Perplexity must be positive");
        assert!(pp.is_finite(), "Perplexity must be finite");
    }

    #[test]
    fn test_cross_entropy_nonnegative() {
        let train: Vec<String> = "a b c d".split_whitespace().map(String::from).collect();
        let model = UnigramModel::train(&train, 0.1);
        let test: Vec<String> = "a b".split_whitespace().map(String::from).collect();

        let h = cross_entropy(&model, &test);
        assert!(h >= 0.0, "Cross-entropy must be non-negative");
    }

    #[test]
    fn test_uniform_model_perplexity_equals_vocab_size() {
        let tokens: Vec<String> = (0..10).map(|i| format!("w{}", i)).collect();
        let model = UnigramModel::train(&tokens, 0.0);
        let pp = perplexity(&model, &tokens);
        assert!(
            (pp - 10.0).abs() < 0.5,
            "Uniform model perplexity ≈ |V| = 10, got {}",
            pp
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__comp_ling.rs
