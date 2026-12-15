
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub type Term = String;

pub type DocId = usize;

#[derive(Debug, Clone)]
pub struct Document {
    pub id: DocId,
    pub terms: Vec<Term>,
    pub term_set: BTreeSet<Term>,
    pub length: usize,
}

impl Document {
    pub fn new(id: DocId, text: &str) -> Self {
        let terms: Vec<Term> = text.split_whitespace().map(|w| w.to_lowercase()).collect();
        let term_set: BTreeSet<Term> = terms.iter().cloned().collect();
        let length = terms.len();
        Document {
            id,
            terms,
            term_set,
            length,
        }
    }

    pub fn term_count(&self, term: &str) -> usize {
        self.terms.iter().filter(|t| *t == term).count()
    }
}

#[derive(Debug, Clone)]
pub struct Corpus {
    pub documents: Vec<Document>,
    pub vocabulary: BTreeSet<Term>,
    pub avg_doc_length: f64,
}

impl Corpus {
    pub fn new(docs: Vec<Document>) -> Self {
        let vocabulary: BTreeSet<Term> = docs
            .iter()
            .flat_map(|d| d.term_set.iter().cloned())
            .collect();
        let total_length: usize = docs.iter().map(|d| d.length).sum();
        let avg_doc_length = match docs.is_empty() {
            true => 0.0,
            false => total_length as f64 / docs.len() as f64,
        };
        Corpus {
            documents: docs,
            vocabulary,
            avg_doc_length,
        }
    }

    pub fn size(&self) -> usize {
        self.documents.len()
    }
}

#[derive(Debug, Clone)]
pub struct InvertedIndexCosheaf {
    pub corpus: Corpus,
    pub postings: BTreeMap<Term, BTreeSet<DocId>>,
}

impl InvertedIndexCosheaf {
    pub fn from_corpus(corpus: Corpus) -> Self {
        let mut postings: BTreeMap<Term, BTreeSet<DocId>> = BTreeMap::new();
        corpus.documents.iter().for_each(|doc| {
            doc.term_set.iter().for_each(|term| {
                postings.entry(term.clone()).or_default().insert(doc.id);
            });
        });
        InvertedIndexCosheaf { corpus, postings }
    }

    pub fn cosheaf_value(&self, terms: &BTreeSet<Term>) -> BTreeSet<DocId> {
        terms
            .iter()
            .flat_map(|t| {
                self.postings
                    .get(t)
                    .map(|s| s.iter().cloned().collect::<Vec<_>>())
                    .unwrap_or_default()
            })
            .collect()
    }

    pub fn posting_list(&self, term: &str) -> BTreeSet<DocId> {
        self.postings.get(term).cloned().unwrap_or_default()
    }

    pub fn document_frequency(&self, term: &str) -> usize {
        self.posting_list(term).len()
    }

    pub fn corestriction(&self, t1: &BTreeSet<Term>, t2: &BTreeSet<Term>) -> CorestrictionResult {
        let v1 = self.cosheaf_value(t1);
        let v2 = self.cosheaf_value(t2);
        let is_subset = t1.is_subset(t2);
        let inclusion_holds = v1.is_subset(&v2);

        CorestrictionResult {
            source_terms: t1.clone(),
            target_terms: t2.clone(),
            source_docs: v1,
            target_docs: v2,
            is_valid_morphism: is_subset,
            inclusion_holds,
        }
    }
}

#[derive(Debug, Clone)]
pub struct CorestrictionResult {
    pub source_terms: BTreeSet<Term>,
    pub target_terms: BTreeSet<Term>,
    pub source_docs: BTreeSet<DocId>,
    pub target_docs: BTreeSet<DocId>,
    pub is_valid_morphism: bool,
    pub inclusion_holds: bool,
}

#[derive(Debug, Clone)]
pub struct TfIdfScore {
    pub term: Term,
    pub doc_id: DocId,
    pub tf: f64,
    pub idf: f64,
    pub score: f64,
    pub cosheaf_section_size: usize,
}

pub fn compute_tfidf(cosheaf: &InvertedIndexCosheaf) -> Vec<TfIdfScore> {
    let n = cosheaf.corpus.size() as f64;
    cosheaf
        .corpus
        .documents
        .iter()
        .flat_map(|doc| {
            doc.term_set.iter().map(move |term| {
                let count = doc.term_count(term) as f64;
                let tf = match doc.length > 0 {
                    true => count / doc.length as f64,
                    false => 0.0,
                };
                let df = cosheaf.document_frequency(term) as f64;
                let idf = match df > 0.0 {
                    true => (n / df).ln(),
                    false => 0.0,
                };
                TfIdfScore {
                    term: term.clone(),
                    doc_id: doc.id,
                    tf,
                    idf,
                    score: tf * idf,
                    cosheaf_section_size: df as usize,
                }
            })
        })
        .collect()
}

pub fn idf(cosheaf: &InvertedIndexCosheaf, term: &str) -> f64 {
    let n = cosheaf.corpus.size() as f64;
    let df = cosheaf.document_frequency(term) as f64;
    match df > 0.0 {
        true => (n / df).ln(),
        false => 0.0,
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Bm25Params {
    pub k1: f64,
    pub b: f64,
}

impl Default for Bm25Params {
    fn default() -> Self {
        Bm25Params { k1: 1.2, b: 0.75 }
    }
}

#[derive(Debug, Clone)]
pub struct Bm25Score {
    pub term: Term,
    pub doc_id: DocId,
    pub raw_count: usize,
    pub tf_saturated: f64,
    pub idf: f64,
    pub score: f64,
    pub length_norm: f64,
}

pub fn compute_bm25(cosheaf: &InvertedIndexCosheaf, params: Bm25Params) -> Vec<Bm25Score> {
    let n = cosheaf.corpus.size() as f64;
    let avgdl = cosheaf.corpus.avg_doc_length;

    cosheaf
        .corpus
        .documents
        .iter()
        .flat_map(|doc| {
            doc.term_set.iter().map(move |term| {
                let count = doc.term_count(term);
                let count_f = count as f64;
                let df = cosheaf.document_frequency(term) as f64;

                let idf_val = ((n - df + 0.5) / (df + 0.5) + 1.0).ln();

                let length_norm = 1.0 - params.b + params.b * (doc.length as f64 / avgdl);

                let tf_sat = (params.k1 + 1.0) * count_f / (params.k1 * length_norm + count_f);

                Bm25Score {
                    term: term.clone(),
                    doc_id: doc.id,
                    raw_count: count,
                    tf_saturated: tf_sat,
                    idf: idf_val,
                    score: idf_val * tf_sat,
                    length_norm,
                }
            })
        })
        .collect()
}

pub fn bm25_query_score(
    cosheaf: &InvertedIndexCosheaf,
    query_terms: &[&str],
    doc: &Document,
    params: Bm25Params,
) -> f64 {
    let n = cosheaf.corpus.size() as f64;
    let avgdl = cosheaf.corpus.avg_doc_length;

    query_terms
        .iter()
        .map(|term| {
            let count = doc.term_count(term) as f64;
            let df = cosheaf.document_frequency(term) as f64;

            let idf_val = match df > 0.0 {
                true => ((n - df + 0.5) / (df + 0.5) + 1.0).ln(),
                false => 0.0,
            };

            let length_norm = 1.0 - params.b + params.b * (doc.length as f64 / avgdl);
            let tf_sat = (params.k1 + 1.0) * count / (params.k1 * length_norm + count);

            idf_val * tf_sat
        })
        .sum()
}

#[derive(Debug, Clone)]
pub struct CosheafVerdict {
    pub covariance_holds: bool,
    pub cocycle_holds: bool,
    pub normalization_holds: bool,
    pub checks_performed: usize,
    pub failing_pairs: Vec<(BTreeSet<Term>, BTreeSet<Term>)>,
}

pub fn verify_cosheaf(cosheaf: &InvertedIndexCosheaf) -> CosheafVerdict {
    let terms: Vec<&Term> = cosheaf.corpus.vocabulary.iter().collect();
    let mut covariance_holds = true;
    let mut cocycle_holds = true;
    let mut checks = 0usize;
    let mut failing = Vec::new();

    let empty_set: BTreeSet<Term> = BTreeSet::new();
    let normalization_holds = cosheaf.cosheaf_value(&empty_set).is_empty();

    terms.iter().for_each(|t1| {
        terms.iter().for_each(|t2| {
            let s1: BTreeSet<Term> = [(*t1).clone()].into_iter().collect();
            let s2: BTreeSet<Term> = [(*t1).clone(), (*t2).clone()].into_iter().collect();

            let v1 = cosheaf.cosheaf_value(&s1);
            let v2 = cosheaf.cosheaf_value(&s2);

            match v1.is_subset(&v2) {
                true => {}
                false => {
                    covariance_holds = false;
                    failing.push((s1.clone(), s2.clone()));
                }
            }
            checks += 1;
        });
    });

    terms.iter().for_each(|t1| {
        terms.iter().for_each(|t2| {
            let s1: BTreeSet<Term> = [(*t1).clone()].into_iter().collect();
            let s2: BTreeSet<Term> = [(*t2).clone()].into_iter().collect();
            let union: BTreeSet<Term> = s1.union(&s2).cloned().collect();

            let v_union = cosheaf.cosheaf_value(&union);
            let v1 = cosheaf.cosheaf_value(&s1);
            let v2 = cosheaf.cosheaf_value(&s2);
            let v_manual: BTreeSet<DocId> = v1.union(&v2).cloned().collect();

            match v_union == v_manual {
                true => {}
                false => {
                    cocycle_holds = false;
                }
            }
            checks += 1;
        });
    });

    CosheafVerdict {
        covariance_holds,
        cocycle_holds,
        normalization_holds,
        checks_performed: checks,
        failing_pairs: failing,
    }
}

pub fn detect_synonyms(cosheaf: &InvertedIndexCosheaf) -> Vec<(Term, Term)> {
    let terms: Vec<&Term> = cosheaf.corpus.vocabulary.iter().collect();
    let mut synonyms = Vec::new();

    terms.iter().enumerate().for_each(|(i, t1)| {
        terms.iter().skip(i + 1).for_each(|t2| {
            let s1 = cosheaf.posting_list(t1);
            let s2 = cosheaf.posting_list(t2);
            match s1 == s2 {
                true => synonyms.push(((*t1).clone(), (*t2).clone())),
                false => {}
            }
        });
    });

    synonyms
}

pub fn costalk_h0(cosheaf: &InvertedIndexCosheaf, term: &str) -> usize {
    let docs = cosheaf.posting_list(term);
    let contexts: BTreeSet<Vec<Term>> = docs
        .iter()
        .filter_map(|&doc_id| {
            cosheaf
                .corpus
                .documents
                .iter()
                .find(|d| d.id == doc_id)
                .map(|d| {
                    let mut ctx: Vec<Term> =
                        d.term_set.iter().filter(|t| *t != term).cloned().collect();
                    ctx.sort();
                    ctx
                })
        })
        .collect();

    contexts.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_corpus() -> Corpus {
        Corpus::new(vec![
            Document::new(0, "the cat sat on the mat"),
            Document::new(1, "the dog sat on the log"),
            Document::new(2, "the cat chased the dog"),
            Document::new(3, "birds fly high in the sky"),
            Document::new(4, "the quick brown fox jumps over the lazy dog"),
        ])
    }

    fn build_cosheaf() -> InvertedIndexCosheaf {
        InvertedIndexCosheaf::from_corpus(sample_corpus())
    }

    #[test]
    fn test_cosheaf_normalization() {
        let cosheaf = build_cosheaf();
        let empty: BTreeSet<Term> = BTreeSet::new();
        assert!(
            cosheaf.cosheaf_value(&empty).is_empty(),
            "I*(∅) = ∅ (normalization axiom)"
        );
    }

    #[test]
    fn test_cosheaf_covariance() {
        let cosheaf = build_cosheaf();

        let s1: BTreeSet<Term> = ["cat".into()].into_iter().collect();
        let s2: BTreeSet<Term> = ["cat".into(), "dog".into()].into_iter().collect();

        let v1 = cosheaf.cosheaf_value(&s1);
        let v2 = cosheaf.cosheaf_value(&s2);

        assert!(
            v1.is_subset(&v2),
            "Covariance: I*({{cat}}) ⊆ I*({{cat, dog}})"
        );
    }

    #[test]
    fn test_cosheaf_covariance_all_singletons() {
        let cosheaf = build_cosheaf();
        let verdict = verify_cosheaf(&cosheaf);
        assert!(
            verdict.covariance_holds,
            "Covariance must hold for ALL term-set pairs"
        );
    }

    #[test]
    fn test_cosheaf_cocycle() {
        let cosheaf = build_cosheaf();

        let s_cat: BTreeSet<Term> = ["cat".into()].into_iter().collect();
        let s_dog: BTreeSet<Term> = ["dog".into()].into_iter().collect();
        let s_both: BTreeSet<Term> = ["cat".into(), "dog".into()].into_iter().collect();

        let union_direct = cosheaf.cosheaf_value(&s_both);
        let v_cat = cosheaf.cosheaf_value(&s_cat);
        let v_dog = cosheaf.cosheaf_value(&s_dog);
        let union_manual: BTreeSet<DocId> = v_cat.union(&v_dog).cloned().collect();

        assert_eq!(
            union_direct, union_manual,
            "Cocycle: I*(T₁ ∪ T₂) = I*(T₁) ∪ I*(T₂)"
        );
    }

    #[test]
    fn test_cosheaf_cocycle_all_pairs() {
        let cosheaf = build_cosheaf();
        let verdict = verify_cosheaf(&cosheaf);
        assert!(
            verdict.cocycle_holds,
            "Cocycle condition must hold for ALL term-pair unions"
        );
    }

    #[test]
    fn test_full_cosheaf_verification() {
        let cosheaf = build_cosheaf();
        let verdict = verify_cosheaf(&cosheaf);
        assert!(verdict.covariance_holds, "Covariance");
        assert!(verdict.cocycle_holds, "Cocycle");
        assert!(verdict.normalization_holds, "Normalization");
        assert!(verdict.failing_pairs.is_empty(), "No failures");
        assert!(verdict.checks_performed > 0, "Checks were performed");
    }

    #[test]
    fn test_corestriction_morphism() {
        let cosheaf = build_cosheaf();
        let t1: BTreeSet<Term> = ["the".into()].into_iter().collect();
        let t2: BTreeSet<Term> = ["the".into(), "cat".into()].into_iter().collect();

        let result = cosheaf.corestriction(&t1, &t2);
        assert!(result.is_valid_morphism, "t1 ⊆ t2 is a valid morphism");
        assert!(result.inclusion_holds, "I*(t1) ⊆ I*(t2) must hold");
    }

    #[test]
    fn test_posting_list_the() {
        let cosheaf = build_cosheaf();
        let the_docs = cosheaf.posting_list("the");
        assert_eq!(the_docs.len(), 5, "'the' appears in all 5 documents");
    }

    #[test]
    fn test_posting_list_cat() {
        let cosheaf = build_cosheaf();
        let cat_docs = cosheaf.posting_list("cat");
        assert_eq!(cat_docs.len(), 2, "'cat' appears in 2 documents");
        assert!(cat_docs.contains(&0));
        assert!(cat_docs.contains(&2));
    }

    #[test]
    fn test_idf_common_term() {
        let cosheaf = build_cosheaf();
        let idf_the = idf(&cosheaf, "the");
        assert!(
            idf_the.abs() < 1e-10,
            "idf('the') = ln(|D|/|I*({{the}})|) = ln(1) = 0 for universal term"
        );
    }

    #[test]
    fn test_idf_rare_term() {
        let cosheaf = build_cosheaf();
        let idf_fox = idf(&cosheaf, "fox");
        assert!(
            idf_fox > 1.0,
            "idf('fox') should be high for rare term: got {}",
            idf_fox
        );
        assert!(
            (idf_fox - 5.0_f64.ln()).abs() < 1e-10,
            "idf('fox') = ln(5) ≈ 1.609"
        );
    }

    #[test]
    fn test_idf_monotonicity() {
        let cosheaf = build_cosheaf();
        let idf_the = idf(&cosheaf, "the"); // ubiquitous
        let idf_cat = idf(&cosheaf, "cat"); // medium
        let idf_fox = idf(&cosheaf, "fox"); // rare

        assert!(
            idf_the < idf_cat,
            "idf('the') < idf('cat'): {} < {}",
            idf_the,
            idf_cat
        );
        assert!(
            idf_cat < idf_fox,
            "idf('cat') < idf('fox'): {} < {}",
            idf_cat,
            idf_fox
        );
    }

    #[test]
    fn test_idf_is_inverse_cosheaf_volume() {
        let cosheaf = build_cosheaf();
        let n = cosheaf.corpus.size() as f64;
        cosheaf.corpus.vocabulary.iter().for_each(|term| {
            let df = cosheaf.document_frequency(term) as f64;
            let idf_val = idf(&cosheaf, term);
            let expected = (n / df).ln();
            assert!(
                (idf_val - expected).abs() < 1e-10,
                "idf({}) = log(|D|/|I*({{{}}})|) for all terms",
                term,
                term
            );
        });
    }

    #[test]
    fn test_tfidf_scores_nonzero_for_rare_terms() {
        let cosheaf = build_cosheaf();
        let scores = compute_tfidf(&cosheaf);

        let fox_score = scores.iter().find(|s| s.term == "fox" && s.doc_id == 4);
        assert!(fox_score.is_some(), "fox in doc 4 should have a score");
        assert!(
            fox_score.unwrap().score > 0.0,
            "TF-IDF for rare term 'fox' should be positive"
        );
    }

    #[test]
    fn test_tfidf_score_zero_for_universal_term() {
        let cosheaf = build_cosheaf();
        let scores = compute_tfidf(&cosheaf);

        let the_scores: Vec<&TfIdfScore> = scores.iter().filter(|s| s.term == "the").collect();
        the_scores.iter().for_each(|s| {
            assert!(
                s.score.abs() < 1e-10,
                "TF-IDF('the', d{}) = 0 because idf('the') = 0",
                s.doc_id
            );
        });
    }

    #[test]
    fn test_bm25_saturation() {
        let cosheaf = build_cosheaf();
        let params = Bm25Params::default();
        let scores = compute_bm25(&cosheaf, params);

        scores.iter().for_each(|s| {
            assert!(
                s.tf_saturated <= params.k1 + 1.0 + 1e-10,
                "tf_sat must be bounded by k₁ + 1 = {}, got {}",
                params.k1 + 1.0,
                s.tf_saturated
            );
        });
    }

    #[test]
    fn test_bm25_length_normalization() {
        let cosheaf = build_cosheaf();
        let params = Bm25Params::default();

        let avgdl = cosheaf.corpus.avg_doc_length;
        assert!(avgdl > 0.0, "Average doc length must be positive");

        let scores = compute_bm25(&cosheaf, params);
        scores.iter().for_each(|s| {
            let doc = &cosheaf.corpus.documents[s.doc_id];
            let expected_norm = 1.0 - params.b + params.b * (doc.length as f64 / avgdl);
            assert!(
                (s.length_norm - expected_norm).abs() < 1e-10,
                "Length normalization formula must match"
            );
        });
    }

    #[test]
    fn test_bm25_is_tfidf_variant() {
        let cosheaf = build_cosheaf();

        let extreme_params = Bm25Params { k1: 1e6, b: 0.0 };
        let scores = compute_bm25(&cosheaf, extreme_params);

        scores.iter().for_each(|s| match s.raw_count > 0 {
            true => {
                let expected_approx = s.raw_count as f64;
                let ratio = s.tf_saturated / expected_approx;
                assert!(
                    (ratio - 1.0).abs() < 0.01,
                    "With k₁→∞, b=0, tf_sat ≈ count: ratio = {}",
                    ratio
                );
            }
            false => {}
        });
    }

    #[test]
    fn test_bm25_query_ranking() {
        let cosheaf = build_cosheaf();
        let params = Bm25Params::default();

        let score_0 = bm25_query_score(
            &cosheaf,
            &["cat", "sat"],
            &cosheaf.corpus.documents[0],
            params,
        );
        let score_3 = bm25_query_score(
            &cosheaf,
            &["cat", "sat"],
            &cosheaf.corpus.documents[3],
            params,
        );

        assert!(
            score_0 > score_3,
            "Doc 0 (contains 'cat' and 'sat') should rank higher than doc 3: {} > {}",
            score_0,
            score_3
        );
    }

    #[test]
    fn test_bm25_absent_query_term_zero() {
        let cosheaf = build_cosheaf();
        let params = Bm25Params::default();

        let score = bm25_query_score(&cosheaf, &["xyzzy"], &cosheaf.corpus.documents[0], params);
        assert!(
            score.abs() < 1e-10,
            "BM25 for absent query term should be 0"
        );
    }

    #[test]
    fn test_costalk_polysemy() {
        let cosheaf = build_cosheaf();
        let h0 = costalk_h0(&cosheaf, "sat");
        assert!(
            h0 >= 1,
            "H⁰(costalk_'sat') >= 1: at least one semantic context"
        );
    }

    #[test]
    fn test_synonym_detection() {
        let corpus = Corpus::new(vec![
            Document::new(0, "big large"),
            Document::new(1, "big large great"),
            Document::new(2, "small tiny"),
        ]);
        let cosheaf = InvertedIndexCosheaf::from_corpus(corpus);
        let synonyms = detect_synonyms(&cosheaf);

        let has_big_large = synonyms
            .iter()
            .any(|(a, b)| (a == "big" && b == "large") || (a == "large" && b == "big"));
        assert!(
            has_big_large,
            "'big' and 'large' should be detected as cosheaf-synonyms"
        );
    }

    #[test]
    fn test_idf_cosheaf_section_relationship() {
        let cosheaf = build_cosheaf();

        let mut term_idf: Vec<(Term, f64, usize)> = cosheaf
            .corpus
            .vocabulary
            .iter()
            .map(|t| (t.clone(), idf(&cosheaf, t), cosheaf.document_frequency(t)))
            .collect();
        term_idf.sort_by(|a, b| a.2.cmp(&b.2)); // sort by df ascending

        term_idf.windows(2).for_each(|w| {
            match w[0].2 < w[1].2 {
                true => assert!(
                    w[0].1 >= w[1].1,
                    "idf must decrease as cosheaf section grows: idf({})={} >= idf({})={}",
                    w[0].0,
                    w[0].1,
                    w[1].0,
                    w[1].1
                ),
                false => {} // equal df, equal idf
            }
        });
    }
}
