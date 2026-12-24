//! --- yaml
//! title: Lambda Locator
//! file_name: lambda_locator.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L121 — Lambda Locator
//!
//! **Operator:** Searches the tower for lambdas matching a type signature.
//!
//! Given a query signature `(domain_tags, codomain_tags)`, searches a
//! registry of lambda signatures and returns ranked matches.
//!
//! ```text
//! search: (QuerySignature, Registry) → Vec<(LambdaId, MatchScore)>
//! ```

use serde::{Deserialize, Serialize};

/// A lambda's type signature for search.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaEntry {
    pub lambda_id: u32,
    pub name: String,
    pub domain_tags: Vec<String>,
    pub codomain_tags: Vec<String>,
    pub tier: u32,
}

/// A match result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MatchResult {
    pub lambda_id: u32,
    pub name: String,
    pub score: f64,
    pub domain_overlap: usize,
    pub codomain_overlap: usize,
}

/// Search for lambdas matching a query signature.
///
/// Score = (|domain ∩ query_domain| + |codomain ∩ query_codomain|) /
///         (|query_domain| + |query_codomain|)
pub fn search_lambdas(
    registry: &[LambdaEntry],
    query_domain: &[String],
    query_codomain: &[String],
) -> Vec<MatchResult> {
    let total_query = query_domain.len() + query_codomain.len();
    if total_query == 0 {
        return Vec::new();
    }

    let mut results: Vec<MatchResult> = registry
        .iter()
        .map(|entry| {
            let dom_overlap = query_domain
                .iter()
                .filter(|t| entry.domain_tags.contains(t))
                .count();
            let cod_overlap = query_codomain
                .iter()
                .filter(|t| entry.codomain_tags.contains(t))
                .count();
            let score = (dom_overlap + cod_overlap) as f64 / total_query as f64;
            MatchResult {
                lambda_id: entry.lambda_id,
                name: entry.name.clone(),
                score,
                domain_overlap: dom_overlap,
                codomain_overlap: cod_overlap,
            }
        })
        .filter(|r| r.score > 0.0)
        .collect();

    results.sort_by(|a, b| {
        b.score
            .partial_cmp(&a.score)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_match_scores_one() {
        let registry = vec![LambdaEntry {
            lambda_id: 42,
            name: "Foo".into(),
            domain_tags: vec!["f64".into()],
            codomain_tags: vec!["Vec<f64>".into()],
            tier: 3,
        }];
        let results = search_lambdas(&registry, &["f64".into()], &["Vec<f64>".into()]);
        assert_eq!(results.len(), 1);
        assert!((results[0].score - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_no_match_empty() {
        let registry = vec![LambdaEntry {
            lambda_id: 1,
            name: "Bar".into(),
            domain_tags: vec!["String".into()],
            codomain_tags: vec!["bool".into()],
            tier: 1,
        }];
        let results = search_lambdas(&registry, &["f64".into()], &["DMatrix".into()]);
        assert!(results.is_empty());
    }
}
