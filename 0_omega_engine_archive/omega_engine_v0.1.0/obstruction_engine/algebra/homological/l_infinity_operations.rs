// ═══════════════════════════════════════════════════════════════════
// Finite L∞ Operations — Sparse Representation
// ═══════════════════════════════════════════════════════════════════
//
// Complements the LInfinityAlgebra trait in l_infinity.rs with a
// concrete, finite, sparse representation of L∞ operations suitable
// for computational identity checking.
//
// This is algebraic machinery.
// MUST NOT be used for acceptance, scoring, ranking, or descent.

/// A single term in an L∞ operation: coefficient · (inputs → output).
#[derive(Debug, Clone, PartialEq)]
pub struct LInfinityTerm {
    /// Generator IDs consumed.
    pub inputs: Vec<String>,
    /// Generator ID produced.
    pub output: String,
    /// Integer coefficient (may be negative from Koszul signs).
    pub coefficient: i64,
}

/// A sparse, finite L∞ operation of fixed arity.
#[derive(Debug, Clone)]
pub struct LInfinityOperation {
    /// Arity k of this operation ℓ_k.
    pub arity: usize,
    /// The nonzero terms.
    pub terms: Vec<LInfinityTerm>,
}

impl LInfinityOperation {
    /// Evaluate ℓ_k on a tuple of input generator IDs.
    ///
    /// Returns all (output_id, coefficient) pairs that match the inputs.
    pub fn evaluate(&self, inputs: &[String]) -> Vec<(String, i64)> {
        if inputs.len() != self.arity {
            return Vec::new();
        }
        self.terms
            .iter()
            .filter(|t| t.inputs == inputs)
            .map(|t| (t.output.clone(), t.coefficient))
            .collect()
    }
}

/// Check the generalized Jacobi / L∞ identity at arity n.
///
/// ∑_{i+j=n+1} ∑_σ χ(σ) ℓ_j(ℓ_i(x_{σ(1)},...), x_{σ(j+1)}, ...) = 0
///
/// This is a **finite algebraic check** — it does not prove analytic
/// transversality or compactness. It only checks the combinatorial
/// identity on the given operations and generators.
///
/// Returns true if the identity holds (all output coefficients sum to zero).
pub fn check_l_infinity_identity_arity_2(
    l1: &LInfinityOperation,
    l2: &LInfinityOperation,
    generator_a: &str,
    generator_b: &str,
) -> bool {
    // Identity at n=2:
    //   ℓ_1(ℓ_2(a,b)) + ℓ_2(ℓ_1(a), b) + ℓ_2(a, ℓ_1(b)) = 0
    //
    // Collect all output contributions and check they cancel.

    let mut contributions: std::collections::HashMap<String, i64> =
        std::collections::HashMap::new();

    let a = generator_a.to_string();
    let b = generator_b.to_string();

    // Term 1: ℓ_1(ℓ_2(a, b))
    for (mid, c2) in l2.evaluate(&[a.clone(), b.clone()]) {
        for (out, c1) in l1.evaluate(&[mid]) {
            *contributions.entry(out).or_insert(0) += c1 * c2;
        }
    }

    // Term 2: ℓ_2(ℓ_1(a), b)
    for (l1a, c1) in l1.evaluate(&[a.clone()]) {
        for (out, c2) in l2.evaluate(&[l1a, b.clone()]) {
            *contributions.entry(out).or_insert(0) += c1 * c2;
        }
    }

    // Term 3: ℓ_2(a, ℓ_1(b))
    for (l1b, c1) in l1.evaluate(&[b.clone()]) {
        for (out, c2) in l2.evaluate(&[a.clone(), l1b]) {
            *contributions.entry(out).or_insert(0) += c1 * c2;
        }
    }

    contributions.values().all(|&v| v == 0)
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trivial_l1_l1_is_zero() {
        // ℓ_1 = 0 everywhere → identity trivially holds.
        let l1 = LInfinityOperation {
            arity: 1,
            terms: vec![],
        };
        let l2 = LInfinityOperation {
            arity: 2,
            terms: vec![],
        };
        assert!(check_l_infinity_identity_arity_2(&l1, &l2, "a", "b"));
    }

    #[test]
    fn nontrivial_differential_identity_holds() {
        // ℓ_1(a) = b, ℓ_1(b) = 0, ℓ_2 = 0
        // Identity: ℓ_1(ℓ_2(a,b)) + ℓ_2(ℓ_1(a),b) + ℓ_2(a,ℓ_1(b)) = 0 + 0 + 0 = 0 ✓
        let l1 = LInfinityOperation {
            arity: 1,
            terms: vec![LInfinityTerm {
                inputs: vec!["a".into()],
                output: "b".into(),
                coefficient: 1,
            }],
        };
        let l2 = LInfinityOperation {
            arity: 2,
            terms: vec![],
        };
        assert!(check_l_infinity_identity_arity_2(&l1, &l2, "a", "b"));
    }

    #[test]
    fn broken_identity_detected() {
        // ℓ_1 = 0, ℓ_2(a,b) = c with coefficient 1
        // Identity: ℓ_1(c) + ℓ_2(0,b) + ℓ_2(a,0) = 0 + 0 + 0 = 0
        // But if ℓ_1(c) = d with coefficient 1, then d ≠ 0 → broken if no cancellation.
        let l1 = LInfinityOperation {
            arity: 1,
            terms: vec![LInfinityTerm {
                inputs: vec!["c".into()],
                output: "d".into(),
                coefficient: 1,
            }],
        };
        let l2 = LInfinityOperation {
            arity: 2,
            terms: vec![LInfinityTerm {
                inputs: vec!["a".into(), "b".into()],
                output: "c".into(),
                coefficient: 1,
            }],
        };
        // ℓ_1(ℓ_2(a,b)) = ℓ_1(c) = d, no cancellation → identity fails
        assert!(!check_l_infinity_identity_arity_2(&l1, &l2, "a", "b"));
    }

    #[test]
    fn evaluate_returns_matching_terms_only() {
        let op = LInfinityOperation {
            arity: 2,
            terms: vec![
                LInfinityTerm {
                    inputs: vec!["a".into(), "b".into()],
                    output: "c".into(),
                    coefficient: 3,
                },
                LInfinityTerm {
                    inputs: vec!["x".into(), "y".into()],
                    output: "z".into(),
                    coefficient: -1,
                },
            ],
        };
        let result = op.evaluate(&["a".to_string(), "b".to_string()]);
        assert_eq!(result.len(), 1);
        assert_eq!(result[0], ("c".to_string(), 3));
    }
}
