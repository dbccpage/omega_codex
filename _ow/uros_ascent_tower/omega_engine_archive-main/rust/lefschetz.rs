// ═══════════════════════════════════════════════════════════════════
// Weighted Inner-Product Diagnostic (Ξ-Channel Signal)
// ═══════════════════════════════════════════════════════════════════
//
// Computes a bilinear pairing ⟨α, L·β⟩ on finite-dimensional cochains.
// This is a **weighted inner product**, NOT a full Hard Lefschetz
// theorem implementation — it lacks graded cochain decomposition,
// L: H^p → H^{p+2} degree-shifting structure, and cohomology
// quotient compatibility.
//
// ROLE IN THE Φ₁ → Γ₂ → Ξ PIPELINE:
//   - Φ₁ = acceptance (quotient obstruction)
//   - Γ₂ = local instability (MC residual / closure rupture)
//   - Ξ  = global coherence / routing diagnostic  ← THIS MODULE
//
// INTERPRETATION:
//   - pairing ≠ 0  ⟹  α and β are dual-compatible
//   - defect > 0   ⟹  the pairing deviates from expected duality
//   - Ξ_shift > 0  ⟹  adjacent transitions align (coherent trace)
//   - Ξ_shift ≈ 0  ⟹  incoherent / sparse / discontinuous trace
//
// BOUNDARY:
//   - Lefschetz pairing enters diagnostic / routing only.
//   - It does NOT replace Φ₁ acceptance.
//   - It does NOT make accept/reject decisions.
//   - It MAY influence branch selection in search strategies.
//   - L MUST be structural (shift/adjacency), not learned.

use crate::obstruction_engine::types::coboundary_matrix::CoboundaryMatrix;

// ============================================================================
// Core types
// ============================================================================

/// Result of a Lefschetz pairing computation.
///
/// `pairing`: the raw inner product ⟨α, L·β⟩.
/// `defect`:  |pairing - expected| for a specified target. Zero when
///            the pairing hits its target exactly.
#[derive(Debug, Clone, PartialEq)]
pub struct LefschetzPairing {
    /// ⟨α, L·β⟩
    pub pairing: f64,
    /// |pairing - expected|, zero if no expected value was supplied.
    pub defect: f64,
}

/// Full diagnostic report from a Lefschetz duality check.
///
/// Collects pairings across all degrees and reports aggregate health.
#[derive(Debug, Clone)]
pub struct LefschetzDiagnostic {
    /// Per-degree pairings.
    pub pairings: Vec<LefschetzPairing>,
    /// Sum of all defects.
    pub total_defect: f64,
    /// Whether the pairing structure looks non-degenerate.
    pub non_degenerate: bool,
}

// ============================================================================
// Lefschetz operator
// ============================================================================

/// The Lefschetz operator L, represented as a sparse matrix.
///
/// In Hodge theory on a compact Kähler manifold, L is the wedge product
/// with the Kähler form. On our discrete cochains, it is any sparse
/// endomorphism on the cochain space that mediates the pairing.
///
/// We reuse `CoboundaryMatrix` as the sparse matrix representation
/// (it's the same COO format with `.apply()`).
pub type LefschetzOperator = CoboundaryMatrix;

// ============================================================================
// Pairing computation
// ============================================================================

/// Compute the Lefschetz inner product: ⟨α, L·β⟩.
///
/// `alpha`: a cochain in Hᵖ (or its representative)
/// `beta`:  a cochain in Hⁿ⁻ᵖ
/// `l_operator`: the Lefschetz operator L
///
/// Returns `Err` if L·β fails (dimension mismatch).
pub fn lefschetz_pair(
    alpha: &[f64],
    beta: &[f64],
    l_operator: &LefschetzOperator,
) -> Result<f64, String> {
    let l_beta = l_operator.apply(beta)?;

    if alpha.len() != l_beta.len() {
        return Err(format!(
            "Lefschetz: alpha has dimension {} but L·beta has dimension {}",
            alpha.len(),
            l_beta.len()
        ));
    }

    Ok(alpha.iter().zip(l_beta.iter()).map(|(a, b)| a * b).sum())
}

/// Compute a `LefschetzPairing` with an optional expected value.
///
/// If `expected` is `Some(v)`, `defect = |pairing - v|`.
/// If `expected` is `None`, `defect = 0.0`.
pub fn lefschetz_pair_with_defect(
    alpha: &[f64],
    beta: &[f64],
    l_operator: &LefschetzOperator,
    expected: Option<f64>,
) -> Result<LefschetzPairing, String> {
    let pairing = lefschetz_pair(alpha, beta, l_operator)?;
    let defect = match expected {
        Some(v) => (pairing - v).abs(),
        None => 0.0,
    };
    Ok(LefschetzPairing { pairing, defect })
}

/// Check non-degeneracy: for each basis element eᵢ, pair ⟨eᵢ, L·eᵢ⟩.
///
/// Non-degenerate means every diagonal pairing is nonzero (within tolerance).
/// Returns the full `LefschetzDiagnostic`.
pub fn lefschetz_diagnostic(
    dimension: usize,
    l_operator: &LefschetzOperator,
    tolerance: f64,
) -> Result<LefschetzDiagnostic, String> {
    let mut pairings = Vec::with_capacity(dimension);
    let mut total_defect = 0.0;
    let mut non_degenerate = true;

    for i in 0..dimension {
        let mut basis = vec![0.0; dimension];
        basis[i] = 1.0;

        let pairing = lefschetz_pair(&basis, &basis, l_operator)?;
        let defect = 0.0; // no expected value for basis pairings

        if pairing.abs() < tolerance {
            non_degenerate = false;
            // Defect for degeneracy: distance from nearest nonzero
            let deg_defect = tolerance - pairing.abs();
            total_defect += deg_defect;
            pairings.push(LefschetzPairing {
                pairing,
                defect: deg_defect,
            });
        } else {
            pairings.push(LefschetzPairing { pairing, defect });
        }
    }

    Ok(LefschetzDiagnostic {
        pairings,
        total_defect,
        non_degenerate,
    })
}

// ============================================================================
// Shift Operator — Structural Ξ Baseline
// ============================================================================

/// Construct the shift operator on n-dimensional cochains.
///
/// Matrix form: L[i, i+1] = 1 for i = 0..n-2.
/// All other entries are zero.
///
/// This is the **recommended structural baseline** for Ξ because:
/// - It is non-learned (evaluator-safe)
/// - It captures adjacent-transition alignment
/// - It is independent of the differential d
///
/// # Panics
/// Returns `Err` if `dimension < 1` (degenerate).
pub fn shift_operator(dimension: usize) -> Result<LefschetzOperator, String> {
    use crate::obstruction_engine::types::coboundary_matrix::CoboundaryEntry;

    if dimension == 0 {
        return Err("shift_operator: dimension must be >= 1".into());
    }

    let entries: Vec<CoboundaryEntry> = (0..dimension.saturating_sub(1))
        .map(|i| CoboundaryEntry {
            row: i,
            col: i + 1,
            value: 1,
        })
        .collect();

    CoboundaryMatrix::new(dimension, dimension, entries)
}

/// Compute the raw Ξ coherence score using the shift operator.
///
/// ```text
/// Ξ_raw(a) = Σ a[i] · a[i+1]
/// ```
///
/// Interpretation:
/// - high positive: adjacent transition scores align (coherent trace)
/// - near zero: incoherent / sparse / discontinuous signal
/// - negative: oscillatory signal (only possible if `a` has negative values)
///
/// NOTE: If the cochain `a` is in [0,1] (e.g. from φ-mapping), Ξ will
/// never be negative. Then Ξ measures **smooth adjacent mass**, not
/// oscillation. This is acceptable but should be documented in traces.
pub fn xi_shift_coherence(a: &[f64]) -> Result<f64, String> {
    if a.is_empty() {
        return Err("xi_shift_coherence: empty cochain".into());
    }
    if a.len() == 1 {
        return Ok(0.0); // no adjacent pair
    }
    let l = shift_operator(a.len())?;
    lefschetz_pair(a, a, &l)
}

/// Compute the normalized Ξ coherence score.
///
/// ```text
/// Ξ_norm(a) = Ξ_raw(a) / (||a||² + ε)
/// ```
///
/// Normalization prevents constant high-obstruction traces
/// (e.g., a = [1,1,1,1]) from scoring artificially high.
/// The `eps` parameter prevents division by zero.
///
/// Typical usage: `eps = 1e-12`.
pub fn xi_shift_normalized(a: &[f64], eps: f64) -> Result<f64, String> {
    let raw = xi_shift_coherence(a)?;
    let energy: f64 = a.iter().map(|x| x * x).sum();
    Ok(raw / (energy + eps))
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::coboundary_matrix::{CoboundaryEntry, CoboundaryMatrix};

    /// Identity operator on 3-dim space (I₃).
    fn identity_3() -> LefschetzOperator {
        CoboundaryMatrix::new(
            3,
            3,
            vec![
                CoboundaryEntry {
                    row: 0,
                    col: 0,
                    value: 1,
                },
                CoboundaryEntry {
                    row: 1,
                    col: 1,
                    value: 1,
                },
                CoboundaryEntry {
                    row: 2,
                    col: 2,
                    value: 1,
                },
            ],
        )
        .unwrap()
    }

    /// Signed diagonal operator: diag(1, -1, 1).
    fn signed_diagonal_3() -> LefschetzOperator {
        CoboundaryMatrix::new(
            3,
            3,
            vec![
                CoboundaryEntry {
                    row: 0,
                    col: 0,
                    value: 1,
                },
                CoboundaryEntry {
                    row: 1,
                    col: 1,
                    value: -1,
                },
                CoboundaryEntry {
                    row: 2,
                    col: 2,
                    value: 1,
                },
            ],
        )
        .unwrap()
    }

    /// Zero operator on 2-dim space (degenerate).
    fn zero_2() -> LefschetzOperator {
        CoboundaryMatrix::new(2, 2, vec![]).unwrap()
    }

    // ── Basic pairing ──

    #[test]
    fn identity_pairing_is_dot_product() {
        let l = identity_3();
        let alpha = vec![1.0, 2.0, 3.0];
        let beta = vec![4.0, 5.0, 6.0];

        let p = lefschetz_pair(&alpha, &beta, &l).unwrap();
        // ⟨[1,2,3], I·[4,5,6]⟩ = 1*4 + 2*5 + 3*6 = 32
        assert!((p - 32.0).abs() < 1e-12);
    }

    #[test]
    fn signed_pairing_respects_signs() {
        let l = signed_diagonal_3();
        let alpha = vec![1.0, 2.0, 3.0];
        let beta = vec![1.0, 2.0, 3.0];

        let p = lefschetz_pair(&alpha, &beta, &l).unwrap();
        // ⟨[1,2,3], [1,-2,3]⟩ = 1 - 4 + 9 = 6
        assert!((p - 6.0).abs() < 1e-12);
    }

    #[test]
    fn zero_operator_gives_zero_pairing() {
        let l = zero_2();
        let alpha = vec![1.0, 2.0];
        let beta = vec![3.0, 4.0];

        let p = lefschetz_pair(&alpha, &beta, &l).unwrap();
        assert!((p).abs() < 1e-15);
    }

    // ── Defect computation ──

    #[test]
    fn defect_is_zero_when_no_expected() {
        let l = identity_3();
        let alpha = vec![1.0, 0.0, 0.0];
        let beta = vec![1.0, 0.0, 0.0];

        let result = lefschetz_pair_with_defect(&alpha, &beta, &l, None).unwrap();
        assert!((result.defect).abs() < 1e-15);
        assert!((result.pairing - 1.0).abs() < 1e-12);
    }

    #[test]
    fn defect_measures_distance_from_expected() {
        let l = identity_3();
        let alpha = vec![1.0, 0.0, 0.0];
        let beta = vec![1.0, 0.0, 0.0];

        // Actual pairing = 1.0, expected = 2.0 → defect = 1.0
        let result = lefschetz_pair_with_defect(&alpha, &beta, &l, Some(2.0)).unwrap();
        assert!((result.defect - 1.0).abs() < 1e-12);
    }

    // ── Non-degeneracy diagnostic ──

    #[test]
    fn identity_operator_is_non_degenerate() {
        let l = identity_3();
        let diag = lefschetz_diagnostic(3, &l, 1e-10).unwrap();

        assert!(diag.non_degenerate);
        assert!((diag.total_defect).abs() < 1e-10);
        assert_eq!(diag.pairings.len(), 3);
    }

    #[test]
    fn zero_operator_is_degenerate() {
        let l = zero_2();
        let diag = lefschetz_diagnostic(2, &l, 1e-10).unwrap();

        assert!(!diag.non_degenerate);
        assert!(diag.total_defect > 0.0);
    }

    #[test]
    fn signed_operator_is_non_degenerate() {
        let l = signed_diagonal_3();
        let diag = lefschetz_diagnostic(3, &l, 1e-10).unwrap();

        // diag(1,-1,1) gives pairings [1, -1, 1], all nonzero
        // But CoboundaryMatrix enforces values in {-1, 1}, so this works.
        // Actually, pairing = ⟨eᵢ, L·eᵢ⟩ = L_ii = 1 or -1, both nonzero.
        assert!(diag.non_degenerate);
    }

    // ── Dimension mismatch ──

    #[test]
    fn dimension_mismatch_returns_error() {
        let l = identity_3();
        let alpha = vec![1.0, 2.0]; // 2-dim
        let beta = vec![1.0, 2.0, 3.0]; // 3-dim

        // L·beta succeeds (3→3), but alpha (2-dim) ≠ L·beta (3-dim)
        let result = lefschetz_pair(&alpha, &beta, &l);
        assert!(result.is_err());
    }

    #[test]
    fn lefschetz_is_diagnostic_not_acceptance() {
        // Structural test: Lefschetz pairing enters diagnostic/routing.
        // It does NOT replace Φ₁. This test documents the boundary.
        let l = identity_3();
        let diag = lefschetz_diagnostic(3, &l, 1e-10).unwrap();

        // The diagnostic reports health but makes no accept/reject decision.
        // It returns data, not a boolean verdict.
        assert!(diag.non_degenerate);
        assert!((diag.total_defect).abs() < 1e-10);
        // No accept/reject function exists in this module.
    }

    // ── Shift operator ──

    #[test]
    fn shift_operator_has_correct_structure() {
        let l = shift_operator(4).unwrap();
        // L maps [a,b,c,d] → [b,c,d,0]
        let input = vec![1.0, 2.0, 3.0, 4.0];
        let output = l.apply(&input).unwrap();
        assert!((output[0] - 2.0).abs() < 1e-12);
        assert!((output[1] - 3.0).abs() < 1e-12);
        assert!((output[2] - 4.0).abs() < 1e-12);
        assert!((output[3] - 0.0).abs() < 1e-12);
    }

    #[test]
    fn shift_operator_dimension_1() {
        let l = shift_operator(1).unwrap();
        // 1×1 with no off-diagonal → zero operator
        let output = l.apply(&[5.0]).unwrap();
        assert!((output[0]).abs() < 1e-15);
    }

    #[test]
    fn shift_operator_dimension_0_is_error() {
        assert!(shift_operator(0).is_err());
    }

    // ── Ξ coherence ──

    #[test]
    fn xi_coherence_of_constant_trace() {
        // a = [1, 1, 1, 1]
        // Ξ = 1*1 + 1*1 + 1*1 = 3.0
        let a = vec![1.0, 1.0, 1.0, 1.0];
        let xi = xi_shift_coherence(&a).unwrap();
        assert!((xi - 3.0).abs() < 1e-12);
    }

    #[test]
    fn xi_coherence_of_alternating_trace() {
        // a = [1, -1, 1, -1]
        // Ξ = 1*(-1) + (-1)*1 + 1*(-1) = -3.0
        let a = vec![1.0, -1.0, 1.0, -1.0];
        let xi = xi_shift_coherence(&a).unwrap();
        assert!((xi - (-3.0)).abs() < 1e-12);
    }

    #[test]
    fn xi_coherence_of_single_element() {
        let a = vec![5.0];
        let xi = xi_shift_coherence(&a).unwrap();
        assert!((xi).abs() < 1e-15);
    }

    #[test]
    fn xi_normalized_dampens_constant_trace() {
        // a = [1,1,1,1]: raw = 3.0, energy = 4.0
        // normalized = 3.0 / (4.0 + eps) ≈ 0.75
        let a = vec![1.0, 1.0, 1.0, 1.0];
        let xi_n = xi_shift_normalized(&a, 1e-12).unwrap();
        assert!((xi_n - 0.75).abs() < 1e-6);
    }

    #[test]
    fn xi_normalized_vs_raw_divergence() {
        // High-magnitude constant trace should have lower normalized score
        // than its raw score suggests
        let a_small = vec![0.1, 0.1, 0.1, 0.1];
        let a_big = vec![10.0, 10.0, 10.0, 10.0];

        let n_small = xi_shift_normalized(&a_small, 1e-12).unwrap();
        let n_big = xi_shift_normalized(&a_big, 1e-12).unwrap();

        // Both should be approximately 0.75 (normalized is scale-invariant)
        assert!((n_small - n_big).abs() < 1e-6);
    }

    #[test]
    fn xi_coherence_complements_gamma2() {
        // Structural test: Ξ and Γ₂ detect different signals.
        //
        // a = [1, 1, 1, 1]:  Γ₂ = 0 (no jumps), Ξ = 3.0 (coherent)
        // a = [1, -1, 1, -1]: Γ₂ = 6 (spiky),   Ξ = -3.0 (oscillatory)
        //
        // So Ξ and Γ₂ are complementary: Γ₂ detects spikes/discontinuities,
        // Ξ detects alignment/coherence.
        let smooth = vec![1.0, 1.0, 1.0, 1.0];
        let spiky = vec![1.0, -1.0, 1.0, -1.0];

        let xi_smooth = xi_shift_coherence(&smooth).unwrap();
        let xi_spiky = xi_shift_coherence(&spiky).unwrap();

        assert!(xi_smooth > 0.0, "smooth trace should have positive Ξ");
        assert!(xi_spiky < 0.0, "oscillatory trace should have negative Ξ");
    }
}
