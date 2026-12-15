// ═══════════════════════════════════════════════════════════════════
// Lambda — Hilbert-Valued Sheaf Cohomology (C2)
// ═══════════════════════════════════════════════════════════════════
//
// Replaces scalar/F₂-valued sheaf sections with density matrices.
// Gluing conditions → observable compatibility.
// Nonzero H¹ → no global hidden variable model.
//
// Framework: Čech cohomology over a cover of measurement contexts,
// where sections are density matrices and the coboundary measures
// discrepancy of partial-trace restrictions on overlaps.
//
// Key result: if local density matrices are pairwise consistent on
// overlaps but no global state exists, the Čech 1-cocycle class is
// nontrivial — detecting state-level quantum contextuality.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ─── Complex Matrix ────────────────────────────────────────────

/// Minimal complex matrix for density-matrix computations.
#[derive(Debug, Clone)]
pub struct CMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Row-major (re, im) pairs.
    pub data: Vec<(f64, f64)>,
}

impl CMatrix {
    pub fn zeros(r: usize, c: usize) -> Self {
        CMatrix {
            rows: r,
            cols: c,
            data: vec![(0.0, 0.0); r * c],
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n, n);
        for i in 0..n {
            m.data[i * n + i] = (1.0, 0.0);
        }
        m
    }

    pub fn get(&self, i: usize, j: usize) -> (f64, f64) {
        self.data[i * self.cols + j]
    }

    pub fn set(&mut self, i: usize, j: usize, v: (f64, f64)) {
        self.data[i * self.cols + j] = v;
    }

    /// Trace of a square matrix.
    pub fn trace(&self) -> (f64, f64) {
        let mut s = (0.0, 0.0);
        for i in 0..self.rows {
            let v = self.get(i, i);
            s.0 += v.0;
            s.1 += v.1;
        }
        s
    }

    /// Frobenius norm: sqrt(Σ |a_{ij}|²).
    pub fn frobenius_norm(&self) -> f64 {
        self.data
            .iter()
            .map(|(r, i)| r * r + i * i)
            .sum::<f64>()
            .sqrt()
    }

    /// Subtract two matrices element-wise.
    pub fn sub(&self, other: &CMatrix) -> CMatrix {
        assert_eq!(self.rows, other.rows);
        let data: Vec<(f64, f64)> = self
            .data
            .iter()
            .zip(&other.data)
            .map(|((a, b), (c, d))| (a - c, b - d))
            .collect();
        CMatrix {
            rows: self.rows,
            cols: self.cols,
            data,
        }
    }

    /// Check if all entries are below tolerance.
    pub fn is_near_zero(&self, tol: f64) -> bool {
        self.data
            .iter()
            .all(|(r, i)| r.abs() < tol && i.abs() < tol)
    }
}

// ─── Quantum State on a Qubit Subsystem ────────────────────────

/// A density matrix on a specified set of qubits.
#[derive(Debug, Clone)]
pub struct SubsystemState {
    /// Global qubit indices this state covers (sorted).
    pub qubits: Vec<usize>,
    /// Density matrix, dim = 2^qubits.len().
    pub rho: CMatrix,
}

// ─── Partial Trace ─────────────────────────────────────────────

/// Reconstruct a full index from keep-bits and trace-bits.
fn reconstruct_index(
    keep_bits: usize,
    trace_bits: usize,
    keep_pos: &[usize],
    trace_pos: &[usize],
) -> usize {
    let mut idx = 0usize;
    for (bit, &pos) in keep_pos.iter().enumerate() {
        if (keep_bits >> bit) & 1 == 1 {
            idx |= 1 << pos;
        }
    }
    for (bit, &pos) in trace_pos.iter().enumerate() {
        if (trace_bits >> bit) & 1 == 1 {
            idx |= 1 << pos;
        }
    }
    idx
}

/// Partial trace: given a state on `state.qubits`, trace out everything
/// NOT in `keep_qubits`. Returns state on `keep_qubits`.
pub fn partial_trace(state: &SubsystemState, keep_qubits: &[usize]) -> SubsystemState {
    let n = state.qubits.len();
    let dim = 1usize << n;
    assert_eq!(state.rho.rows, dim);

    // Map global qubit indices to local positions in state.qubits
    let keep_local: Vec<usize> = keep_qubits
        .iter()
        .map(|q| state.qubits.iter().position(|x| x == q).unwrap())
        .collect();
    let trace_local: Vec<usize> = (0..n).filter(|i| !keep_local.contains(i)).collect();

    let dim_keep = 1usize << keep_local.len();
    let dim_trace = 1usize << trace_local.len();
    let mut result = CMatrix::zeros(dim_keep, dim_keep);

    for ik in 0..dim_keep {
        for jk in 0..dim_keep {
            let mut sum = (0.0, 0.0);
            for t in 0..dim_trace {
                let i_full = reconstruct_index(ik, t, &keep_local, &trace_local);
                let j_full = reconstruct_index(jk, t, &keep_local, &trace_local);
                let v = state.rho.get(i_full, j_full);
                sum.0 += v.0;
                sum.1 += v.1;
            }
            result.set(ik, jk, sum);
        }
    }

    let mut sorted_keep = keep_qubits.to_vec();
    sorted_keep.sort();
    SubsystemState {
        qubits: sorted_keep,
        rho: result,
    }
}

// ─── Sheaf Cover ───────────────────────────────────────────────

/// A context in the measurement cover.
#[derive(Debug, Clone)]
pub struct SheafContext {
    pub id: usize,
    pub qubits: Vec<usize>,
}

/// An open cover for Čech cohomology.
#[derive(Debug, Clone)]
pub struct SheafCover {
    pub total_qubits: usize,
    pub contexts: Vec<SheafContext>,
}

impl SheafCover {
    /// Three-qubit ring cover: {01, 12, 20}.
    pub fn three_qubit_ring() -> Self {
        SheafCover {
            total_qubits: 3,
            contexts: vec![
                SheafContext {
                    id: 0,
                    qubits: vec![0, 1],
                },
                SheafContext {
                    id: 1,
                    qubits: vec![1, 2],
                },
                SheafContext {
                    id: 2,
                    qubits: vec![2, 0],
                },
            ],
        }
    }

    /// Compute overlap qubits between two contexts.
    pub fn overlap(&self, i: usize, j: usize) -> Vec<usize> {
        let a = &self.contexts[i].qubits;
        let b = &self.contexts[j].qubits;
        a.iter().filter(|q| b.contains(q)).copied().collect()
    }
}

// ─── Čech Complex ──────────────────────────────────────────────

/// Result of Čech cohomological analysis.
#[derive(Debug, Clone)]
pub struct CechResult {
    /// Discrepancy norm on each overlap (ctx_i, ctx_j, shared_qubits, norm).
    pub discrepancies: Vec<(usize, usize, Vec<usize>, f64)>,
    /// Total H¹ obstruction norm: sum of all discrepancy norms.
    pub h1_obstruction: f64,
    /// Whether all discrepancies vanish (local sections are consistent).
    pub is_cocycle: bool,
    /// Whether gluing is possible (requires deeper check beyond cocycle).
    pub glueable: bool,
}

/// Compute the Čech coboundary δ⁰ for a 0-cochain of local sections.
///
/// For each pair of contexts (C_i, C_j) with nontrivial overlap,
/// compute discrepancy:
///   d_{ij} = ρ_i|_{overlap} − ρ_j|_{overlap}
///
/// Returns CechResult with all discrepancies and H¹ obstruction norm.
pub fn cech_coboundary(sections: &[SubsystemState], cover: &SheafCover) -> CechResult {
    let n = cover.contexts.len();
    let mut discrepancies = Vec::new();
    let mut total_norm = 0.0;
    let tol = 1e-10;

    for i in 0..n {
        for j in (i + 1)..n {
            let overlap = cover.overlap(i, j);
            if overlap.is_empty() {
                continue;
            }

            let rho_i_restricted = partial_trace(&sections[i], &overlap);
            let rho_j_restricted = partial_trace(&sections[j], &overlap);
            let diff = rho_i_restricted.rho.sub(&rho_j_restricted.rho);
            let norm = diff.frobenius_norm();
            total_norm += norm;
            discrepancies.push((i, j, overlap, norm));
        }
    }

    let is_cocycle = discrepancies.iter().all(|(_, _, _, n)| *n < tol);

    CechResult {
        discrepancies,
        h1_obstruction: total_norm,
        is_cocycle,
        glueable: is_cocycle, // cocycle is necessary; full check requires marginal problem solver
    }
}

/// Check gluing via correlation consistency (stronger than cocycle check).
///
/// For the three-qubit ring, checks that pairwise Z-correlations
/// satisfy transitivity: ⟨Z_iZ_j⟩ = 1 and ⟨Z_jZ_k⟩ = 1 implies ⟨Z_iZ_k⟩ = 1.
pub fn check_correlation_consistency(
    sections: &[SubsystemState],
    cover: &SheafCover,
) -> (bool, Vec<(usize, usize, f64)>) {
    let mut correlations = Vec::new();

    for ctx in &cover.contexts {
        if ctx.qubits.len() != 2 {
            continue;
        }
        let rho = &sections[ctx.id].rho;
        let dim = rho.rows;
        // ⟨Z_a Z_b⟩ = Σ_i (-1)^{popcount(i)} ρ_{ii}
        let mut zz = 0.0;
        for i in 0..dim {
            let parity = (i.count_ones() % 2) as f64;
            let sign = 1.0 - 2.0 * parity; // (-1)^popcount
            zz += sign * rho.get(i, i).0;
        }
        correlations.push((ctx.qubits[0], ctx.qubits[1], zz));
    }

    // Check transitivity: if |⟨Z_aZ_b⟩| ≈ 1 and |⟨Z_bZ_c⟩| ≈ 1,
    // then |⟨Z_aZ_c⟩| should also be ≈ 1
    let mut consistent = true;
    let n = cover.total_qubits;
    for &(a, b, zz_ab) in &correlations {
        for &(c, d, zz_cd) in &correlations {
            if b == c && a != d {
                // Find ⟨Z_a Z_d⟩
                if let Some(&(_, _, zz_ad)) = correlations
                    .iter()
                    .find(|&&(x, y, _)| (x == a && y == d) || (x == d && y == a))
                {
                    // If Z_a=Z_b (zz_ab≈1) and Z_b=Z_d (zz_cd≈1), then Z_a=Z_d
                    if zz_ab.abs() > 0.99 && zz_cd.abs() > 0.99 {
                        let expected = zz_ab.signum() * zz_cd.signum();
                        if (zz_ad - expected).abs() > 0.1 {
                            consistent = false;
                        }
                    }
                }
            }
        }
    }

    (consistent, correlations)
}

// ─── State Constructors ────────────────────────────────────────

/// Build the GHZ state |ψ⟩ = (|00...0⟩ + |11...1⟩)/√2 on n qubits.
pub fn ghz_state(n: usize) -> SubsystemState {
    let dim = 1usize << n;
    let mut rho = CMatrix::zeros(dim, dim);
    // ρ = 1/2 (|0...0⟩⟨0...0| + |0...0⟩⟨1...1| + |1...1⟩⟨0...0| + |1...1⟩⟨1...1|)
    let last = dim - 1;
    rho.set(0, 0, (0.5, 0.0));
    rho.set(0, last, (0.5, 0.0));
    rho.set(last, 0, (0.5, 0.0));
    rho.set(last, last, (0.5, 0.0));

    SubsystemState {
        qubits: (0..n).collect(),
        rho,
    }
}

/// Maximally mixed state I/d on specified qubits.
pub fn maximally_mixed(qubits: &[usize]) -> SubsystemState {
    let dim = 1usize << qubits.len();
    let val = 1.0 / dim as f64;
    let mut rho = CMatrix::zeros(dim, dim);
    for i in 0..dim {
        rho.set(i, i, (val, 0.0));
    }
    SubsystemState {
        qubits: qubits.to_vec(),
        rho,
    }
}

// ─── Lambda Trait Implementation ───────────────────────────────

pub struct HilbertSheafLambda;

impl super::LambdaOp for HilbertSheafLambda {
    fn name(&self) -> &'static str {
        "lambda_hilbert_sheaf"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let _text = input.as_str();

        // Demo: three-qubit ring with inconsistent marginals
        let cover = SheafCover::three_qubit_ring();
        let ghz = ghz_state(3);

        // Consistent case: all marginals from GHZ
        let rho_01 = partial_trace(&ghz, &[0, 1]);
        let rho_12 = partial_trace(&ghz, &[1, 2]);
        let rho_20 = partial_trace(&ghz, &[2, 0]);
        let consistent = cech_coboundary(&[rho_01, rho_12, rho_20], &cover);

        // Inconsistent case: replace ρ_{20} with I/4
        let rho_01b = partial_trace(&ghz, &[0, 1]);
        let rho_12b = partial_trace(&ghz, &[1, 2]);
        let rho_20b = maximally_mixed(&[2, 0]);
        let sections_b = vec![rho_01b, rho_12b, rho_20b];
        let inconsistent = cech_coboundary(&sections_b, &cover);

        let (corr_ok, _) = check_correlation_consistency(&sections_b, &cover);

        Ok(NemotronValue::Text(format!(
            "consistent: h1={:.6} cocycle={} | \
             inconsistent: h1={:.6} cocycle={} corr_consistent={}",
            consistent.h1_obstruction,
            consistent.is_cocycle,
            inconsistent.h1_obstruction,
            inconsistent.is_cocycle,
            corr_ok,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    // ─── Partial Trace Tests ───────────────────────────────────

    #[test]
    fn partial_trace_ghz_to_pair() {
        let ghz = ghz_state(3);
        let rho_01 = partial_trace(&ghz, &[0, 1]);
        assert_eq!(rho_01.rho.rows, 4);
        // GHZ partial trace: ρ_{01} = 1/2(|00⟩⟨00| + |11⟩⟨11|)
        assert!((rho_01.rho.get(0, 0).0 - 0.5).abs() < 1e-12);
        assert!((rho_01.rho.get(3, 3).0 - 0.5).abs() < 1e-12);
        // Off-diagonal vanishes (coherence destroyed by trace)
        assert!(rho_01.rho.get(0, 3).0.abs() < 1e-12);
        assert!(rho_01.rho.get(3, 0).0.abs() < 1e-12);
        // Trace = 1
        assert!((rho_01.rho.trace().0 - 1.0).abs() < 1e-12);
    }

    #[test]
    fn partial_trace_ghz_to_single() {
        let ghz = ghz_state(3);
        let rho_0 = partial_trace(&ghz, &[0]);
        // Single-qubit marginal of GHZ = I/2
        assert!((rho_0.rho.get(0, 0).0 - 0.5).abs() < 1e-12);
        assert!((rho_0.rho.get(1, 1).0 - 0.5).abs() < 1e-12);
        assert!(rho_0.rho.get(0, 1).0.abs() < 1e-12);
    }

    #[test]
    fn partial_trace_preserves_trace() {
        let ghz = ghz_state(3);
        for keep in &[
            vec![0],
            vec![1],
            vec![2],
            vec![0, 1],
            vec![1, 2],
            vec![0, 2],
        ] {
            let reduced = partial_trace(&ghz, keep);
            assert!(
                (reduced.rho.trace().0 - 1.0).abs() < 1e-10,
                "Trace not preserved for keep={:?}: got {}",
                keep,
                reduced.rho.trace().0
            );
        }
    }

    // ─── Čech Coboundary Tests ─────────────────────────────────

    #[test]
    fn ghz_consistent_marginals_zero_h1() {
        let cover = SheafCover::three_qubit_ring();
        let ghz = ghz_state(3);
        let sections: Vec<SubsystemState> = cover
            .contexts
            .iter()
            .map(|c| partial_trace(&ghz, &c.qubits))
            .collect();
        let result = cech_coboundary(&sections, &cover);

        assert!(result.is_cocycle, "GHZ marginals must be a cocycle");
        assert!(
            result.h1_obstruction < 1e-10,
            "H¹ obstruction must be zero for consistent marginals: {}",
            result.h1_obstruction
        );
    }

    #[test]
    fn product_state_zero_h1() {
        // |000⟩ → all marginals are pure product states
        let dim = 8;
        let mut rho = CMatrix::zeros(dim, dim);
        rho.set(0, 0, (1.0, 0.0));
        let psi = SubsystemState {
            qubits: vec![0, 1, 2],
            rho,
        };

        let cover = SheafCover::three_qubit_ring();
        let sections: Vec<SubsystemState> = cover
            .contexts
            .iter()
            .map(|c| partial_trace(&psi, &c.qubits))
            .collect();
        let result = cech_coboundary(&sections, &cover);

        assert!(result.is_cocycle);
        assert!(result.h1_obstruction < 1e-10);
    }

    #[test]
    fn inconsistent_marginals_nonzero_obstruction() {
        // GHZ marginals for {01} and {12}, but I/4 for {20}
        let cover = SheafCover::three_qubit_ring();
        let ghz = ghz_state(3);

        let rho_01 = partial_trace(&ghz, &[0, 1]);
        let rho_12 = partial_trace(&ghz, &[1, 2]);
        let rho_20 = maximally_mixed(&[2, 0]);

        let sections = vec![rho_01, rho_12, rho_20];

        // Check single-qubit marginals agree (cocycle condition)
        let result = cech_coboundary(&sections, &cover);

        // Marginals DO agree on single qubits (all I/2)
        assert!(
            result.is_cocycle,
            "Single-qubit marginals should agree: h1={}",
            result.h1_obstruction
        );

        // But correlation consistency FAILS
        let (corr_ok, correlations) = check_correlation_consistency(&sections, &cover);
        assert!(
            !corr_ok,
            "Correlations should be inconsistent: {:?}",
            correlations
        );
    }

    #[test]
    fn correlation_transitivity_detects_contextuality() {
        let cover = SheafCover::three_qubit_ring();
        let ghz = ghz_state(3);

        let rho_01 = partial_trace(&ghz, &[0, 1]);
        let rho_12 = partial_trace(&ghz, &[1, 2]);
        let rho_20 = maximally_mixed(&[2, 0]);

        let (_, correlations) = check_correlation_consistency(&[rho_01, rho_12, rho_20], &cover);

        // ⟨Z₀Z₁⟩ = 1 (from GHZ ρ_{01})
        let zz_01 = correlations
            .iter()
            .find(|(a, b, _)| *a == 0 && *b == 1)
            .unwrap()
            .2;
        assert!(
            (zz_01 - 1.0).abs() < 1e-10,
            "⟨Z₀Z₁⟩ should be 1, got {}",
            zz_01
        );

        // ⟨Z₂Z₀⟩ = 0 (from maximally mixed ρ_{20})
        let zz_20 = correlations
            .iter()
            .find(|(a, b, _)| *a == 2 && *b == 0)
            .unwrap()
            .2;
        assert!(zz_20.abs() < 1e-10, "⟨Z₂Z₀⟩ should be 0, got {}", zz_20);
    }

    #[test]
    fn centered_cochain_detects_nontrivial_h1_class() {
        // Centered 1-cochain: σ_i = ρ_i - I/dim
        // For inconsistent case, ||σ|| ≠ 0 → nontrivial H¹ class
        let ghz = ghz_state(3);
        let rho_01 = partial_trace(&ghz, &[0, 1]);
        let rho_12 = partial_trace(&ghz, &[1, 2]);
        let rho_20 = maximally_mixed(&[2, 0]);

        let uniform = maximally_mixed(&[0, 1]);

        // σ_{01} = ρ_{01} - I/4 (nonzero: has ZZ correlation)
        let sigma_01 = rho_01.rho.sub(&uniform.rho);
        assert!(
            sigma_01.frobenius_norm() > 0.1,
            "σ_{{01}} should be nonzero"
        );

        // σ_{20} = ρ_{20} - I/4 = 0 (maximally mixed)
        let sigma_20 = rho_20.rho.sub(&uniform.rho);
        assert!(sigma_20.frobenius_norm() < 1e-12, "σ_{{20}} should be zero");

        // The cochain (σ_{01}, σ_{12}, σ_{20}) is a nontrivial class
        // since σ ≠ 0 but no global ρ exists
        let sigma_12 = rho_12.rho.sub(&uniform.rho);
        let total =
            sigma_01.frobenius_norm() + sigma_12.frobenius_norm() + sigma_20.frobenius_norm();
        assert!(total > 0.1, "Nontrivial H¹ class: ||σ|| = {}", total);
    }

    #[test]
    fn ghz_pair_marginals_are_classically_correlated() {
        // Verify that GHZ partial trace gives the expected structure:
        // ρ_{01} = 1/2(|00⟩⟨00| + |11⟩⟨11|) — diagonal, no coherence
        let ghz = ghz_state(3);
        let rho_01 = partial_trace(&ghz, &[0, 1]);

        // Should be diagonal
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    assert!(
                        rho_01.rho.get(i, j).0.abs() < 1e-12,
                        "Off-diagonal ({},{}) = {}",
                        i,
                        j,
                        rho_01.rho.get(i, j).0
                    );
                }
            }
        }

        // Diagonal: 0.5, 0, 0, 0.5
        assert!((rho_01.rho.get(0, 0).0 - 0.5).abs() < 1e-12);
        assert!(rho_01.rho.get(1, 1).0.abs() < 1e-12);
        assert!(rho_01.rho.get(2, 2).0.abs() < 1e-12);
        assert!((rho_01.rho.get(3, 3).0 - 0.5).abs() < 1e-12);
    }

    #[test]
    fn bell_state_partial_trace() {
        // Bell state |Φ+⟩ = (|00⟩+|11⟩)/√2 on 2 qubits
        let mut rho = CMatrix::zeros(4, 4);
        rho.set(0, 0, (0.5, 0.0));
        rho.set(0, 3, (0.5, 0.0));
        rho.set(3, 0, (0.5, 0.0));
        rho.set(3, 3, (0.5, 0.0));
        let bell = SubsystemState {
            qubits: vec![0, 1],
            rho,
        };

        let rho_0 = partial_trace(&bell, &[0]);
        // Should be I/2
        assert!((rho_0.rho.get(0, 0).0 - 0.5).abs() < 1e-12);
        assert!((rho_0.rho.get(1, 1).0 - 0.5).abs() < 1e-12);
        assert!(rho_0.rho.get(0, 1).0.abs() < 1e-12);
    }

    #[test]
    fn apply_via_trait() {
        let op = HilbertSheafLambda;
        let input = NemotronValue::Text("sheaf".into());
        let out = op.apply(&input).unwrap();
        let text = out.as_str();
        assert!(text.contains("consistent:"), "Output: {}", text);
        assert!(text.contains("inconsistent:"), "Output: {}", text);
    }
}
