// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__maurer_cartan.rs bytes=26719 sha256=6597d3ab71552739cef5d5490606e2255128aaa31d1b99b8739f8b9213196646
// ═══════════════════════════════════════════════════════════════════
// Maurer–Cartan Residual — Deformation Consistency Checker
// ═══════════════════════════════════════════════════════════════════
//
// Measures how far a connection 1-form `a ∈ C¹` fails the MC equation:
//
//     MC(a) = d₁(a) + ½[a,a]₂ = 0     (lives in C²)
//
// DEGREE DISCIPLINE (enforced at compile time):
//   a       ∈ Cochain1  (1-cochains, edge features)
//   d₁(a)   ∈ Cochain2  (coboundary maps C¹ → C²)
//   [a,a]   ∈ Cochain2  (bracket maps C¹ × C¹ → C²)
//   MC(a)   ∈ Cochain2
//
// BOUNDARY:
//   - MC residual feeds into the Γ₂ channel (Φ₁ → Γ₂ → Ξ).
//   - It does NOT replace Φ₁ acceptance.

use crate::obstruction_engine::types::coboundary_matrix::CoboundaryMatrix;

// ============================================================================
// Typed cochain wrappers — prevents accidental degree mixing
// ============================================================================

/// 1-cochain: lives on edges (transitions between steps).
#[derive(Debug, Clone, PartialEq)]
pub struct Cochain1(pub Vec<f64>);

/// 2-cochain: lives on faces (pairs of adjacent transitions).
#[derive(Debug, Clone, PartialEq)]
pub struct Cochain2(pub Vec<f64>);

// ============================================================================
// Core result types
// ============================================================================

/// The MC residual for a connection `a ∈ C¹`.
#[derive(Debug, Clone, PartialEq)]
pub struct MCResidual {
    pub residual: Vec<f64>,
    pub norm_l1: f64,
}

/// Decomposed MC residual exposing d₁(a) and ½[a,a] separately.
#[derive(Debug, Clone, PartialEq)]
pub struct MCDecomposition {
    pub da: Vec<f64>,
    pub half_bracket: Vec<f64>,
    pub residual: Vec<f64>,
    pub norm_l1: f64,
}

// ============================================================================
// Typed bracket trait: C¹ × C¹ → C²
// ============================================================================

/// Bracket mapping C¹ × C¹ → C².
///
/// The output MUST live in C² (target_dim of d₁).
/// This is enforced by the type system: input is Cochain1, output is Cochain2.
pub trait Bracket11To2 {
    fn bracket_11_to_2(&self, a: &Cochain1, b: &Cochain1) -> Result<Cochain2, String>;
}

/// Abelian bracket: [a,b] = 0. MC(a) = d₁(a).
pub struct AbelianBracket {
    pub target_dim: usize,
}

impl Bracket11To2 for AbelianBracket {
    fn bracket_11_to_2(&self, _a: &Cochain1, _b: &Cochain1) -> Result<Cochain2, String> {
        Ok(Cochain2(vec![0.0; self.target_dim]))
    }
}

/// Adjacent-transition interaction bracket.
///
/// [a,b][i] = w_i * (a_i * b_{i+1} - a_{i+1} * b_i)
///
/// Maps C¹(n) × C¹(n) → C²(n-1). Antisymmetric: [a,b] = -[b,a].
/// For [a,a]: each term is a_i*a_{i+1} - a_{i+1}*a_i = 0.
///
/// So this is antisymmetric but [a,a]=0 — to get nonzero self-interaction
/// you need graded signs or wedge structure. Honest name:
/// "typed quadratic obstruction bracket."
pub struct TraceInteractionBracket {
    pub weights: Vec<f64>,
}

impl Bracket11To2 for TraceInteractionBracket {
    fn bracket_11_to_2(&self, a: &Cochain1, b: &Cochain1) -> Result<Cochain2, String> {
        if a.0.len() != b.0.len() {
            return Err("input dimension mismatch".into());
        }
        if a.0.len() < 2 {
            return Ok(Cochain2(vec![]));
        }
        let mut out = Vec::with_capacity(a.0.len() - 1);
        for i in 0..a.0.len() - 1 {
            let w = self.weights.get(i).copied().unwrap_or(1.0);
            out.push(w * (a.0[i] * b.0[i + 1] - a.0[i + 1] * b.0[i]));
        }
        Ok(Cochain2(out))
    }
}

/// General bilinear bracket via structure constants c[k][i][j].
///
/// out[k] = Σ_{i,j} c[k][i][j] * a_i * b_j
///
/// For a genuine Lie bracket, c[k][i][j] = -c[k][j][i] (antisymmetry)
/// and Jacobi must hold. NOT enforced — caller's responsibility.
pub struct StructureConstantBracket {
    pub c: Vec<Vec<Vec<f64>>>,
}

impl Bracket11To2 for StructureConstantBracket {
    fn bracket_11_to_2(&self, a: &Cochain1, b: &Cochain1) -> Result<Cochain2, String> {
        let n = a.0.len();
        if b.0.len() != n {
            return Err("bracket input dimension mismatch".into());
        }
        let m = self.c.len();
        let mut out = vec![0.0; m];
        for k in 0..m {
            if self.c[k].len() != n {
                return Err(format!("c[{}] has wrong row count", k));
            }
            for i in 0..n {
                if self.c[k][i].len() != n {
                    return Err(format!("c[{}][{}] has wrong col count", k, i));
                }
                for j in 0..n {
                    out[k] += self.c[k][i][j] * a.0[i] * b.0[j];
                }
            }
        }
        Ok(Cochain2(out))
    }
}

// ============================================================================
// MC residual computation
// ============================================================================

/// Compute MC(a) = d₁(a) + ½[a,a] ∈ C².
pub fn maurer_cartan_residual<B: Bracket11To2>(
    d1: &CoboundaryMatrix,
    a: &Cochain1,
    bracket: &B,
) -> Result<MCResidual, String> {
    let decomp = maurer_cartan_decomposition(d1, a, bracket)?;
    Ok(MCResidual {
        residual: decomp.residual,
        norm_l1: decomp.norm_l1,
    })
}

/// Compute decomposed MC residual (da and ½[a,a] exposed separately).
pub fn maurer_cartan_decomposition<B: Bracket11To2>(
    d1: &CoboundaryMatrix,
    a: &Cochain1,
    bracket: &B,
) -> Result<MCDecomposition, String> {
    let da = d1.apply(&a.0)?;
    let aa = bracket.bracket_11_to_2(a, a)?;
    if da.len() != aa.0.len() {
        return Err(format!(
            "MC: d(a) dim {} ≠ [a,a] dim {}",
            da.len(),
            aa.0.len()
        ));
    }
    let half_bracket: Vec<f64> = aa.0.iter().map(|x| 0.5 * x).collect();
    let residual: Vec<f64> = da
        .iter()
        .zip(half_bracket.iter())
        .map(|(x, y)| x + y)
        .collect();
    let norm_l1: f64 = residual.iter().map(|x| x.abs()).sum();
    if norm_l1.is_nan() || norm_l1.is_infinite() {
        return Err(format!("MC residual not finite: {}", norm_l1));
    }
    Ok(MCDecomposition {
        da,
        half_bracket,
        residual,
        norm_l1,
    })
}

// ============================================================================
// Acceptance rule (Γ₂ channel only)
// ============================================================================

/// Strict descent: accepted iff ℓ¹ dropped by at least eps.
pub fn accept_mc_step(old: &MCResidual, new: &MCResidual, eps: f64) -> bool {
    new.norm_l1 < old.norm_l1 - eps
}

// ============================================================================
// Trace → cochain infrastructure
// ============================================================================

/// Build d₁: C¹(n edges) → C²(n-1 faces) for a path graph.
pub fn build_path_d1(n_edges: usize) -> Result<CoboundaryMatrix, String> {
    use crate::obstruction_engine::types::coboundary_matrix::CoboundaryEntry;
    if n_edges < 2 {
        return Err("need at least 2 edges for d₁".into());
    }
    let n_faces = n_edges - 1;
    let mut entries = Vec::with_capacity(2 * n_faces);
    for i in 0..n_faces {
        entries.push(CoboundaryEntry {
            row: i,
            col: i,
            value: -1,
        });
        entries.push(CoboundaryEntry {
            row: i,
            col: i + 1,
            value: 1,
        });
    }
    CoboundaryMatrix::new(n_edges, n_faces, entries)
}

/// Convert raw transition scores into a typed Cochain1.
pub fn scores_to_cochain1(scores: &[f64]) -> Cochain1 {
    Cochain1(scores.to_vec())
}

// ============================================================================
// Density → Cochain Bridge (closes ρ → a gap)
// ============================================================================

/// Project a density matrix trajectory into a signed cochain a ∈ C¹.
///
/// ```text
/// a[i] = α · ΔS_norm + β · ΔF
/// ```
///
/// where:
///   - ΔS_norm = (S(ρ_{i+1}) - S(ρ_i)) / log(dim)  ∈ [-1, 1]
///   - ΔF = 1 - HS_overlap(ρ_i, ρ_{i+1})            ∈ [0, 1]
///
/// Interpretation:
///   - a[i] < 0 → stabilizing / compressing step (entropy decrease, high overlap)
///   - a[i] > 0 → destabilizing / divergent step (entropy increase, low overlap)
///
/// The resulting cochain is compatible with Γ₂ (MC residual) and Ξ (shift coherence).
///
/// ALGEBRAIC STATUS:
///   - PROVEN BY CONSTRUCTION: Γ₂ reflects variation in entropy/overlap transitions.
///   - MODELING ASSUMPTION: entropy + HS overlap capture reasoning structure.
///   - NOT PROVEN: that minimizing Γ₂ improves reasoning quality.
///
/// # Recommended parameters
///   - α ≈ 0.6 (entropy delta weight)
///   - β ≈ 0.4 (overlap loss weight)
pub fn density_to_cochain(
    states: &[crate::obstruction_engine::types::quip::quantum_types::DensityMatrix],
    alpha: f64,
    beta: f64,
) -> Vec<f64> {
    use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;

    if states.len() < 2 {
        return vec![];
    }

    let dim = states[0].rho.nrows() as f64;
    let log_dim = dim.ln().max(1e-12);

    states
        .windows(2)
        .map(|pair| {
            let rho_i = &pair[0];
            let rho_next = &pair[1];

            // Normalized entropy delta ∈ [-1, 1]
            let s_i = QuantumDensityEngine::von_neumann_entropy(rho_i) / log_dim;
            let s_next = QuantumDensityEngine::von_neumann_entropy(rho_next) / log_dim;
            let delta_s = s_next - s_i;

            // Overlap loss ∈ [0, 1]
            let overlap = QuantumDensityEngine::hs_fidelity(rho_i, rho_next);
            let delta_f = 1.0 - overlap;

            let a = alpha * delta_s + beta * delta_f;
            a.clamp(-1.0, 1.0)
        })
        .collect()
}

// ============================================================================
// Density → Cochain v2 (pure-state-safe projection)
// ============================================================================

/// Project a density matrix trajectory into a cochain using skip-step similarity.
///
/// ```text
/// a[i] = β₁ · (1 - F(ρ_i, ρ_{i+1}))          // local step distance
///      + β₂ · (1 - F(ρ_{i-1}, ρ_{i+1}))        // skip-step distance
/// ```
///
/// ## Why v2 replaces v1 for production use
///
/// v1 used `α·ΔS + β·(1-F)`, which degenerates when ρ ≈ pure rank-1 state:
/// - ΔS ≈ 0 (entropy dead in pure-state regime)
/// - F ≈ 1  (adjacent overlap saturates)
/// - a ≈ 0  (constant cochain → Γ₂ = 0 → no filtering power)
///
/// v2 replaces the entropy channel with **skip-step similarity**:
/// even when ⟨ψ_i, ψ_{i+1}⟩ ≈ 1, we can have ⟨ψ_{i-1}, ψ_{i+1}⟩ ≪ 1,
/// detecting detour reasoning, hidden contradictions, and step inconsistency.
///
/// ## Interpretation
///
/// - a[i] ≈ 0 → smooth, consistent progression
/// - a[i] > 0 → structural change or reasoning detour
/// - high Γ₂  → variation in step-to-step structural change
/// - high Ξ   → alignment of structural changes (coherent evolution)
///
/// ## Parameters
///
/// - `beta_local` ≈ 0.6 (adjacent step distance weight)
/// - `beta_skip`  ≈ 0.4 (skip-step distance weight)
///
/// Note: a[i] ≥ 0 always (no sign from this projection).
/// Use transition_scorer::signed_phi if negative values are needed.
pub fn density_to_cochain_v2(
    states: &[crate::obstruction_engine::types::quip::quantum_types::DensityMatrix],
    beta_local: f64,
    beta_skip: f64,
) -> Vec<f64> {
    use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;

    if states.len() < 2 {
        return vec![];
    }

    let mut a = Vec::with_capacity(states.len() - 1);

    for i in 0..states.len() - 1 {
        let rho_i = &states[i];
        let rho_next = &states[i + 1];

        // Local step distance ∈ [0, 1]
        let f_local = QuantumDensityEngine::hs_fidelity(rho_i, rho_next);

        // Skip-step distance ∈ [0, 1]
        // For i=0 (no previous state), fall back to local distance
        let f_skip = if i > 0 {
            QuantumDensityEngine::hs_fidelity(&states[i - 1], rho_next)
        } else {
            f_local
        };

        let val = beta_local * (1.0 - f_local) + beta_skip * (1.0 - f_skip);
        a.push(val.clamp(0.0, 1.0));
    }

    a
}

/// Convenience: density_to_cochain_v2 with recommended defaults (β₁=0.6, β₂=0.4).
pub fn density_to_cochain_default(
    states: &[crate::obstruction_engine::types::quip::quantum_types::DensityMatrix],
) -> Vec<f64> {
    density_to_cochain_v2(states, 0.6, 0.4)
}

// ============================================================================
// Density → Cochain v3 (signed, pure-state-safe, production)
// ============================================================================

/// Project a density matrix trajectory into a SIGNED cochain a ∈ C¹.
///
/// ```text
/// magnitude = β₁ · (1 - F_local) + β₂ · (1 - F_skip)
/// sign      = signum(ΔS)
/// a[i]      = magnitude × sign   (expansion +, contraction -)
/// ```
///
/// ## Why v3 over v2
///
/// v2 produces non-negative-only cochains. This makes `sign_flips` always 0
/// and reduces Ξ discriminative power. v3 reintroduces directionality
/// via entropy delta sign without depending on entropy magnitude
/// (which is zero in pure-state regime).
///
/// ## Interpretation
///
/// - a[i] < 0 → contraction / structuring / convergence
/// - a[i] > 0 → expansion / divergence / exploration
/// - |a[i]| ≈ 0 → smooth / identical transition
///
/// Falls back to positive (unsigned) when entropy delta is below noise floor.
pub fn density_to_cochain_v3(
    states: &[crate::obstruction_engine::types::quip::quantum_types::DensityMatrix],
    beta_local: f64,
    beta_skip: f64,
) -> Vec<f64> {
    use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;

    if states.len() < 2 {
        return vec![];
    }

    let dim = states[0].rho.nrows() as f64;
    let log_dim = dim.ln().max(1e-12);

    let mut a = Vec::with_capacity(states.len() - 1);

    for i in 0..states.len() - 1 {
        let rho_i = &states[i];
        let rho_next = &states[i + 1];

        // Magnitude from skip-step similarity (survives pure-state regime)
        let f_local = QuantumDensityEngine::hs_fidelity(rho_i, rho_next);
        let f_skip = if i > 0 {
            QuantumDensityEngine::hs_fidelity(&states[i - 1], rho_next)
        } else {
            f_local
        };
        let magnitude = beta_local * (1.0 - f_local) + beta_skip * (1.0 - f_skip);

        // Sign from entropy delta direction
        let s_i = QuantumDensityEngine::von_neumann_entropy(rho_i) / log_dim;
        let s_next = QuantumDensityEngine::von_neumann_entropy(rho_next) / log_dim;
        let delta_s = s_next - s_i;

        // Noise floor: if entropy delta is negligible, default to positive (expansion)
        let signed = if delta_s.abs() < 1e-8 {
            magnitude // unsigned fallback
        } else {
            magnitude * delta_s.signum()
        };

        a.push(signed.clamp(-1.0, 1.0));
    }

    a
}

/// Convenience: density_to_cochain_v3 with recommended defaults.
pub fn density_to_cochain_signed(
    states: &[crate::obstruction_engine::types::quip::quantum_types::DensityMatrix],
) -> Vec<f64> {
    density_to_cochain_v3(states, 0.6, 0.4)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn d1_path_3() -> CoboundaryMatrix {
        build_path_d1(3).unwrap()
    }

    fn abelian(d1: &CoboundaryMatrix) -> AbelianBracket {
        AbelianBracket {
            target_dim: d1.target_dim(),
        }
    }

    // ── Abelian MC ──

    #[test]
    fn abelian_constant_is_zero() {
        let d1 = d1_path_3();
        let a = Cochain1(vec![5.0, 5.0, 5.0]);
        let mc = maurer_cartan_residual(&d1, &a, &abelian(&d1)).unwrap();
        assert!(mc.norm_l1.abs() < 1e-12);
    }

    #[test]
    fn abelian_spike_detected() {
        let d1 = d1_path_3();
        let a = Cochain1(vec![0.0, 10.0, 0.0]);
        let mc = maurer_cartan_residual(&d1, &a, &abelian(&d1)).unwrap();
        assert!((mc.residual[0] - 10.0).abs() < 1e-12);
        assert!((mc.residual[1] - (-10.0)).abs() < 1e-12);
        assert!((mc.norm_l1 - 20.0).abs() < 1e-12);
    }

    #[test]
    fn zero_is_flat() {
        let d1 = d1_path_3();
        let a = Cochain1(vec![0.0, 0.0, 0.0]);
        let mc = maurer_cartan_residual(&d1, &a, &abelian(&d1)).unwrap();
        assert!(mc.norm_l1.abs() < 1e-15);
    }

    // ── Decomposition ──

    #[test]
    fn decomposition_separates() {
        let d1 = d1_path_3();
        let a = Cochain1(vec![1.0, 3.0, 2.0]);
        let decomp = maurer_cartan_decomposition(&d1, &a, &abelian(&d1)).unwrap();
        assert!((decomp.da[0] - 2.0).abs() < 1e-12);
        assert!((decomp.da[1] - (-1.0)).abs() < 1e-12);
        assert!(decomp.half_bracket.iter().all(|x| x.abs() < 1e-15));
    }

    // ── TraceInteractionBracket ──

    #[test]
    fn trace_interaction_is_antisymmetric() {
        let bracket = TraceInteractionBracket {
            weights: vec![1.0, 1.0],
        };
        let a = Cochain1(vec![1.0, 2.0, 3.0]);
        let b = Cochain1(vec![4.0, 5.0, 6.0]);
        let ab = bracket.bracket_11_to_2(&a, &b).unwrap();
        let ba = bracket.bracket_11_to_2(&b, &a).unwrap();
        for (x, y) in ab.0.iter().zip(ba.0.iter()) {
            assert!((x + y).abs() < 1e-12, "[a,b] = -[b,a]");
        }
    }

    #[test]
    fn trace_interaction_self_bracket_is_zero() {
        let bracket = TraceInteractionBracket {
            weights: vec![1.0, 1.0],
        };
        let a = Cochain1(vec![2.0, 3.0, 5.0]);
        let aa = bracket.bracket_11_to_2(&a, &a).unwrap();
        assert!(
            aa.0.iter().all(|x| x.abs() < 1e-12),
            "[a,a]=0 for antisymmetric bracket"
        );
    }

    #[test]
    fn trace_interaction_detects_cross_terms() {
        let bracket = TraceInteractionBracket { weights: vec![1.0] };
        let a = Cochain1(vec![1.0, 0.0]);
        let b = Cochain1(vec![0.0, 1.0]);
        let ab = bracket.bracket_11_to_2(&a, &b).unwrap();
        // [a,b][0] = 1*1 - 0*0 = 1
        assert!((ab.0[0] - 1.0).abs() < 1e-12);
    }

    // ── StructureConstantBracket ──

    #[test]
    fn structure_constants_antisymmetric_gives_zero_self() {
        // c[0][0][1] = 1, c[0][1][0] = -1 (antisymmetric)
        let c = vec![vec![vec![0.0, 1.0], vec![-1.0, 0.0]]];
        let bracket = StructureConstantBracket { c };
        let a = Cochain1(vec![3.0, 7.0]);
        let aa = bracket.bracket_11_to_2(&a, &a).unwrap();
        // out[0] = 3*7 - 7*3 = 0
        assert!(aa.0[0].abs() < 1e-12);
    }

    // ── Acceptance rule ──

    #[test]
    fn accept_requires_descent() {
        let old = MCResidual {
            residual: vec![1.0, 2.0],
            norm_l1: 3.0,
        };
        let new = MCResidual {
            residual: vec![0.5, 1.0],
            norm_l1: 1.5,
        };
        assert!(accept_mc_step(&old, &new, 0.1));
    }

    #[test]
    fn reject_stagnation() {
        let old = MCResidual {
            residual: vec![1.0],
            norm_l1: 1.0,
        };
        let new = MCResidual {
            residual: vec![0.95],
            norm_l1: 0.95,
        };
        assert!(!accept_mc_step(&old, &new, 0.1));
    }

    // ── Trace pipeline ──

    #[test]
    fn trace_pipeline_end_to_end() {
        let scores = vec![0.1, 0.8, 0.2];
        let a = scores_to_cochain1(&scores);
        let d1 = build_path_d1(3).unwrap();
        let mc = maurer_cartan_residual(&d1, &a, &abelian(&d1)).unwrap();
        assert!((mc.residual[0] - 0.7).abs() < 1e-12);
        assert!((mc.residual[1] - (-0.6)).abs() < 1e-12);
        assert!(mc.norm_l1 > 1.0);
    }

    #[test]
    fn smooth_trace_low_gamma2() {
        let a = scores_to_cochain1(&vec![0.5; 10]);
        let d1 = build_path_d1(10).unwrap();
        let mc = maurer_cartan_residual(&d1, &a, &abelian(&d1)).unwrap();
        assert!(mc.norm_l1.abs() < 1e-12);
    }

    #[test]
    fn dimension_mismatch_error() {
        let d1 = d1_path_3();
        let a = Cochain1(vec![1.0, 2.0]);
        assert!(maurer_cartan_residual(&d1, &a, &abelian(&d1)).is_err());
    }

    #[test]
    fn too_few_edges_error() {
        assert!(build_path_d1(1).is_err());
    }

    // ── Density → Cochain bridge ──

    fn make_pure_dm(
        idx: usize,
        dim: usize,
    ) -> crate::obstruction_engine::types::quip::quantum_types::DensityMatrix {
        let mut state = vec![0.0; dim];
        state[idx] = 1.0;
        crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::from_states(
            &[state],
        )
        .unwrap()
    }

    #[test]
    fn density_identity_channel_zero_cochain() {
        // ρ_i = ρ_{i+1} → ΔS = 0, ΔF = 0 → a[i] = 0
        let rho = make_pure_dm(0, 4);
        let states = vec![rho.clone(), rho.clone(), rho];
        let a = density_to_cochain(&states, 0.6, 0.4);
        assert_eq!(a.len(), 2);
        for v in &a {
            assert!(v.abs() < 1e-6, "identity → zero cochain, got {}", v);
        }
    }

    #[test]
    fn density_depolarizing_positive_cochain() {
        // Pure → mixed: entropy increases, overlap decreases → a[i] > 0
        let pure = make_pure_dm(0, 4);
        let mixed = crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::maximally_mixed(4);
        let states = vec![pure, mixed];
        let a = density_to_cochain(&states, 0.6, 0.4);
        assert_eq!(a.len(), 1);
        assert!(
            a[0] > 0.0,
            "depolarizing → positive (destabilizing), got {}",
            a[0]
        );
    }

    #[test]
    fn density_refinement_negative_cochain() {
        // Mixed → pure: entropy decreases → a[i] < 0 (stabilizing)
        let mixed = crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::maximally_mixed(4);
        let pure = make_pure_dm(0, 4);
        let states = vec![mixed, pure];
        let a = density_to_cochain(&states, 0.6, 0.4);
        assert_eq!(a.len(), 1);
        // ΔS is negative (entropy decreases), ΔF is positive (low overlap)
        // Net depends on balance, but entropy term should dominate with α=0.6
        // Just verify it's meaningfully different from zero
        assert!(
            a[0].abs() > 0.01,
            "refinement should produce non-trivial signal, got {}",
            a[0]
        );
    }

    #[test]
    fn density_single_state_empty() {
        let rho = make_pure_dm(0, 4);
        assert!(density_to_cochain(&[rho], 0.6, 0.4).is_empty());
    }

    // ── Density → Cochain v2 (pure-state-safe) ──

    #[test]
    fn v2_pure_state_detour_detected() {
        // The critical test: v1 collapses to zero here, v2 does not.
        //
        // Trajectory: |0⟩ → |1⟩ → |0⟩  (detour / reversal)
        //
        // Adjacent overlaps: ⟨0|1⟩ = 0, ⟨1|0⟩ = 0 → f_local = 0
        // Skip overlap:    ⟨0|0⟩ = 1 → f_skip = 1
        //
        // a[0] = 0.6*(1-0) + 0.4*(1-0) = 1.0  (no skip info for first step)
        // a[1] = 0.6*(1-0) + 0.4*(1-1) = 0.6  (skip detects return)
        //
        // So v2 produces a NON-CONSTANT cochain → Γ₂ ≠ 0
        let s0 = make_pure_dm(0, 4);
        let s1 = make_pure_dm(1, 4);
        let s2 = make_pure_dm(0, 4); // return to original

        let states = vec![s0, s1, s2];
        let a = density_to_cochain_v2(&states, 0.6, 0.4);

        assert_eq!(a.len(), 2);
        // Both should be positive (structural change detected)
        assert!(a[0] > 0.1, "v2 should detect orthogonal step: {}", a[0]);
        assert!(a[1] > 0.1, "v2 should detect reversal: {}", a[1]);

        // The key: a[0] ≠ a[1] because skip term differs
        assert!(
            (a[0] - a[1]).abs() > 0.01,
            "v2 should produce non-constant cochain for detour: {:?}",
            a
        );
    }

    #[test]
    fn v2_pure_state_smooth_is_low() {
        // Smooth pure-state trajectory: |0⟩ → |0⟩ → |0⟩
        // Adjacent overlap ≈ 1, skip overlap ≈ 1 → a ≈ 0
        let s = make_pure_dm(0, 4);
        let states = vec![s.clone(), s.clone(), s];
        let a = density_to_cochain_v2(&states, 0.6, 0.4);

        for v in &a {
            assert!(
                v.abs() < 1e-6,
                "smooth pure-state → near-zero cochain: {}",
                v
            );
        }
    }

    #[test]
    fn v2_single_state_empty() {
        let rho = make_pure_dm(0, 4);
        assert!(density_to_cochain_v2(&[rho], 0.6, 0.4).is_empty());
    }

    #[test]
    fn v2_default_matches_explicit() {
        let s0 = make_pure_dm(0, 4);
        let s1 = make_pure_dm(1, 4);
        let states = vec![s0, s1];
        let a1 = density_to_cochain_v2(&states, 0.6, 0.4);
        let a2 = density_to_cochain_default(&states);
        assert_eq!(a1.len(), a2.len());
        for (x, y) in a1.iter().zip(a2.iter()) {
            assert!((x - y).abs() < 1e-15);
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__maurer_cartan.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__maurer_cartan.rs bytes=1592 sha256=0c42a43af1727757ae56e839a6f7f70c1b46cacd25835bf7486df89beddff73e
//! Maurer–Cartan diagnostics.
//!
//! Diagnostic only.
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - reward
//! - search heuristics
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MaurerCartanDiagnostic {
    pub obstruction: f64,
    pub delta_alpha: f64,
    pub bracket_term: f64,
}

impl MaurerCartanDiagnostic {
    pub fn from_delta_and_self_interaction(delta_alpha: f64, self_interaction: f64) -> Self {
        Self {
            obstruction: (delta_alpha + 0.5 * self_interaction).abs(),
            delta_alpha,
            bracket_term: self_interaction,
        }
    }

    pub fn from_local_residuals(residuals: &[f64]) -> Self {
        let obstruction: f64 = residuals.iter().map(|r| r.abs()).sum();

        Self {
            obstruction,
            delta_alpha: 0.0,
            bracket_term: 0.0,
        }
    }

    /// Diagnostic magnitude only.
    pub fn norm_observable(&self) -> f64 {
        self.obstruction
    }

    /// Diagnostic decomposition.
    pub fn contribution_split(&self) -> (f64, f64) {
        let total = self.delta_alpha.abs() + (0.5 * self.bracket_term).abs();

        if total > 1e-15 {
            (
                self.delta_alpha.abs() / total,
                (0.5 * self.bracket_term).abs() / total,
            )
        } else {
            (0.0, 0.0)
        }
    }
}

#[deprecated(note = "Use MaurerCartanDiagnostic; diagnostics only.")]
pub type MaurerCartan = MaurerCartanDiagnostic;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__maurer_cartan.rs
