// ═══════════════════════════════════════════════════════════════════
// Transition Scorer φ — Evaluator-Safe Trace Feature Extraction
// ═══════════════════════════════════════════════════════════════════
//
// Computes φ(s_i, s_{i+1}) for each transition in a reasoning trace.
// This is the hinge between the algebra (MC residual) and the pipeline
// (Kaggle trace filtering).
//
// REQUIREMENTS:
//   R1. Locality:    φ depends only on (s_i, s_{i+1})
//   R2. Evaluator independence: NO access to ground truth, reward, or loss
//   R3. Anti-collapse: produces variation when reasoning structure changes
//
// DECOMPOSITION:
//   φ = w₁·φ_sem + w₂·φ_struct + w₃·φ_numeric + w₄·φ_entropy
//
// Each channel targets a different failure mode.
// All channels normalized to [0, 1].
//
// ALGEBRAIC STATUS:
//   - PROVEN BY CONSTRUCTION: φ → cochain a ∈ C¹ satisfying MC type.
//   - MODELING ASSUMPTION: φ is a proxy scalar embedding of transition
//     inconsistency. It mixes heterogeneous metrics (set overlap,
//     numeric mismatch, entropy divergence, keyword heuristic) into
//     a single scalar. This is a weighted scoring function, not an
//     algebraic invariant.
//   - NOT PROVEN: that φ preserves any algebraic structure of reasoning.
//   - CONSEQUENCE: MC(a) measures "variation in heuristic inconsistency
//     score", not "obstruction to reasoning consistency" in a strong sense.
//     This is weaker but still useful: it captures signal geometry.

// ============================================================================
// Core types
// ============================================================================

/// A single reasoning step (text content of one CoT step).
#[derive(Debug, Clone)]
pub struct ReasoningStep {
    /// Raw text content of the step.
    pub text: String,
}

/// Per-channel scores for a single transition.
#[derive(Debug, Clone, PartialEq)]
pub struct TransitionChannels {
    /// Semantic inconsistency: 1 - entailment(s_i ⇒ s_{i+1}).
    pub phi_sem: f64,
    /// Structural break: normalized edit distance.
    pub phi_struct: f64,
    /// Arithmetic instability: numeric token mismatch.
    pub phi_numeric: f64,
    /// Anti-collapse entropy: distributional divergence.
    pub phi_entropy: f64,
}

/// Weights for combining φ channels.
#[derive(Debug, Clone)]
pub struct PhiWeights {
    pub w_sem: f64,
    pub w_struct: f64,
    pub w_numeric: f64,
    pub w_entropy: f64,
}

impl Default for PhiWeights {
    fn default() -> Self {
        Self {
            w_sem: 0.4,
            w_struct: 0.2,
            w_numeric: 0.3,
            w_entropy: 0.1,
        }
    }
}

/// Combined transition score.
#[derive(Debug, Clone, PartialEq)]
pub struct TransitionScore {
    pub channels: TransitionChannels,
    pub combined: f64,
}

// ============================================================================
// Channel implementations (structural, no ML dependencies)
// ============================================================================

/// φ_struct: normalized token overlap distance.
///
/// Measures syntactic change between steps via set overlap (NOT true
/// edit distance — this ignores token order and repetition).
/// High when the reasoning form jumps abruptly; low when steps share tokens.
pub fn phi_struct(s_i: &str, s_next: &str) -> f64 {
    let a: Vec<&str> = s_i.split_whitespace().collect();
    let b: Vec<&str> = s_next.split_whitespace().collect();
    let max_len = a.len().max(b.len());
    if max_len == 0 {
        return 0.0;
    }
    // Count tokens in a that also appear in b (order-insensitive set overlap)
    let common = a.iter().filter(|t| b.contains(t)).count();
    let dist = max_len - common;
    (dist as f64 / max_len as f64).clamp(0.0, 1.0)
}

/// φ_numeric: symmetric arithmetic token mismatch.
///
/// Extracts all numeric tokens from both steps and computes the
/// symmetric minimum-cost matching error:
///   φ_numeric(a,b) = 0.5 * (match(b→a) + match(a→b))
///
/// Symmetry ensures φ(s_i, s_{i+1}) = φ(s_{i+1}, s_i), which
/// prevents directional artifacts in the cochain.
pub fn phi_numeric(s_i: &str, s_next: &str) -> f64 {
    let nums_a = extract_numbers(s_i);
    let nums_b = extract_numbers(s_next);

    if nums_a.is_empty() && nums_b.is_empty() {
        return 0.0; // no numbers → no numeric inconsistency
    }
    if nums_a.is_empty() || nums_b.is_empty() {
        return 0.5; // one side has numbers, other doesn't
    }

    // Forward matching: each number in b finds closest in a
    let forward_error: f64 = nums_b
        .iter()
        .map(|nb| {
            nums_a
                .iter()
                .map(|na| (na - nb).abs())
                .fold(f64::INFINITY, f64::min)
        })
        .sum();

    // Backward matching: each number in a finds closest in b
    let backward_error: f64 = nums_a
        .iter()
        .map(|na| {
            nums_b
                .iter()
                .map(|nb| (na - nb).abs())
                .fold(f64::INFINITY, f64::min)
        })
        .sum();

    // Symmetric average
    let total_error = 0.5 * (forward_error + backward_error);

    // Normalize by sum of magnitudes
    let scale: f64 = nums_a
        .iter()
        .chain(nums_b.iter())
        .map(|x| x.abs())
        .sum::<f64>()
        .max(1.0);
    (total_error / scale).clamp(0.0, 1.0)
}

/// φ_entropy: anti-collapse term.
///
/// Measures distributional change in token frequencies. Forces
/// variation across steps → prevents constant a[i] → prevents
/// degenerate Γ₂ = 0.
pub fn phi_entropy(s_i: &str, s_next: &str) -> f64 {
    let len_a = s_i.len() as f64;
    let len_b = s_next.len() as f64;
    let max_len = len_a.max(len_b).max(1.0);

    // Length ratio component
    let length_change = (len_b - len_a).abs() / max_len;

    // Unique token ratio component
    let uniq_a: std::collections::HashSet<&str> = s_i.split_whitespace().collect();
    let uniq_b: std::collections::HashSet<&str> = s_next.split_whitespace().collect();
    let union_size = uniq_a.union(&uniq_b).count() as f64;
    let intersect_size = uniq_a.intersection(&uniq_b).count() as f64;
    let jaccard_dist = if union_size > 0.0 {
        1.0 - intersect_size / union_size
    } else {
        0.0
    };

    (0.5 * length_change + 0.5 * jaccard_dist).clamp(0.0, 1.0)
}

/// φ_sem: semantic inconsistency proxy (structural, no NLI model).
///
/// Uses negation/contradiction keyword detection as a cheap proxy.
/// For production, replace with a frozen NLI model or embedding cosine.
pub fn phi_sem(s_i: &str, s_next: &str) -> f64 {
    let contradiction_markers = [
        "but ",
        "however ",
        "actually ",
        "wait ",
        "no ",
        "incorrect",
        "wrong ",
        "mistake",
        "contradiction",
        "impossible",
        "not true",
        "doesn't hold",
        "cannot be",
    ];

    let lower = s_next.to_lowercase();
    let hits = contradiction_markers
        .iter()
        .filter(|m| lower.contains(*m))
        .count();

    // Also check if s_next explicitly negates something from s_i
    let negation_bonus = if !s_i.is_empty() {
        let words_a: Vec<&str> = s_i.split_whitespace().take(5).collect();
        let negated = words_a.iter().any(|w| {
            let neg = format!("not {}", w.to_lowercase());
            lower.contains(&neg)
        });
        if negated {
            0.3
        } else {
            0.0
        }
    } else {
        0.0
    };

    ((hits as f64 * 0.2) + negation_bonus).clamp(0.0, 1.0)
}

// ============================================================================
// Combined scorer
// ============================================================================

/// Compute the full φ score for a transition.
pub fn score_transition(
    s_i: &ReasoningStep,
    s_next: &ReasoningStep,
    weights: &PhiWeights,
) -> TransitionScore {
    let channels = TransitionChannels {
        phi_sem: phi_sem(&s_i.text, &s_next.text),
        phi_struct: phi_struct(&s_i.text, &s_next.text),
        phi_numeric: phi_numeric(&s_i.text, &s_next.text),
        phi_entropy: phi_entropy(&s_i.text, &s_next.text),
    };

    let combined = weights.w_sem * channels.phi_sem
        + weights.w_struct * channels.phi_struct
        + weights.w_numeric * channels.phi_numeric
        + weights.w_entropy * channels.phi_entropy;

    TransitionScore {
        channels,
        combined: combined.clamp(0.0, 1.0),
    }
}

/// Score an entire trace into a Vec<f64> ready for scores_to_cochain1.
pub fn score_trace(steps: &[ReasoningStep], weights: &PhiWeights) -> Vec<TransitionScore> {
    steps
        .windows(2)
        .map(|pair| score_transition(&pair[0], &pair[1], weights))
        .collect()
}

// ============================================================================
// Helpers
// ============================================================================

fn extract_numbers(text: &str) -> Vec<f64> {
    text.split(|c: char| !c.is_ascii_digit() && c != '.' && c != '-')
        .filter_map(|s| s.parse::<f64>().ok())
        .collect()
}

// ============================================================================
// Signed φ — Centered obstruction coordinate
// ============================================================================

/// A transition score with both unsigned [0,1] and signed [-1,1] projections.
///
/// The signed projection centers the obstruction around 0.5:
///   signed < 0  => locally smooth / low-inconsistency transition
///   signed = 0  => neutral (combined = 0.5)
///   signed > 0  => locally obstructed / high-inconsistency transition
///
/// ALGEBRAIC STATUS:
///   - MODELING ASSUMPTION: centered φ corresponds to obstruction direction.
///   - NOT PROVEN: signed φ reflects semantic improvement/degradation.
#[derive(Debug, Clone, PartialEq)]
pub struct SignedTransitionScore {
    pub unsigned: TransitionScore,
    /// Centered obstruction: (2 * combined - 1), clamped to [-1, 1].
    pub signed: f64,
}

/// Project a transition score into the signed [-1, 1] obstruction coordinate.
///
/// Centers around neutral 0.5:
///   low inconsistency  (combined < 0.5) → negative (smooth)
///   high inconsistency (combined > 0.5) → positive (obstructed)
pub fn signed_phi(score: &TransitionScore) -> f64 {
    (2.0 * score.combined - 1.0).clamp(-1.0, 1.0)
}

/// Score an entire trace into signed transition scores.
pub fn score_trace_signed(
    steps: &[ReasoningStep],
    weights: &PhiWeights,
) -> Vec<SignedTransitionScore> {
    score_trace(steps, weights)
        .into_iter()
        .map(|unsigned| {
            let signed = signed_phi(&unsigned);
            SignedTransitionScore { unsigned, signed }
        })
        .collect()
}

/// Extract the signed cochain from signed scores.
pub fn signed_scores_to_cochain(scores: &[SignedTransitionScore]) -> Vec<f64> {
    scores.iter().map(|s| s.signed).collect()
}

// ============================================================================
// Normalized Γ₂ — trace-length-invariant local obstruction variation
// ============================================================================

/// Compute normalized Γ₂: average absolute difference between adjacent cochain values.
///
/// ```text
/// Γ₂_norm = (1 / (n-1)) Σ |a[i+1] - a[i]|
/// ```
///
/// This removes trace-length bias: longer traces are not automatically
/// penalized compared to shorter ones.
pub fn gamma2_normalized(a: &[f64]) -> f64 {
    if a.len() < 2 {
        return 0.0;
    }
    let total: f64 = a.windows(2).map(|w| (w[1] - w[0]).abs()).sum();
    total / ((a.len() - 1) as f64)
}

// ============================================================================
// Trace Acceptance Law — Enforcing Φ₁ → Γ₂ → Ξ at code level
// ============================================================================

/// Parameters for the combined trace filter.
///
/// ```text
/// keep τ if:
///     Φ₁(τ) passes
/// AND Γ₂(τ) ≤ gamma2_max
/// AND Ξ(τ) ≥ xi_min
/// AND mean(|a|) ≤ mean_abs_max
/// ```
///
/// The mean_abs_max term prevents the degenerate case where
/// a = [1,1,1,1] has Γ₂=0 and high Ξ but is actually fully obstructed.
#[derive(Debug, Clone)]
pub struct TraceFilterParams {
    /// Maximum allowed normalized Γ₂.
    pub gamma2_max: f64,
    /// Minimum allowed normalized Ξ.
    pub xi_min: f64,
    /// Maximum allowed mean absolute cochain value.
    pub mean_abs_max: f64,
}

impl Default for TraceFilterParams {
    fn default() -> Self {
        Self {
            gamma2_max: 0.5,
            xi_min: -0.5,
            mean_abs_max: 0.8,
        }
    }
}

/// Combined acceptance law enforcing Φ₁ → Γ₂ → Ξ at code level.
///
/// Φ₁ is the hard correctness gate. Γ₂ and Ξ are routing diagnostics
/// that filter traces based on structural quality.
///
/// Uses normalized Γ₂ (trace-length-invariant) and the provided Ξ_norm.
pub fn accept_trace(phi1_pass: bool, a: &[f64], xi_norm: f64, params: &TraceFilterParams) -> bool {
    if !phi1_pass {
        return false;
    }

    let gamma2 = gamma2_normalized(a);
    let mean_abs = if a.is_empty() {
        0.0
    } else {
        a.iter().map(|x| x.abs()).sum::<f64>() / a.len() as f64
    };

    gamma2 <= params.gamma2_max && xi_norm >= params.xi_min && mean_abs <= params.mean_abs_max
}

/// Structural trace acceptance law.
///
/// Includes baseline checks but adds the strong structural/semantic phase checks:
/// - Semantic phase valid
/// - Good trace signature (boundary audit passed)
/// - Algebraic invariants hold (e.g., C*-identity, GNS non-degeneracy, von Neumann factor property)
pub fn accept_trace_structural(
    phi1_pass: bool,
    a: &[f64],
    xi_norm: f64,
    phase_valid_gated: bool,
    audit: &BoundaryAudit,
    params: &TraceFilterParams,
    algebraic_invariants_pass: bool,
) -> bool {
    phi1_pass
        && accept_trace(true, a, xi_norm, params)
        && phase_valid_gated
        && audit.good_trace_signature
        && algebraic_invariants_pass
}

// ============================================================================
// Localized Obstruction Structure — multi-axis trace geometry
// ============================================================================

/// Complete structural descriptor of a reasoning trace.
///
/// Upgrades from scalar Γ₂ to multi-axis geometry:
/// - `gamma_var`: instability / oscillation (was Γ₂)
/// - `xi`: signed coherence (aligned vs oscillatory progression)
/// - `max_jump`: magnitude of largest structural change
/// - `jump_position`: normalized position of max jump [0, 1]
/// - `sign_flips`: number of direction reversals in the cochain
/// - `mean_abs`: average absolute obstruction level
///
/// Discriminative hypothesis:
/// ```text
/// good:  low gamma_var, positive xi, late jump_position, few sign_flips
/// bad:   high gamma_var, negative xi, scattered jumps, many sign_flips
/// ```
#[derive(Debug, Clone)]
pub struct TraceStructure {
    /// Γ₂ variation: average |a[i+1] - a[i]|
    pub gamma_var: f64,
    /// Ξ signed coherence: Σ a[i]·a[i+1] / (||a||² + ε)
    pub xi: f64,
    /// Magnitude of the largest structural change
    pub max_jump: f64,
    /// Normalized position of max jump [0, 1]  (1.0 = final step)
    pub jump_position: f64,
    /// Number of sign flips in the cochain
    pub sign_flips: usize,
    /// Mean absolute obstruction level
    pub mean_abs: f64,
    /// Trace length (number of cochain entries)
    pub length: usize,
}

/// Find the largest structural jump in the cochain and its position.
///
/// Returns (magnitude, index) where index is the position of the jump.
/// A "jump" is |a[i+1] - a[i]|.
pub fn max_jump(a: &[f64]) -> (f64, usize) {
    let mut max_val = 0.0;
    let mut idx = 0;

    for i in 0..a.len().saturating_sub(1) {
        let jump = (a[i + 1] - a[i]).abs();
        if jump > max_val {
            max_val = jump;
            idx = i;
        }
    }

    (max_val, idx)
}

/// Count the number of sign flips in the cochain.
///
/// A sign flip at position i means a[i] and a[i+1] have different signs.
/// Many flips → oscillatory / contradictory reasoning.
/// Few flips → monotonic / stable progression.
pub fn sign_flips(a: &[f64]) -> usize {
    a.windows(2)
        .filter(|w| w[0].signum() != w[1].signum() && w[0].abs() > 1e-12 && w[1].abs() > 1e-12)
        .count()
}

/// Compute complete trace structure from a cochain and its Ξ value.
pub fn trace_structure(a: &[f64], xi: f64) -> TraceStructure {
    let gamma_var = gamma2_normalized(a);
    let (mj, mj_idx) = max_jump(a);
    let jump_position = if a.len() > 1 {
        mj_idx as f64 / (a.len() - 1) as f64
    } else {
        0.0
    };
    let mean_abs = if a.is_empty() {
        0.0
    } else {
        a.iter().map(|x| x.abs()).sum::<f64>() / a.len() as f64
    };

    TraceStructure {
        gamma_var,
        xi,
        max_jump: mj,
        jump_position,
        sign_flips: sign_flips(a),
        mean_abs,
        length: a.len(),
    }
}

/// Find the entry with the largest absolute value and its index.
///
/// For entropy_deltas, this identifies the transition with the biggest
/// structural event (the boundary spike).
///
/// Distinct from `max_jump` which finds the largest *adjacent difference*.
pub fn max_abs_entry(a: &[f64]) -> (f64, usize) {
    let mut max_val = 0.0f64;
    let mut idx = 0;
    for (i, &v) in a.iter().enumerate() {
        if v.abs() > max_val {
            max_val = v.abs();
            idx = i;
        }
    }
    (max_val, idx)
}

/// `interior_delta_magnitude` (Γ₂_smooth): variation over non-boundary transitions only.
///
/// Excludes the transition with the largest |ΔS| (the boundary spike).
/// Measures internal oscillation / instability of the reasoning interior.
///
/// ```text
/// interior_delta_magnitude = mean(|ΔS[i]|) for i ≠ boundary_idx
/// ```
pub fn gamma2_smooth(a: &[f64], true_boundary_idx: Option<usize>) -> f64 {
    if a.is_empty() || (a.len() == 1 && true_boundary_idx.is_none()) {
        return 0.0;
    }

    let mut sum = 0.0;
    let mut count = 0usize;
    for (i, &v) in a.iter().enumerate() {
        if Some(i) != true_boundary_idx {
            sum += v.abs();
            count += 1;
        }
    }
    if count == 0 {
        return 0.0;
    }
    sum / count as f64
}

/// Boundary event detection: structural spike AND semantic discontinuity.
///
/// ```text
/// boundary = |ΔS| > δ_threshold AND cos(ψ_i, ψ_{i+1}) < τ_sem
/// ```
///
/// This is strictly stronger than semantic gating alone.
pub fn is_boundary(delta_s: f64, sim: f64, delta_threshold: f64, sim_threshold: f64) -> bool {
    delta_s.abs() > delta_threshold && sim < sim_threshold
}

/// Full boundary audit for a trace.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct BoundaryAudit {
    /// B_max: magnitude of the largest ΔS spike.
    pub b_max: f64,
    /// Index of the boundary transition.
    pub boundary_idx: usize,
    /// Whether boundary is at the final step (typical for good traces).
    pub boundary_at_final: bool,
    /// Γ₂_smooth: mean variation over non-boundary transitions.
    pub gamma2_smooth: f64,
    /// Number of boundary events (|ΔS| > threshold AND low similarity).
    pub boundary_count: usize,
    /// Good trace signature: Φ₁ pass, Γ₂_smooth low, ≤1 boundary, boundary at final.
    pub good_trace_signature: bool,
}

/// Perform boundary audit on a set of entropy deltas + semantic similarities.
///
/// Lexicographic `good_trace` rule:
/// ```text
/// good_trace =
///     phase_valid_gated
/// AND boundary_count ≤ 1
/// AND boundary_idx is terminal-or-semantic-boundary
/// AND Γ₂_smooth ≤ θ_smooth
/// ```
pub fn boundary_audit(
    entropy_deltas: &[f64],
    similarities: &[f64],
    task_shifts: &[bool],
    phase_valid_gated: bool,
    delta_threshold: f64,
    sim_threshold: f64,
) -> BoundaryAudit {
    if entropy_deltas.is_empty() {
        return BoundaryAudit {
            b_max: 0.0,
            boundary_idx: 0,
            boundary_at_final: false,
            gamma2_smooth: 0.0,
            boundary_count: 0,
            good_trace_signature: false,
        };
    }

    let mut true_b_max = 0.0;
    let mut true_boundary_idx = None;
    let mut boundary_count = 0;

    for (i, (&ds, &sim)) in entropy_deltas.iter().zip(similarities.iter()).enumerate() {
        if is_boundary(ds, sim, delta_threshold, sim_threshold) {
            boundary_count += 1;
            if ds.abs() > true_b_max {
                true_b_max = ds.abs();
                true_boundary_idx = Some(i);
            }
        }
    }

    let g2_smooth = gamma2_smooth(entropy_deltas, true_boundary_idx);

    let (fallback_max, fallback_idx) = max_abs_entry(entropy_deltas);
    let b_idx = true_boundary_idx.unwrap_or(fallback_idx);
    let b_max = if true_boundary_idx.is_some() {
        true_b_max
    } else {
        fallback_max
    };

    let boundary_at_final = b_idx == entropy_deltas.len().saturating_sub(1);

    // Boundary is "valid" if it's:
    // (a) at the terminal step (answer formation), OR
    // (b) at a semantic boundary (task shift)
    let boundary_at_semantic = task_shifts.get(b_idx).copied().unwrap_or(false);

    // If there are NO boundary events, that is structurally valid (no fragmentation)
    let boundary_idx_valid = if boundary_count == 0 {
        true
    } else {
        boundary_at_final || boundary_at_semantic
    };

    // Lexicographic good trace:
    //   1. phase_valid_gated (semantic-gated phase structure is clean)
    //   2. boundary_count ≤ 1 (no fragmentation)
    //   3. boundary_idx valid (terminal or semantic boundary OR no boundary)
    //   4. Γ₂_smooth low (interior is stable)
    let good_trace_signature =
        phase_valid_gated && boundary_count <= 1 && boundary_idx_valid && g2_smooth < 0.1;

    BoundaryAudit {
        b_max,
        boundary_idx: b_idx,
        boundary_at_final,
        gamma2_smooth: g2_smooth,
        boundary_count,
        good_trace_signature,
    }
}

/// Algebraic invariant diagnostic for a reasoning trace.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct AlgebraicAudit {
    /// The maximum commutant dimension observed across all sliding windows of the trace.
    pub max_commutant_dimension: usize,
    /// The number of transitions that generated a factor-like algebra (commutant dim == 1).
    pub factor_like_transitions: usize,
    /// Whether the trace passes the algebraic constraints (avoids sustained repetition).
    pub is_valid: bool,
}

/// Perform an algebraic audit on a sequence of commutant dimensions from sliding windows.
///
/// A valid algebraic trace consists predominantly of non-commuting operations
/// (genuine logical transformations), meaning the commutant dimension should drop to 1.
/// Semantic repetition (padding) produces nearly commuting states, causing the
/// commutant dimension to spike (e.g. > 1).
pub fn algebraic_audit(
    commutant_dimensions: &[usize],
    max_allowed_commutant: usize,
) -> AlgebraicAudit {
    if commutant_dimensions.is_empty() {
        return AlgebraicAudit {
            max_commutant_dimension: 0,
            factor_like_transitions: 0,
            is_valid: true,
        };
    }

    let max_commutant_dimension = *commutant_dimensions.iter().max().unwrap_or(&0);
    let factor_like_transitions = commutant_dimensions.iter().filter(|&&d| d == 1).count();

    // An algebraic invariant pass requires that the maximum commutant dimension
    // does not exceed the allowed threshold. This explicitly penalizes traces
    // that stall out into semantic repetition (padding).
    let is_valid = max_commutant_dimension <= max_allowed_commutant;

    AlgebraicAudit {
        max_commutant_dimension,
        factor_like_transitions,
        is_valid,
    }
}

// ============================================================================
// Phase Validity — structural prior over reasoning phase sequence
// ============================================================================

/// Classify entropy delta into phase direction.
///
/// ```text
/// EXPAND   (+1): ΔS > threshold  → hypothesis space growing
/// NEUTRAL  ( 0): |ΔS| ≤ threshold → stable / refining
/// CONTRACT (-1): ΔS < -threshold → converging / collapsing
/// ```
pub fn phase_from_delta_s(delta_s: f64, threshold: f64) -> i8 {
    if delta_s > threshold {
        1 // EXPAND
    } else if delta_s < -threshold {
        -1 // CONTRACT
    } else {
        0 // NEUTRAL
    }
}

/// Check whether a sequence of entropy deltas follows a valid phase pattern.
///
/// Valid pattern: EXPAND* → NEUTRAL* → CONTRACT*
/// (no re-expansion after contraction has begun)
///
/// ```text
/// [+, +, +, 0, -, -]  → true  (canonical good reasoning)
/// [+, +, -, +, -]     → false (re-expansion after collapse)
/// [-, +, +, +, +]     → false (early collapse then re-expand)
/// ```
///
/// MODELING ASSUMPTION: valid reasoning follows expand→collapse phase structure.
/// NOT PROVEN: that enforcing this improves training outcomes.
pub fn valid_phase_sequence(entropy_deltas: &[f64], threshold: f64) -> bool {
    let mut seen_contract = false;

    for &ds in entropy_deltas {
        let phase = phase_from_delta_s(ds, threshold);

        if phase == -1 {
            seen_contract = true;
        }

        // Re-expansion after contraction → invalid
        if seen_contract && phase == 1 {
            return false;
        }
    }

    true
}

/// Extract entropy deltas from SBE snapshots (for phase analysis).
///
/// Uses the entropy_bits field from each step's SBE snapshot.
pub fn entropy_deltas_from_sbe(
    sbe_snapshots: &[crate::obstruction_engine::runtime::trace::SbeSnapshot],
) -> Vec<f64> {
    if sbe_snapshots.len() < 2 {
        return vec![];
    }
    sbe_snapshots
        .windows(2)
        .map(|w| w[1].entropy_bits - w[0].entropy_bits)
        .collect()
}

// ============================================================================
// Semantic Continuity — cosine similarity between step embeddings
// ============================================================================

/// Cosine similarity between two vectors.
///
/// Returns 1.0 for identical directions, 0.0 for orthogonal, -1.0 for opposite.
/// Returns 0.0 if either vector has zero norm (degenerate case).
pub fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    if a.len() != b.len() || a.is_empty() {
        return 0.0;
    }
    let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();

    if norm_a < 1e-15 || norm_b < 1e-15 {
        return 0.0;
    }

    (dot / (norm_a * norm_b)).clamp(-1.0, 1.0)
}

/// Build a normalized embedding vector from text (same byte-hashing as SBE pipeline).
///
/// This produces the probability distribution over `dim` bins, NOT the √p amplitude.
/// Cosine similarity on these distributions measures semantic overlap.
///
/// **WARNING:** This is just byte-hashing (lexical distribution continuity), NOT true
/// semantic continuity. It is cheap and deterministic, suitable for smoke tests, but
/// an attacker can easily bypass this by preserving distribution shape while altering meaning.
pub fn text_to_embedding(text: &str, dim: usize) -> Vec<f64> {
    let mut embed = vec![0.0f64; dim];
    for (i, b) in text.bytes().enumerate() {
        embed[i % dim] += (b as f64) / 255.0;
    }
    let sum: f64 = embed.iter().sum();
    if sum > 0.0 {
        for v in embed.iter_mut() {
            *v /= sum;
        }
    }
    embed
}

/// Compute pairwise cosine similarities between consecutive step embeddings.
///
/// Given N step texts, returns N-1 similarity values: sim(step_i, step_{i+1}).
pub fn semantic_similarities(step_texts: &[String], dim: usize) -> Vec<f64> {
    if step_texts.len() < 2 {
        return vec![];
    }

    let embeddings: Vec<Vec<f64>> = step_texts
        .iter()
        .map(|t| text_to_embedding(t, dim))
        .collect();

    embeddings
        .windows(2)
        .map(|w| cosine_similarity(&w[0], &w[1]))
        .collect()
}

/// Detect task shifts: sim < τ_sem → semantic discontinuity.
pub fn detect_task_shifts(similarities: &[f64], tau_sem: f64) -> Vec<bool> {
    similarities.iter().map(|&s| s < tau_sem).collect()
}

// ============================================================================
// Semantic-Gated Phase Validity
// ============================================================================

/// Phase validity with semantic gating.
///
/// The rule:
/// ```text
/// forbid Contract → Expand
/// UNLESS task_shift == true at that transition
/// ```
///
/// This distinguishes:
/// - productive expansion (exploration within same semantic region) → structural event
/// - semantic discontinuity (task shift, e.g. math→formatting) → allowed
///
/// If no similarity data is provided, falls back to strict phase checking.
pub fn valid_phase_sequence_gated(
    entropy_deltas: &[f64],
    task_shifts: &[bool],
    threshold: f64,
) -> bool {
    let mut seen_contract = false;

    for (i, &ds) in entropy_deltas.iter().enumerate() {
        let phase = phase_from_delta_s(ds, threshold);
        let is_task_shift = task_shifts.get(i).copied().unwrap_or(false);

        if phase == -1 {
            seen_contract = true;
        }

        // Re-expansion after contraction → invalid UNLESS task shift
        if seen_contract && phase == 1 && !is_task_shift {
            return false;
        }
    }

    true
}

/// Per-transition decision record for audit trail.
#[derive(Debug, Clone)]
pub struct PhaseTransitionDecision {
    /// Transition index (step i → i+1).
    pub index: usize,
    /// Entropy delta ΔS.
    pub delta_s: f64,
    /// Phase classification: EXPAND, NEUTRAL, CONTRACT.
    pub phase: i8,
    /// Cosine similarity with next step.
    pub semantic_sim: f64,
    /// Whether this transition is a task shift.
    pub is_task_shift: bool,
    /// Whether this transition was gated (Contract→Expand exempted by task shift).
    pub was_gated: bool,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn step(s: &str) -> ReasoningStep {
        ReasoningStep {
            text: s.to_string(),
        }
    }

    // ── φ_struct ──

    #[test]
    fn struct_identical_steps_zero() {
        assert!(phi_struct("a b c", "a b c") < 1e-12);
    }

    #[test]
    fn struct_disjoint_steps_one() {
        assert!((phi_struct("a b c", "x y z") - 1.0).abs() < 1e-12);
    }

    // ── φ_numeric ──

    #[test]
    fn numeric_consistent_is_low() {
        let score = phi_numeric("3 + 4 = 7", "we have 7 items");
        assert!(score < 0.3, "consistent numbers: {}", score);
    }

    #[test]
    fn numeric_inconsistent_is_high() {
        let score = phi_numeric("3 + 4 = 7", "3 + 4 = 9");
        assert!(score > 0.01, "inconsistent: {}", score);
    }

    #[test]
    fn numeric_no_numbers_is_zero() {
        assert!(phi_numeric("hello", "world") < 1e-12);
    }

    // ── φ_entropy ──

    #[test]
    fn entropy_identical_is_low() {
        assert!(phi_entropy("a b c", "a b c") < 0.05);
    }

    #[test]
    fn entropy_very_different_is_high() {
        assert!(phi_entropy("a", "x y z w v u t s r q") > 0.3);
    }

    // ── φ_sem ──

    #[test]
    fn sem_no_contradiction_is_zero() {
        assert!(phi_sem("the answer is 5", "so the result is 5") < 1e-12);
    }

    #[test]
    fn sem_contradiction_detected() {
        assert!(phi_sem("the answer is 5", "Wait, actually that is wrong") > 0.1);
    }

    // ── Combined scoring ──

    #[test]
    fn smooth_trace_has_low_scores() {
        let steps = vec![
            step("We start with 3 apples"),
            step("We add 2 apples to get 5 apples"),
            step("So we have 5 apples total"),
        ];
        let scores = score_trace(&steps, &PhiWeights::default());
        assert_eq!(scores.len(), 2);
        for s in &scores {
            assert!(s.combined < 0.8, "smooth step too high: {}", s.combined);
        }
    }

    #[test]
    fn contradiction_trace_has_high_scores() {
        let steps = vec![
            step("We have 3 apples"),
            step("Wait, actually that is wrong. We have 9 apples, not 3"),
        ];
        let scores = score_trace(&steps, &PhiWeights::default());
        assert!(scores[0].channels.phi_sem > 0.0, "contradiction detected");
    }

    // ── Anti-collapse ──

    #[test]
    fn constant_trace_has_zero_mc_residual() {
        // If φ is constant → da=0 → Γ₂=0
        // This is the degenerate case φ_entropy prevents
        let steps = vec![step("x"); 5];
        let scores = score_trace(&steps, &PhiWeights::default());
        let cochain: Vec<f64> = scores.iter().map(|s| s.combined).collect();
        // All identical → differences should be zero
        for w in cochain.windows(2) {
            assert!((w[1] - w[0]).abs() < 1e-12);
        }
    }

    #[test]
    fn varied_trace_has_nonzero_variation() {
        let steps = vec![
            step("We compute 3 + 4"),
            step("The sum is 7"),
            step("Wait, actually let me reconsider this completely different approach"),
            step("Using method B we get 7"),
        ];
        let scores = score_trace(&steps, &PhiWeights::default());
        let cochain: Vec<f64> = scores.iter().map(|s| s.combined).collect();
        let variation: f64 = cochain.windows(2).map(|w| (w[1] - w[0]).abs()).sum();
        assert!(variation > 0.01, "varied trace should produce nonzero dφ");
    }

    // ── φ_numeric symmetry ──

    #[test]
    fn numeric_is_symmetric() {
        let a = phi_numeric("3 + 4 = 7", "we have 9 items");
        let b = phi_numeric("we have 9 items", "3 + 4 = 7");
        assert!(
            (a - b).abs() < 1e-12,
            "φ_numeric must be symmetric: {} vs {}",
            a,
            b
        );
    }

    // ── Signed φ ──

    #[test]
    fn signed_phi_centers_around_half() {
        let score = TransitionScore {
            channels: TransitionChannels {
                phi_sem: 0.0,
                phi_struct: 0.0,
                phi_numeric: 0.0,
                phi_entropy: 0.0,
            },
            combined: 0.5,
        };
        assert!((signed_phi(&score)).abs() < 1e-12, "0.5 maps to 0");
    }

    #[test]
    fn signed_phi_low_is_negative() {
        let score = TransitionScore {
            channels: TransitionChannels {
                phi_sem: 0.0,
                phi_struct: 0.0,
                phi_numeric: 0.0,
                phi_entropy: 0.0,
            },
            combined: 0.1,
        };
        assert!(
            signed_phi(&score) < 0.0,
            "low inconsistency should be negative"
        );
    }

    #[test]
    fn signed_phi_high_is_positive() {
        let score = TransitionScore {
            channels: TransitionChannels {
                phi_sem: 0.0,
                phi_struct: 0.0,
                phi_numeric: 0.0,
                phi_entropy: 0.0,
            },
            combined: 0.9,
        };
        assert!(
            signed_phi(&score) > 0.0,
            "high inconsistency should be positive"
        );
    }

    // ── Normalized Γ₂ ──

    #[test]
    fn gamma2_normalized_constant_is_zero() {
        let a = vec![0.5, 0.5, 0.5, 0.5];
        assert!(gamma2_normalized(&a).abs() < 1e-12);
    }

    #[test]
    fn gamma2_normalized_is_length_invariant() {
        // Same variation pattern at different lengths
        let short = vec![0.0, 1.0, 0.0];
        let long = vec![0.0, 1.0, 0.0, 1.0, 0.0];
        assert!(
            (gamma2_normalized(&short) - gamma2_normalized(&long)).abs() < 1e-12,
            "normalized Γ₂ should be length-invariant for same pattern"
        );
    }

    // ── Acceptance law ──

    #[test]
    fn accept_rejects_when_phi1_fails() {
        let a = vec![0.0, 0.0, 0.0];
        assert!(!accept_trace(false, &a, 0.5, &TraceFilterParams::default()));
    }

    #[test]
    fn accept_rejects_high_gamma2() {
        // Oscillating trace: high Γ₂
        let a = vec![-1.0, 1.0, -1.0, 1.0];
        let params = TraceFilterParams {
            gamma2_max: 0.1,
            xi_min: -1.0,
            mean_abs_max: 2.0,
        };
        assert!(!accept_trace(true, &a, 0.5, &params));
    }

    #[test]
    fn accept_passes_smooth_trace() {
        let a = vec![0.1, 0.12, 0.11, 0.13];
        let xi = 0.5;
        assert!(accept_trace(true, &a, xi, &TraceFilterParams::default()));
    }
}
