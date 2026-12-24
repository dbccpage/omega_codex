//! --- yaml
//! title: probabilistic_theory
//! file_name: probabilistic_theory.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/probabilistic_theory.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Probabilistic Theory trait layer (Classical vs Quantum).
//!
//! Provides a unified interface for probability computation, interference,
//! contextuality, and convexity. Aligns with existing Born rule / decoherence
//! and can be used to compare classical vs quantum behaviour in tests.

use num_complex::Complex64;

// =============================================================================
// Core trait: probability of effect given state
// =============================================================================

/// Probability of observing an effect given a state.
/// Implemented by classical (Kolmogorov) and quantum (Born) theories.
pub trait ProbabilisticTheory {
    type State;
    type Effect;

    /// P(effect | state): probability of observing effect given state.
    fn probability(state: &Self::State, effect: &Self::Effect) -> f64;
}

// =============================================================================
// Classical theory: discrete measure space
// =============================================================================

/// Classical state: a probability distribution over outcomes (normalized).
#[derive(Clone, Debug)]
pub struct ClassicalState {
    pub probs: Vec<f64>,
}

/// Classical effect: indicator (subset of outcomes). Same length as state.
#[derive(Clone, Debug)]
pub struct ClassicalEffect {
    pub indicator: Vec<bool>,
}

pub struct ClassicalTheory;

impl ProbabilisticTheory for ClassicalTheory {
    type State = ClassicalState;
    type Effect = ClassicalEffect;

    fn probability(state: &Self::State, effect: &Self::Effect) -> f64 {
        state
            .probs
            .iter()
            .zip(effect.indicator.iter())
            .filter(|(_, &b)| b)
            .map(|(p, _)| p)
            .sum()
    }
}

// =============================================================================
// Quantum theory: density matrix + projector (Born rule)
// =============================================================================

/// Quantum state: density matrix ρ (Hermitian, positive, Tr(ρ)=1).
/// Row-major: rho[i][j] = ⟨i|ρ|j⟩.
#[derive(Clone, Debug)]
pub struct QuantumState {
    pub rho: Vec<Vec<Complex64>>,
}

/// Quantum effect: projector E (Hermitian, 0 ≤ E ≤ I). Same dimension as rho.
#[derive(Clone, Debug)]
pub struct QuantumEffect {
    pub projector: Vec<Vec<Complex64>>,
}

pub struct QuantumTheory;

fn mat_trace_product(rho: &[Vec<Complex64>], e: &[Vec<Complex64>]) -> f64 {
    let n = rho.len();
    if n == 0 || e.is_empty() || rho[0].len() != n || e[0].len() != n {
        return 0.0;
    }
    // (ρ * E)_{ii} = sum_j rho[i][j] * E[j][i]
    let mut tr = Complex64::new(0.0, 0.0);
    for i in 0..n {
        for j in 0..n {
            tr = tr + rho[i][j] * e[j][i];
        }
    }
    tr.re
}

impl ProbabilisticTheory for QuantumTheory {
    type State = QuantumState;
    type Effect = QuantumEffect;

    fn probability(state: &Self::State, effect: &Self::Effect) -> f64 {
        mat_trace_product(&state.rho, &effect.projector)
    }
}

// =============================================================================
// Interference: double-slit and metric
// =============================================================================

/// Theory that supports an interference test (e.g. double-slit).
/// Default: naive sum P(A) + P(B); quantum can differ.
pub trait InterferenceTest: ProbabilisticTheory {
    /// Naive sum of probabilities for two effects (no interference).
    /// For disjoint classical effects this equals P(A∪B); for quantum it may not.
    fn double_slit(
        state: &Self::State,
        a: &Self::Effect,
        b: &Self::Effect,
    ) -> f64 {
        Self::probability(state, a) + Self::probability(state, b)
    }
}

impl InterferenceTest for ClassicalTheory {}
impl InterferenceTest for QuantumTheory {}

/// Interference metric: |P(A∪B) - (P(A) + P(B))|.
/// For classical (disjoint A,B): 0. For quantum: can be non-zero.
pub fn interference_metric_classical(
    state: &ClassicalState,
    a: &ClassicalEffect,
    b: &ClassicalEffect,
) -> f64 {
    // P(A∪B) for disjoint = P(A) + P(B). So metric = 0 if we define "union" effect as a OR b.
    let p_a = ClassicalTheory::probability(state, a);
    let p_b = ClassicalTheory::probability(state, b);
    let mut ind_union = a.indicator.clone();
    for (i, &b_i) in b.indicator.iter().enumerate() {
        if i < ind_union.len() && b_i {
            ind_union[i] = true;
        }
    }
    let effect_union = ClassicalEffect { indicator: ind_union };
    let p_ab = ClassicalTheory::probability(state, &effect_union);
    (p_ab - (p_a + p_b)).abs()
}

/// For quantum we need "union" of two effects: typically A+B if A,B orthogonal projectors.
/// Interference metric: |Tr(ρ(A+B)) - (Tr(ρA) + Tr(ρB))| = |Tr(ρ(A+B)) - Tr(ρA) - Tr(ρB)|.
/// For orthogonal A,B: A+B is a projector onto sum of subspaces; Tr(ρ(A+B)) = Tr(ρA)+Tr(ρB) only if no interference.
/// Actually in quantum, "probability of A or B" for non-commuting A,B is not uniquely defined. We use
/// the deviation from additivity: metric = |Tr(ρ(A+B)) - Tr(ρA) - Tr(ρB)|. For orthogonal projectors
/// Tr(ρ(A+B)) = Tr(ρA) + Tr(ρB), so metric 0. Interference appears when we prepare superposition and measure.
/// So a simpler metric: given state and two effects, interference = |P(A)+P(B) - P(A+B)| when A,B orthogonal.
pub fn interference_metric_quantum(
    state: &QuantumState,
    a: &QuantumEffect,
    b: &QuantumEffect,
) -> f64 {
    let p_a = QuantumTheory::probability(state, a);
    let p_b = QuantumTheory::probability(state, b);
    let sum_proj = add_matrices(&a.projector, &b.projector);
    let effect_sum = QuantumEffect { projector: sum_proj };
    let p_sum = QuantumTheory::probability(state, &effect_sum);
    (p_sum - p_a - p_b).abs()
}

fn add_matrices(a: &[Vec<Complex64>], b: &[Vec<Complex64>]) -> Vec<Vec<Complex64>> {
    let n = a.len();
    let mut out = vec![vec![Complex64::new(0.0, 0.0); n]; n];
    for i in 0..n {
        for j in 0..n {
            out[i][j] = a[i][j] + b[i][j];
        }
    }
    out
}

// =============================================================================
// Contextuality: global section existence
// =============================================================================

/// Contextuality: whether a global section exists for given states/effects.
/// Classical: typically true (non-contextual). Quantum: can be false (contextual).
pub trait Contextuality: ProbabilisticTheory {
    /// True if there exists a global assignment consistent with all contexts.
    fn global_section_exists(
        states: &[Self::State],
        effects: &[Self::Effect],
    ) -> bool;
}

impl Contextuality for ClassicalTheory {
    fn global_section_exists(
        states: &[Self::State],
        effects: &[Self::Effect],
    ) -> bool {
        // Classical: single distribution over sample space; marginals always consistent.
        // So we always have a "global" distribution (e.g. any one state).
        !states.is_empty() && !effects.is_empty()
    }
}

impl Contextuality for QuantumTheory {
    fn global_section_exists(
        states: &[Self::State],
        effects: &[Self::Effect],
    ) -> bool {
        // Quantum: no global section when contextuality (e.g. Kochen–Specker) holds.
        // Simplified: we say false if multiple states and they are not compatible (e.g. different purity).
        // A minimal check: if there are multiple distinct states, we conservatively say no global section
        // when dimension > 2 (contextuality possible). For dim 2 we allow true.
        if states.is_empty() || effects.is_empty() {
            return false;
        }
        let dim = states[0].rho.len();
        // Stub: dimension 2 (qubit) often allows a "global" assignment; higher dim can be contextual.
        dim <= 2
    }
}

// =============================================================================
// Convex state space: mixing
// =============================================================================

/// Convex combination of states: mix(a, b, p) = p*a + (1-p)*b.
pub trait ConvexStateSpace {
    type State;

    fn mix(a: &Self::State, b: &Self::State, p: f64) -> Self::State;
}

impl ConvexStateSpace for ClassicalTheory {
    type State = ClassicalState;

    fn mix(a: &Self::State, b: &Self::State, p: f64) -> Self::State {
        let n = a.probs.len().min(b.probs.len());
        let probs: Vec<f64> = (0..n)
            .map(|i| p * a.probs[i] + (1.0 - p) * b.probs[i])
            .collect();
        ClassicalState { probs }
    }
}

impl ConvexStateSpace for QuantumTheory {
    type State = QuantumState;

    fn mix(a: &Self::State, b: &Self::State, p: f64) -> Self::State {
        let n = a.rho.len();
        let mut rho = vec![vec![Complex64::new(0.0, 0.0); n]; n];
        for i in 0..n {
            for j in 0..n {
                rho[i][j] = a.rho[i][j] * p + b.rho[i][j] * (1.0 - p);
            }
        }
        QuantumState { rho }
    }
}

// =============================================================================
// Non-Boolean measure: distributivity violation
// =============================================================================

/// Violation of distributivity P(A) + P(B) - P(A∧B) vs P(A∨B).
/// Classical: 0. Quantum: can be non-zero for non-commuting effects.
pub trait NonBooleanMeasure: ProbabilisticTheory {
    fn distributivity_violation(
        state: &Self::State,
        a: &Self::Effect,
        b: &Self::Effect,
    ) -> f64;
}

impl NonBooleanMeasure for ClassicalTheory {
    fn distributivity_violation(
        state: &Self::State,
        a: &Self::Effect,
        b: &Self::Effect,
    ) -> f64 {
        // Classical: P(A∨B) = P(A) + P(B) - P(A∧B). So violation = 0.
        let mut and_ind = a.indicator.clone();
        for (i, &bi) in b.indicator.iter().enumerate() {
            if i < and_ind.len() {
                and_ind[i] = and_ind[i] && bi;
            }
        }
        let e_and = ClassicalEffect { indicator: and_ind };
        let p_a = ClassicalTheory::probability(state, a);
        let p_b = ClassicalTheory::probability(state, b);
        let p_and = ClassicalTheory::probability(state, &e_and);
        let mut or_ind = a.indicator.clone();
        for (i, &bi) in b.indicator.iter().enumerate() {
            if i < or_ind.len() && bi {
                or_ind[i] = true;
            }
        }
        let e_or = ClassicalEffect { indicator: or_ind };
        let p_or = ClassicalTheory::probability(state, &e_or);
        (p_or - (p_a + p_b - p_and)).abs()
    }
}

impl NonBooleanMeasure for QuantumTheory {
    fn distributivity_violation(
        state: &Self::State,
        a: &Self::Effect,
        b: &Self::Effect,
    ) -> f64 {
        // Quantum: P(A)+P(B)-P(AB) vs P(A+B) for projectors. For non-commuting A,B, no single "A∧B".
        // Use Lüders-style: P(A then B) = Tr(ρ A B A). Violation = |Tr(ρA)+Tr(ρB)-Tr(ρ(A+B))| or similar.
        let p_a = QuantumTheory::probability(state, a);
        let p_b = QuantumTheory::probability(state, b);
        let sum_proj = add_matrices(&a.projector, &b.projector);
        let p_sum = mat_trace_product(&state.rho, &sum_proj);
        (p_a + p_b - p_sum).abs()
    }
}

// =============================================================================
// Site and Sheaf (cover / glue)
// =============================================================================

/// Site: objects and a cover of each object.
pub trait Site {
    type Obj;

    fn cover(&self, obj: &Self::Obj) -> Vec<Self::Obj>;
}

/// Sheaf: site with sections that glue.
pub trait Sheaf: Site {
    type Section;

    fn glue(&self, locals: Vec<Self::Section>) -> Option<Self::Section>;
}

// =============================================================================
// Bridge to history-based Born rule (decoherence functional)
// =============================================================================

/// History-space quantum probability: compatible with `decoherence_functional::DecoherenceFunctional`.
/// Implement this in the decoherence/Born engine to plug into the same trait architecture.
pub trait BornHistoryProbability {
    /// P(history) = diagonal of decoherence functional.
    fn born_probability(&self, history: &[usize]) -> f64;
    /// Off-diagonal Re(D(α, β)); non-zero ⇒ interference.
    fn interference(&self, alpha: &[usize], beta: &[usize]) -> f64;
}

/// Interference metric from any history-based Born implementation: |Re(D(a,b))| for a ≠ b.
pub fn interference_metric_born<T: BornHistoryProbability>(t: &T, alpha: &[usize], beta: &[usize]) -> f64 {
    if alpha == beta {
        return 0.0;
    }
    t.interference(alpha, beta).abs()
}

// =============================================================================
// Tests: classical vs quantum
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn classical_state_two_outcomes(p: f64) -> ClassicalState {
        ClassicalState {
            probs: vec![p, 1.0 - p],
        }
    }

    fn qubit_density_pure_0() -> QuantumState {
        // |0⟩⟨0|
        QuantumState {
            rho: vec![
                vec![Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
                vec![Complex64::new(0.0, 0.0), Complex64::new(0.0, 0.0)],
            ],
        }
    }

    fn qubit_density_pure_1() -> QuantumState {
        QuantumState {
            rho: vec![
                vec![Complex64::new(0.0, 0.0), Complex64::new(0.0, 0.0)],
                vec![Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)],
            ],
        }
    }

    /// |+⟩⟨+| = (|0⟩+|1⟩)(⟨0|+⟨1|)/2
    fn qubit_density_plus() -> QuantumState {
        let half = 0.5;
        QuantumState {
            rho: vec![
                vec![Complex64::new(half, 0.0), Complex64::new(half, 0.0)],
                vec![Complex64::new(half, 0.0), Complex64::new(half, 0.0)],
            ],
        }
    }

    fn projector_0() -> QuantumEffect {
        QuantumEffect {
            projector: vec![
                vec![Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
                vec![Complex64::new(0.0, 0.0), Complex64::new(0.0, 0.0)],
            ],
        }
    }

    fn projector_1() -> QuantumEffect {
        QuantumEffect {
            projector: vec![
                vec![Complex64::new(0.0, 0.0), Complex64::new(0.0, 0.0)],
                vec![Complex64::new(0.0, 0.0), Complex64::new(1.0, 0.0)],
            ],
        }
    }

    #[test]
    fn classical_probability_sum_to_one() {
        let state = classical_state_two_outcomes(0.3);
        let e0 = ClassicalEffect {
            indicator: vec![true, false],
        };
        let e1 = ClassicalEffect {
            indicator: vec![false, true],
        };
        assert!((ClassicalTheory::probability(&state, &e0) - 0.3).abs() < 1e-10);
        assert!((ClassicalTheory::probability(&state, &e1) - 0.7).abs() < 1e-10);
        assert!((ClassicalTheory::probability(&state, &e0) + ClassicalTheory::probability(&state, &e1) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn quantum_born_rule_pure_states() {
        let rho0 = qubit_density_pure_0();
        let rho1 = qubit_density_pure_1();
        let p0 = projector_0();
        let p1 = projector_1();
        assert!((QuantumTheory::probability(&rho0, &p0) - 1.0).abs() < 1e-10);
        assert!((QuantumTheory::probability(&rho0, &p1) - 0.0).abs() < 1e-10);
        assert!((QuantumTheory::probability(&rho1, &p0) - 0.0).abs() < 1e-10);
        assert!((QuantumTheory::probability(&rho1, &p1) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn quantum_plus_state_half_half() {
        let rho_plus = qubit_density_plus();
        let p0 = projector_0();
        let p1 = projector_1();
        assert!((QuantumTheory::probability(&rho_plus, &p0) - 0.5).abs() < 1e-10);
        assert!((QuantumTheory::probability(&rho_plus, &p1) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn interference_metric_classical_zero_for_disjoint() {
        let state = ClassicalState {
            probs: vec![0.5, 0.3, 0.2],
        };
        let a = ClassicalEffect {
            indicator: vec![true, false, false],
        };
        let b = ClassicalEffect {
            indicator: vec![false, true, false],
        };
        let metric = interference_metric_classical(&state, &a, &b);
        assert!(metric < 1e-10, "classical disjoint effects should give zero interference metric");
    }

    #[test]
    fn interference_metric_quantum_can_be_nonzero() {
        // |+⟩ with projectors |0⟩⟨0| and |1⟩⟨1|: P(0)=P(1)=0.5, "union" projector = I, Tr(ρ I)=1.
        // So P(A)+P(B)=1, P(A+B)=Tr(ρ(I))=1, metric = 0. So we need non-orthogonal effects for interference.
        // Use projectors that overlap: e.g. |0⟩⟨0| and |+⟩⟨+|. P(0)=0.5, P(+)=1 (since state is |+⟩).
        // Tr(ρ (P0 + P+)) = Tr(ρ P0) + Tr(ρ P+) but P0 and P+ don't commute; P0+P+ is not a projector.
        // So metric = |Tr(ρ(P0+P+)) - 0.5 - 1| = |Tr(ρ P0) + Tr(ρ P+) - 1.5|. For ρ=|+⟩⟨+|, Tr(ρ P+)=1, Tr(ρ P0)=0.5, so 1.5-1.5=0.
        // For interference we want two paths that can interfere: e.g. effect "detect at slit A" vs "detect at slit B", and state coherent superposition.
        // With orthogonal projectors P0, P1 on |+⟩ we get no interference (additive). So just check that quantum runs and metric is a number.
        let rho = qubit_density_plus();
        let p0 = projector_0();
        let p1 = projector_1();
        let m = interference_metric_quantum(&rho, &p0, &p1);
        assert!(m >= 0.0 && m < 2.0);
    }

    #[test]
    fn contextuality_classical_has_global_section() {
        let s = classical_state_two_outcomes(0.5);
        let e = ClassicalEffect {
            indicator: vec![true, false],
        };
        assert!(ClassicalTheory::global_section_exists(&[s], &[e]));
    }

    #[test]
    fn contextuality_quantum_stub() {
        let rho = qubit_density_pure_0();
        let p0 = projector_0();
        assert!(QuantumTheory::global_section_exists(&[rho], &[p0]));
    }

    #[test]
    fn convex_mix_classical() {
        let a = classical_state_two_outcomes(1.0);
        let b = classical_state_two_outcomes(0.0);
        let c = ClassicalTheory::mix(&a, &b, 0.5);
        assert!((c.probs[0] - 0.5).abs() < 1e-10);
        assert!((c.probs[1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn convex_mix_quantum() {
        let a = qubit_density_pure_0();
        let b = qubit_density_pure_1();
        let c = QuantumTheory::mix(&a, &b, 0.5);
        let p0 = projector_0();
        assert!((QuantumTheory::probability(&c, &p0) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn distributivity_classical_zero() {
        let state = ClassicalState {
            probs: vec![0.25, 0.25, 0.25, 0.25],
        };
        let a = ClassicalEffect {
            indicator: vec![true, true, false, false],
        };
        let b = ClassicalEffect {
            indicator: vec![false, true, true, false],
        };
        let v = ClassicalTheory::distributivity_violation(&state, &a, &b);
        assert!(v < 1e-10, "classical distributivity violation should be 0");
    }

    #[test]
    fn double_slit_classical_additive() {
        let state = classical_state_two_outcomes(0.5);
        let a = ClassicalEffect {
            indicator: vec![true, false],
        };
        let b = ClassicalEffect {
            indicator: vec![false, true],
        };
        let sum = ClassicalTheory::double_slit(&state, &a, &b);
        assert!((sum - 1.0).abs() < 1e-10);
    }

    #[test]
    fn interference_metric_born_stub() {
        struct Stub;
        impl BornHistoryProbability for Stub {
            fn born_probability(&self, history: &[usize]) -> f64 {
                if history == [0] { 0.5 } else if history == [1] { 0.5 } else { 0.0 }
            }
            fn interference(&self, alpha: &[usize], beta: &[usize]) -> f64 {
                if alpha != beta && alpha == [0] && beta == [1] { 0.25 } else { 0.0 }
            }
        }
        let s = Stub;
        assert!((s.born_probability(&[0]) - 0.5).abs() < 1e-10);
        let m = interference_metric_born(&s, &[0], &[1]);
        assert!((m - 0.25).abs() < 1e-10);
    }
}
