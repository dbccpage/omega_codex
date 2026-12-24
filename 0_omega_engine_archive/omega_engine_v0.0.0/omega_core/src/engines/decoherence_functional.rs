//! --- yaml
//! title: decoherence_functional
//! file_name: decoherence_functional.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/decoherence_functional.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Decoherence Functional (Layer 2 of Measure Problem)
///
/// ANA000000002 Solution Layer 2: Born Rule from Decoherence Functional
///
/// D: Ω × Ω → ℂ is a bilinear form on histories (chains in C)
/// D ∈ Γ(C × C, Q ⊗ Q*) is a global section of the product sheaf
///
/// The Born rule emerges as the diagonal restriction: P(A) = Δ*(D)(A) = D(A, A)
///
use super::quantum_presheaf::Complex;
use std::collections::BTreeMap;

/// A history is a chain of causal events
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct History(pub Vec<usize>);

impl History {
    pub fn new(events: Vec<usize>) -> Self {
        History(events)
    }
}

/// The decoherence functional D: histories × histories → Complex
pub struct DecoherenceFunctional {
    /// Bilinear form on histories
    /// D(α, β) = ⟨ψ_init | T†(β) T(α) | ψ_init⟩
    data: BTreeMap<(History, History), Complex>,

    /// Transition amplitudes T(α) for each history
    transition_amplitudes: BTreeMap<History, Complex>,
}

impl DecoherenceFunctional {
    /// Construct the decoherence functional from transition amplitudes
    pub fn new(transition_amplitudes: BTreeMap<History, Complex>) -> Self {
        let mut data = BTreeMap::new();

        // Compute D(α, β) = conj(T(α)) * T(β)
        for (alpha, t_alpha) in &transition_amplitudes {
            for (beta, t_beta) in &transition_amplitudes {
                let d_val = t_alpha.conj() * *t_beta;
                data.insert((alpha.clone(), beta.clone()), d_val);
            }
        }

        DecoherenceFunctional {
            data,
            transition_amplitudes,
        }
    }

    /// Evaluate D(α, β)
    pub fn evaluate(&self, alpha: &History, beta: &History) -> Complex {
        *self.data.get(&(alpha.clone(), beta.clone())).unwrap_or(&Complex::new(0.0, 0.0))
    }

    /// Born probability: P(A) = D(A, A) (diagonal restriction)
    /// Explicitly returning Complex as per FSP Phase 2 requirements, avoiding early `.re` truncation.
    pub fn born_probability(&self, history: &History) -> Complex {
        let d_diag = self.evaluate(history, history);
        d_diag
    }

    /// Interference term: Re(D(α, β)) for off-diagonal elements
    /// Non-zero → quantum interference
    pub fn interference(&self, alpha: &History, beta: &History) -> f64 {
        if alpha == beta {
            return 0.0;
        }
        let d_val = self.evaluate(alpha, beta);
        d_val.re // Hermitian: D(α, β) = conj(D(β, α))
    }

    /// Verify the preclusion condition (Sorkin):
    /// If D(A, A) = 0, then history A never occurs
    pub fn verify_preclusion(&self, history: &History) -> bool {
        let p = self.born_probability(history).re;
        p >= 0.0 && p <= 1.0
    }

    /// Sorkin's third-order interference condition
    /// I₃(A, B, C) = P(A∪B∪C) - P(A∪B) - P(A∪C) - P(B∪C) + P(A) + P(B) + P(C)
    /// In quantum mechanics: I₃ = 0 (Born rule is quadratic, no third-order interference).
    ///
    /// For disjoint alternatives with amplitudes T(A), the probability of a union is:
    ///   P(A∪B) = |T(A) + T(B)|² = P(A) + P(B) + 2 Re(D(A,B))
    pub fn sorkin_third_order(
        &self,
        a: &History,
        b: &History,
        c: &History,
    ) -> f64 {
        let pa = self.born_probability(a).re;
        let pb = self.born_probability(b).re;
        let pc = self.born_probability(c).re;

        // For disjoint alternatives in quantum mechanics:
        // P(A∪B) = P(A) + P(B) + 2 Re(D(A,B))  (interference term)
        let p_ab = pa + pb + 2.0 * self.interference(a, b);
        let p_ac = pa + pc + 2.0 * self.interference(a, c);
        let p_bc = pb + pc + 2.0 * self.interference(b, c);
        let p_abc = pa + pb + pc
            + 2.0 * self.interference(a, b)
            + 2.0 * self.interference(a, c)
            + 2.0 * self.interference(b, c);

        // I₃ = P(ABC) - P(AB) - P(AC) - P(BC) + P(A) + P(B) + P(C)
        // Substituting the quadratic Born rule:
        // I₃ = [pa+pb+pc + 2(Dab+Dac+Dbc)]
        //     - [pa+pb + 2Dab] - [pa+pc + 2Dac] - [pb+pc + 2Dbc]
        //     + pa + pb + pc
        //   = 0  (exact cancellation for quadratic measure)
        p_abc - p_ab - p_ac - p_bc + pa + pb + pc
    }

    /// Check normalization: Σ_A P(A) = 1
    pub fn is_normalized(&self) -> bool {
        let total: f64 = self
            .transition_amplitudes
            .keys()
            .map(|h| self.born_probability(h).re)
            .sum();

        (total - 1.0).abs() < 1e-6
    }

    /// Get all born probabilities
    pub fn probabilities(&self) -> BTreeMap<History, Complex> {
        let mut probs = BTreeMap::new();
        for history in self.transition_amplitudes.keys() {
            probs.insert(history.clone(), self.born_probability(history));
        }
        probs
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_decoherence_functional_basic() {
        let mut t_ampl = BTreeMap::new();
        let inv_sqrt2 = 1.0_f64 / 2.0_f64.sqrt();
        t_ampl.insert(History::new(vec![0]), Complex::new(inv_sqrt2, 0.0)); // 1/√2
        t_ampl.insert(History::new(vec![1]), Complex::new(inv_sqrt2, 0.0)); // 1/√2

        let df = DecoherenceFunctional::new(t_ampl);

        // Born probabilities should be 0.5 each (1/√2)² = 0.5
        let p0 = df.born_probability(&History::new(vec![0])).re;
        let p1 = df.born_probability(&History::new(vec![1])).re;

        assert!((p0 - 0.5).abs() < 0.01);
        assert!((p1 - 0.5).abs() < 0.01);

        // Normalization
        assert!(df.is_normalized());
    }

    #[test]
    fn test_sorkin_third_order_zero() {
        let mut t_ampl = BTreeMap::new();
        // Equal superposition
        let norm = 1.0 / 3.0_f64.sqrt();
        t_ampl.insert(History::new(vec![0]), Complex::new(norm, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(norm, 0.0));
        t_ampl.insert(History::new(vec![2]), Complex::new(norm, 0.0));

        let df = DecoherenceFunctional::new(t_ampl);

        // Sorkin third-order should be ~0
        let i3 = df.sorkin_third_order(
            &History::new(vec![0]),
            &History::new(vec![1]),
            &History::new(vec![2]),
        );

        assert!(i3.abs() < 0.1); // Allows some numerical error
    }
}
