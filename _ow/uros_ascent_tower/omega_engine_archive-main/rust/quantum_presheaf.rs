//! --- yaml
//! title: quantum_presheaf
//! file_name: quantum_presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/quantum_presheaf.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Quantum Presheaf over Causal Sets (Layer 1 of Measure Problem)
///
/// ANA000000002 Solution Layer 1: Quantum Presheaf Construction
///
/// Q: Caus(C)^op → Hilb
/// For each causal event x ∈ C, assign a finite-dimensional Hilbert space Q(x) = ℂ^{d(x)}
/// where d(x) = |past(x)| (cardinality of the causal past).
///
/// Restriction maps are partial traces.

use std::collections::{BTreeMap, HashMap};

/// A finite-dimensional Hilbert space represented as density matrices
#[derive(Clone, Debug)]
pub struct QuantumHilbert {
    /// Dimension of the Hilbert space
    pub dimension: usize,
    /// Density matrix: hermitian, positive-definite, trace = 1
    pub density: Vec<Vec<Complex>>,
}

/// Complex number (for simplicity)
#[derive(Clone, Copy, Debug)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Complex { re, im }
    }

    pub fn conj(self) -> Self {
        Complex { re: self.re, im: -self.im }
    }

    pub fn abs_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

impl std::ops::Add for Complex {
    type Output = Complex;
    fn add(self, other: Complex) -> Complex {
        Complex { re: self.re + other.re, im: self.im + other.im }
    }
}

impl std::ops::Sub for Complex {
    type Output = Complex;
    fn sub(self, other: Complex) -> Complex {
        Complex { re: self.re - other.re, im: self.im - other.im }
    }
}

impl std::ops::Mul for Complex {
    type Output = Complex;
    fn mul(self, other: Complex) -> Complex {
        Complex {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }
}

impl std::ops::Mul<f64> for Complex {
    type Output = Complex;
    fn mul(self, s: f64) -> Complex {
        Complex { re: self.re * s, im: self.im * s }
    }
}

/// A causal event in the causal set
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CausalEvent(pub usize);

/// The quantum presheaf Q: Caus(C)^op → Hilb
pub struct QuantumPresheaf {
    /// For each event, the local Hilbert space dimension d(x) = |past(x)|
    local_dimensions: HashMap<CausalEvent, usize>,
    /// The causal structure (partial order)
    causal_order: BTreeMap<CausalEvent, Vec<CausalEvent>>, // x -> past(x)
}

impl QuantumPresheaf {
    /// Construct a quantum presheaf from a causal set
    pub fn new(causal_set: &CausalSet) -> Self {
        let mut local_dimensions = HashMap::new();
        let mut causal_order = BTreeMap::new();

        for &event in &causal_set.events {
            let past = causal_set.past(event);
            // Strict past: exclude the event itself. d(x) = |J⁻(x)|
            let dimension = past.len().saturating_sub(1);
            local_dimensions.insert(event, dimension.max(1)); // At least 1-dimensional
            causal_order.insert(event, past);
        }

        QuantumPresheaf {
            local_dimensions,
            causal_order,
        }
    }

    /// Get the local Hilbert space dimension at event x
    pub fn local_hilbert_space(&self, event: CausalEvent) -> usize {
        *self.local_dimensions.get(&event).unwrap_or(&1)
    }

    /// Get the restriction map from x to y (y ≤ x)
    /// Returns indices to trace out: which qubits to trace over
    pub fn restriction(&self, x: CausalEvent, y: CausalEvent) -> Vec<usize> {
        let empty_vec = vec![];
        let past_x = self.causal_order.get(&x).unwrap_or(&empty_vec);
        let past_y = self.causal_order.get(&y).unwrap_or(&empty_vec);

        // Qubits to trace: those in past(x) \ past(y)
        let mut to_trace = vec![];
        for (i, &event) in past_x.iter().enumerate() {
            if !past_y.contains(&event) {
                to_trace.push(i);
            }
        }
        to_trace
    }

    /// Partial trace: reduce density matrix by tracing out indices
    pub fn partial_trace(
        &self,
        rho: &[Vec<Complex>],
        trace_indices: &[usize],
        d_in: usize,
    ) -> Vec<Vec<Complex>> {
        if trace_indices.is_empty() {
            return rho.to_vec();
        }

        // Infer number of qubits from input dimension (assumes d_in ≈ 2^n_qubits)
        let n_qubits = {
            // ceil(log2(d_in)), but we expect d_in to be an exact power of two
            let bits = (usize::BITS - ((d_in as u64).saturating_sub(1)).leading_zeros()) as usize;
            bits
        };

        // Determine which qubits are kept (complement of trace_indices)
        let mut kept_indices = Vec::new();
        for q in 0..n_qubits {
            if !trace_indices.contains(&q) {
                kept_indices.push(q);
            }
        }

        // Compute output dimension from number of kept qubits
        let d_out = 1 << kept_indices.len();

        // Standard partial trace over the traced-out qubits
        let mut result = vec![vec![Complex::new(0.0, 0.0); d_out]; d_out];

        let n_trace = trace_indices.len();
        let trace_dim = 1 << n_trace;

        for i_kept in 0..d_out {
            for j_kept in 0..d_out {
                let mut sum = Complex::new(0.0, 0.0);

                // Sum over all configurations of the traced-out qubits
                for t in 0..trace_dim {
                    let mut full_i: usize = 0;
                    let mut full_j: usize = 0;

                    // Set bits for kept qubits according to i_kept and j_kept
                    for (pos, &q) in kept_indices.iter().enumerate() {
                        let bit_i = (i_kept >> pos) & 1;
                        let bit_j = (j_kept >> pos) & 1;
                        if bit_i == 1 {
                            full_i |= 1 << q;
                        }
                        if bit_j == 1 {
                            full_j |= 1 << q;
                        }
                    }

                    // Set bits for traced-out qubits identically in bra and ket
                    for (pos, &q) in trace_indices.iter().enumerate() {
                        let bit_t = (t >> pos) & 1;
                        if bit_t == 1 {
                            full_i |= 1 << q;
                            full_j |= 1 << q;
                        }
                    }

                    // Accumulate contribution from this configuration
                    sum = sum + rho[full_i][full_j];
                }

                result[i_kept][j_kept] = sum;
            }
        }

        result
    }

    /// Check if a state is a global section (consistent across restrictions)
    pub fn is_global_section(&self, state: &BTreeMap<CausalEvent, Vec<Vec<Complex>>>) -> bool {
        // For each pair (x, y) with y ≤ x, check consistency
        for &x in state.keys() {
            for &y in state.keys() {
                if y != x && self.is_comparable(y, x) {
                    let rho_x = state.get(&x);
                    let rho_y = state.get(&y);

                    if let (Some(rho_x), Some(rho_y)) = (rho_x, rho_y) {
                        let trace_indices = self.restriction(x, y);
                        let rho_x_restricted = self.partial_trace(rho_x, &trace_indices, self.local_hilbert_space(x));

                        // Check if rho_x_restricted ≈ rho_y
                        if !matrices_equal(&rho_x_restricted, rho_y) {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    /// Check if y is in the causal past of x
    fn is_comparable(&self, y: CausalEvent, x: CausalEvent) -> bool {
        if let Some(past_x) = self.causal_order.get(&x) {
            past_x.contains(&y)
        } else {
            false
        }
    }
}

/// A simple causal set
pub struct CausalSet {
    pub events: Vec<CausalEvent>,
    pub causal_relation: BTreeMap<(CausalEvent, CausalEvent), bool>, // (x, y) -> x ≤ y
}

impl CausalSet {
    pub fn new(events: Vec<CausalEvent>) -> Self {
        CausalSet {
            events,
            causal_relation: BTreeMap::new(),
        }
    }

    /// Add a causal relation x ≤ y
    pub fn add_relation(&mut self, x: CausalEvent, y: CausalEvent) {
        self.causal_relation.insert((x, y), true);
    }

    /// Get the causal past of x: {y : y ≤ x}
    pub fn past(&self, x: CausalEvent) -> Vec<CausalEvent> {
        self.events
            .iter()
            .filter(|&&y| {
                y == x || self.causal_relation.get(&(y, x)).copied().unwrap_or(false)
            })
            .copied()
            .collect()
    }
}

fn matrices_equal(a: &[Vec<Complex>], b: &[Vec<Complex>]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    const EPS: f64 = 1e-10;
    for (row_a, row_b) in a.iter().zip(b.iter()) {
        if row_a.len() != row_b.len() {
            return false;
        }
        for (ca, cb) in row_a.iter().zip(row_b.iter()) {
            if (ca.re - cb.re).abs() > EPS || (ca.im - cb.im).abs() > EPS {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quantum_presheaf_basic() {
        let mut cs = CausalSet::new(vec![CausalEvent(0), CausalEvent(1), CausalEvent(2)]);
        cs.add_relation(CausalEvent(0), CausalEvent(1));
        cs.add_relation(CausalEvent(0), CausalEvent(2));
        cs.add_relation(CausalEvent(1), CausalEvent(2));

        let qp = QuantumPresheaf::new(&cs);

        // Event 0 has empty past → dimension 1
        assert_eq!(qp.local_hilbert_space(CausalEvent(0)), 1);

        // Event 1 has past = {0} → dimension 1
        assert_eq!(qp.local_hilbert_space(CausalEvent(1)), 1);

        // Event 2 has past = {0, 1} → dimension 2
        assert_eq!(qp.local_hilbert_space(CausalEvent(2)), 2);
    }
}
