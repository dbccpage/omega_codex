// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l453_quantum_computing__quantum_circuits.rs bytes=56756 sha256=de613fc26d1711626e45fb00a6bf6e67ac33edd137da2a35af72c0f70862ba79
//! --- yaml
//! title: quantum_computing
//! lambda: L453
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Quantum Computing / Quantum Circuits / BQP
//! substrate: Rust
//! ---
//! # L453 — Quantum Computing Circuits & Gates
//!
//! Quantum gates as unitary morphisms in Hilb. Circuits as compositions.
//! Measurement as projection functor from quantum to classical.
//!
//! Tower bridges:
//!   down -> L074 (Quantum Error Correction)
//!   across -> L097 (Quantum density matrices)
//!   up -> L066_1 (Braiding Verifier — topological QC)
//!
//! ## Core Concepts
//!
//! ### Qubit State
//! A qubit state |psi> = alpha|0> + beta|1> is a unit vector in C^2.
//! Normalization constraint: |alpha|^2 + |beta|^2 = 1.
//!
//! ### Quantum Gates
//! Gates are unitary morphisms U: C^(2^n) -> C^(2^n) satisfying U^dag U = I.
//! The standard universal gate set is {H, T, CNOT}.
//!
//! ### Measurement
//! Measurement in the computational basis {|0>, |1>} extracts classical bits
//! via Born rule: P(outcome i) = |<i|psi>|^2.
//!
//! ### BQP Characterization
//! BQP = bounded-error quantum polynomial time. A decision problem is in BQP
//! if a polynomial-size quantum circuit accepts with probability >= 2/3 for
//! YES instances and <= 1/3 for NO instances.

use num_complex::Complex64;
use serde::{Deserialize, Serialize};
use std::f64::consts::{FRAC_1_SQRT_2, PI};

// ============================================================================
// 1. Complex Number Utilities
// ============================================================================

/// Complex zero constant.
pub const ZERO: Complex64 = Complex64::new(0.0, 0.0);

/// Complex one constant.
pub const ONE: Complex64 = Complex64::new(1.0, 0.0);

/// Complex imaginary unit.
pub const I: Complex64 = Complex64::new(0.0, 1.0);

/// 1/sqrt(2) as complex.
pub fn inv_sqrt2() -> Complex64 {
    Complex64::new(FRAC_1_SQRT_2, 0.0)
}

/// exp(i * theta).
pub fn exp_i(theta: f64) -> Complex64 {
    Complex64::from_polar(1.0, theta)
}

// ============================================================================
// 2. Qubit State
// ============================================================================

/// A single qubit state |psi> = alpha|0> + beta|1>.
///
/// The state must satisfy the normalization constraint |alpha|^2 + |beta|^2 = 1.
/// This is a morphism from the terminal object 1 to C^2 in the category Hilb.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QubitState {
    /// Amplitude for |0>.
    pub alpha: (f64, f64),
    /// Amplitude for |1>.
    pub beta: (f64, f64),
}

impl QubitState {
    /// Create |0> state.
    pub fn zero() -> Self {
        Self {
            alpha: (1.0, 0.0),
            beta: (0.0, 0.0),
        }
    }

    /// Create |1> state.
    pub fn one() -> Self {
        Self {
            alpha: (0.0, 0.0),
            beta: (1.0, 0.0),
        }
    }

    /// Create |+> = (|0> + |1>)/sqrt(2).
    pub fn plus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (FRAC_1_SQRT_2, 0.0),
        }
    }

    /// Create |-> = (|0> - |1>)/sqrt(2).
    pub fn minus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (-FRAC_1_SQRT_2, 0.0),
        }
    }

    /// Create from amplitudes, auto-normalizing if needed.
    pub fn from_amplitudes(alpha: Complex64, beta: Complex64) -> Self {
        let norm_sq = alpha.norm_sqr() + beta.norm_sqr();
        let factor = norm_sq.sqrt().recip();
        Self {
            alpha: (alpha.re * factor, alpha.im * factor),
            beta: (beta.re * factor, beta.im * factor),
        }
    }

    /// Get alpha as Complex64.
    pub fn alpha_c64(&self) -> Complex64 {
        Complex64::new(self.alpha.0, self.alpha.1)
    }

    /// Get beta as Complex64.
    pub fn beta_c64(&self) -> Complex64 {
        Complex64::new(self.beta.0, self.beta.1)
    }

    /// As 2-element vector [alpha, beta].
    pub fn as_vec(&self) -> [Complex64; 2] {
        [self.alpha_c64(), self.beta_c64()]
    }

    /// Normalization check: |alpha|^2 + |beta|^2 = 1 within tolerance.
    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq = self.alpha_c64().norm_sqr() + self.beta_c64().norm_sqr();
        (norm_sq - 1.0).abs() < tol
    }

    /// Probability of measuring |0>.
    pub fn prob_zero(&self) -> f64 {
        self.alpha_c64().norm_sqr()
    }

    /// Probability of measuring |1>.
    pub fn prob_one(&self) -> f64 {
        self.beta_c64().norm_sqr()
    }

    /// Inner product <self|other>.
    pub fn inner(&self, other: &QubitState) -> Complex64 {
        self.alpha_c64().conj() * other.alpha_c64() + self.beta_c64().conj() * other.beta_c64()
    }

    /// Fidelity |<self|other>|^2.
    pub fn fidelity(&self, other: &QubitState) -> f64 {
        self.inner(other).norm_sqr()
    }
}

// ============================================================================
// 3. Multi-Qubit State (n-qubit register)
// ============================================================================

/// An n-qubit state vector in C^{2^n}.
///
/// Stored as 2^n complex amplitudes in computational basis order:
/// |00...0>, |00...1>, ..., |11...1>.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumRegister {
    /// Number of qubits.
    pub n_qubits: usize,
    /// State amplitudes (length 2^n, re/im pairs).
    pub amplitudes: Vec<(f64, f64)>,
}

impl QuantumRegister {
    /// Create |00...0> state on n qubits.
    pub fn zero_state(n_qubits: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == 0 { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    /// Create computational basis state |i> where i is the bit string.
    pub fn basis_state(n_qubits: usize, index: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == index { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    /// Dimension of the Hilbert space (2^n).
    pub fn dimension(&self) -> usize {
        1 << self.n_qubits
    }

    /// Get amplitude at index as Complex64.
    pub fn get(&self, i: usize) -> Complex64 {
        self.amplitudes
            .get(i)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    /// Set amplitude at index.
    pub fn set(&mut self, i: usize, val: Complex64) {
        self.amplitudes
            .get_mut(i)
            .map(|amp| *amp = (val.re, val.im));
    }

    /// Check normalization.
    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq: f64 = self
            .amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .sum();
        (norm_sq - 1.0).abs() < tol
    }

    /// Probability of measuring computational basis state |i>.
    pub fn prob(&self, i: usize) -> f64 {
        let amp = self.get(i);
        amp.norm_sqr()
    }

    /// Born rule: probability distribution over all basis states.
    pub fn probabilities(&self) -> Vec<f64> {
        self.amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .collect()
    }

    /// Measure all qubits in computational basis (simulated collapse).
    /// Returns the measured bit string as usize and the collapsed state.
    pub fn measure(&self) -> (usize, QuantumRegister) {
        let probs = self.probabilities();
        // Deterministic "measurement" for testing: pick max probability.
        let (outcome, _) =
            probs
                .iter()
                .enumerate()
                .fold((0, 0.0_f64), |(max_i, max_p), (i, &p)| {
                    if p > max_p {
                        (i, p)
                    } else {
                        (max_i, max_p)
                    }
                });
        (
            outcome,
            QuantumRegister::basis_state(self.n_qubits, outcome),
        )
    }

    /// Inner product <self|other>.
    pub fn inner(&self, other: &QuantumRegister) -> Complex64 {
        self.amplitudes
            .iter()
            .zip(other.amplitudes.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let a = Complex64::new(a_re, a_im);
                let b = Complex64::new(b_re, b_im);
                a.conj() * b
            })
            .sum()
    }

    /// Fidelity |<self|other>|^2.
    pub fn fidelity(&self, other: &QuantumRegister) -> f64 {
        self.inner(other).norm_sqr()
    }

    /// Tensor product self tensor other.
    pub fn tensor(&self, other: &QuantumRegister) -> QuantumRegister {
        let n_qubits = self.n_qubits + other.n_qubits;
        let amplitudes = self
            .amplitudes
            .iter()
            .flat_map(|&(a_re, a_im)| {
                let a = Complex64::new(a_re, a_im);
                other.amplitudes.iter().map(move |&(b_re, b_im)| {
                    let b = Complex64::new(b_re, b_im);
                    let c = a * b;
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumRegister {
            n_qubits,
            amplitudes,
        }
    }
}

// ============================================================================
// 4. Quantum Gate (Unitary Matrix)
// ============================================================================

/// A quantum gate as a unitary matrix.
///
/// In categorical terms, this is a morphism in the category Hilb:
/// U: C^{2^n} -> C^{2^n} satisfying U^dag U = I.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumGate {
    /// Dimension (2^n for n qubits).
    pub dim: usize,
    /// Matrix entries in row-major order (re, im pairs).
    pub matrix: Vec<(f64, f64)>,
}

impl QuantumGate {
    /// Create identity gate of given dimension.
    pub fn identity(dim: usize) -> Self {
        let matrix = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { (1.0, 0.0) } else { (0.0, 0.0) }))
            .collect();
        Self { dim, matrix }
    }

    /// Get matrix element (i, j).
    pub fn get(&self, i: usize, j: usize) -> Complex64 {
        let idx = i * self.dim + j;
        self.matrix
            .get(idx)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    /// Set matrix element (i, j).
    pub fn set(&mut self, i: usize, j: usize, val: Complex64) {
        let idx = i * self.dim + j;
        self.matrix.get_mut(idx).map(|e| *e = (val.re, val.im));
    }

    /// Create gate from 2x2 array (single qubit gate).
    pub fn from_2x2(m: [[Complex64; 2]; 2]) -> Self {
        let matrix = vec![
            (m[0][0].re, m[0][0].im),
            (m[0][1].re, m[0][1].im),
            (m[1][0].re, m[1][0].im),
            (m[1][1].re, m[1][1].im),
        ];
        Self { dim: 2, matrix }
    }

    /// Apply gate to quantum register: |psi'> = U|psi>.
    pub fn apply(&self, reg: &QuantumRegister) -> QuantumRegister {
        let amplitudes = (0..self.dim)
            .map(|i| {
                let val: Complex64 = (0..self.dim).map(|j| self.get(i, j) * reg.get(j)).sum();
                (val.re, val.im)
            })
            .collect();
        QuantumRegister {
            n_qubits: reg.n_qubits,
            amplitudes,
        }
    }

    /// Gate composition (matrix multiplication): self * other.
    pub fn compose(&self, other: &QuantumGate) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let val: Complex64 = (0..self.dim)
                        .map(|k| self.get(i, k) * other.get(k, j))
                        .sum();
                    (val.re, val.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    /// Conjugate transpose (dagger).
    pub fn dagger(&self) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let c = self.get(j, i).conj();
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    /// Check unitarity: ||U^dag U - I||_F < tol.
    pub fn is_unitary(&self, tol: f64) -> bool {
        let product = self.dagger().compose(self);
        let id = QuantumGate::identity(self.dim);
        product.frobenius_distance(&id) < tol
    }

    /// Frobenius distance ||A - B||_F.
    pub fn frobenius_distance(&self, other: &QuantumGate) -> f64 {
        self.matrix
            .iter()
            .zip(other.matrix.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let diff = Complex64::new(a_re - b_re, a_im - b_im);
                diff.norm_sqr()
            })
            .sum::<f64>()
            .sqrt()
    }

    /// Tensor product: self tensor other.
    pub fn tensor(&self, other: &QuantumGate) -> QuantumGate {
        let dim = self.dim * other.dim;
        let matrix = (0..self.dim)
            .flat_map(|i1| {
                (0..other.dim).flat_map(move |i2| {
                    (0..self.dim).flat_map(move |j1| {
                        let a = self.get(i1, j1);
                        (0..other.dim).map(move |j2| {
                            let b = other.get(i2, j2);
                            let c = a * b;
                            (c.re, c.im)
                        })
                    })
                })
            })
            .collect();
        QuantumGate { dim, matrix }
    }

    /// Trace of the matrix.
    pub fn trace(&self) -> Complex64 {
        (0..self.dim).map(|i| self.get(i, i)).sum()
    }
}

// ============================================================================
// 5. Standard Single-Qubit Gates
// ============================================================================

/// Hadamard gate: H = (1/sqrt(2)) [[1, 1], [1, -1]].
/// Creates superposition: H|0> = |+>, H|1> = |->.
pub fn hadamard() -> QuantumGate {
    let h = inv_sqrt2();
    QuantumGate::from_2x2([[h, h], [h, -h]])
}

/// Pauli-X gate (NOT): X = [[0, 1], [1, 0]].
/// Bit flip: X|0> = |1>, X|1> = |0>.
pub fn pauli_x() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, ONE], [ONE, ZERO]])
}

/// Pauli-Y gate: Y = [[0, -i], [i, 0]].
/// Y|0> = i|1>, Y|1> = -i|0>.
pub fn pauli_y() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, -I], [I, ZERO]])
}

/// Pauli-Z gate (phase flip): Z = [[1, 0], [0, -1]].
/// Z|0> = |0>, Z|1> = -|1>.
pub fn pauli_z() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, -ONE]])
}

/// S gate (phase gate): S = [[1, 0], [0, i]].
/// S = sqrt(Z).
pub fn s_gate() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, I]])
}

/// T gate (pi/8 gate): T = [[1, 0], [0, exp(i*pi/4)]].
/// T = sqrt(S). Essential for universality.
pub fn t_gate() -> QuantumGate {
    let phase = exp_i(PI / 4.0);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

/// Rotation around X-axis: Rx(theta) = cos(theta/2)*I - i*sin(theta/2)*X.
pub fn rx(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new(0.0, -(theta / 2.0).sin());
    QuantumGate::from_2x2([[c, s], [s, c]])
}

/// Rotation around Y-axis: Ry(theta) = cos(theta/2)*I - i*sin(theta/2)*Y.
pub fn ry(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new((theta / 2.0).sin(), 0.0);
    QuantumGate::from_2x2([[c, -s], [s, c]])
}

/// Rotation around Z-axis: Rz(theta) = exp(-i*theta/2)|0><0| + exp(i*theta/2)|1><1|.
pub fn rz(theta: f64) -> QuantumGate {
    let exp_neg = exp_i(-theta / 2.0);
    let exp_pos = exp_i(theta / 2.0);
    QuantumGate::from_2x2([[exp_neg, ZERO], [ZERO, exp_pos]])
}

/// General phase gate: P(phi) = [[1, 0], [0, exp(i*phi)]].
pub fn phase_gate(phi: f64) -> QuantumGate {
    let phase = exp_i(phi);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

// ============================================================================
// 6. Standard Two-Qubit Gates
// ============================================================================

/// CNOT (Controlled-NOT) gate.
/// Flips target qubit if control qubit is |1>.
/// CNOT|00> = |00>, CNOT|01> = |01>, CNOT|10> = |11>, CNOT|11> = |10>.
pub fn cnot() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(2, 2, ZERO);
    gate.set(2, 3, ONE);
    gate.set(3, 2, ONE);
    gate.set(3, 3, ZERO);
    gate
}

/// CZ (Controlled-Z) gate.
/// Applies Z to target if control is |1>.
/// CZ|11> = -|11>, identity on other basis states.
pub fn cz() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(3, 3, -ONE);
    gate
}

/// SWAP gate: exchanges two qubits.
/// SWAP|01> = |10>, SWAP|10> = |01>.
pub fn swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, ONE);
    gate.set(2, 1, ONE);
    gate.set(2, 2, ZERO);
    gate
}

/// iSWAP gate: SWAP with phase i on swapped components.
pub fn iswap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, I);
    gate.set(2, 1, I);
    gate.set(2, 2, ZERO);
    gate
}

/// sqrt(SWAP) gate.
pub fn sqrt_swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    let half = Complex64::new(0.5, 0.0);
    let half_i = Complex64::new(0.0, 0.5);
    gate.set(1, 1, half + half_i);
    gate.set(1, 2, half - half_i);
    gate.set(2, 1, half - half_i);
    gate.set(2, 2, half + half_i);
    gate
}

// ============================================================================
// 7. Toffoli Gate (CCX)
// ============================================================================

/// Toffoli gate (CCNOT): 3-qubit controlled-controlled-NOT.
/// Flips third qubit iff first two are |11>.
pub fn toffoli() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(6, 6, ZERO);
    gate.set(6, 7, ONE);
    gate.set(7, 6, ONE);
    gate.set(7, 7, ZERO);
    gate
}

/// Fredkin gate (CSWAP): controlled-SWAP.
/// Swaps qubits 2 and 3 iff qubit 1 is |1>.
pub fn fredkin() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(5, 5, ZERO);
    gate.set(5, 6, ONE);
    gate.set(6, 5, ONE);
    gate.set(6, 6, ZERO);
    gate
}

// ============================================================================
// 8. Gate Set Universality
// ============================================================================

/// Universal gate set classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateSetType {
    /// {H, T, CNOT} — standard universal set.
    Clifford_T,
    /// {Rx, Ry, Rz, CNOT} — continuous parameter universal.
    Rotation_CNOT,
    /// Only Clifford gates {H, S, CNOT} — efficiently simulable.
    CliffordOnly,
    /// Custom/unknown set.
    Custom,
}

/// Verdict on gate set universality.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UniversalityVerdict {
    /// Type of gate set.
    pub gate_set_type: GateSetType,
    /// Whether the set is universal for quantum computation.
    pub is_universal: bool,
    /// Whether the set generates Clifford group.
    pub generates_clifford: bool,
    /// Whether the set includes a non-Clifford gate (required for universality).
    pub has_non_clifford: bool,
    /// Diagnostic message.
    pub diagnostic: String,
}

/// Check if a gate set is approximately universal.
///
/// The Solovay-Kitaev theorem guarantees that {H, T, CNOT} can approximate
/// any unitary to precision epsilon using O(log^c(1/epsilon)) gates.
pub fn check_universality(gates: &[&QuantumGate]) -> UniversalityVerdict {
    // Check for presence of key gates by comparing to standards.
    let h = hadamard();
    let t = t_gate();
    let cn = cnot();
    let s = s_gate();

    let has_hadamard = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&h) < 1e-8);
    let has_t = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&t) < 1e-8);
    let has_cnot = gates
        .iter()
        .any(|g| g.dim == 4 && g.frobenius_distance(&cn) < 1e-8);
    let has_s = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&s) < 1e-8);

    let generates_clifford = has_hadamard && (has_s || has_t) && has_cnot;
    let has_non_clifford = has_t; // T gate is non-Clifford.

    let is_universal = generates_clifford && has_non_clifford;

    let gate_set_type = match (has_hadamard, has_t, has_cnot, has_s) {
        (true, true, true, _) => GateSetType::Clifford_T,
        (true, false, true, true) => GateSetType::CliffordOnly,
        _ => GateSetType::Custom,
    };

    let diagnostic = match is_universal {
        true => format!(
            "UNIVERSAL: Gate set generates SU(2^n) via Solovay-Kitaev. \
             H={}, T={}, CNOT={}.",
            has_hadamard, has_t, has_cnot
        ),
        false => format!(
            "NOT UNIVERSAL: Missing components. H={}, T={}, CNOT={}. \
             Clifford={}, Non-Clifford={}.",
            has_hadamard, has_t, has_cnot, generates_clifford, has_non_clifford
        ),
    };

    UniversalityVerdict {
        gate_set_type,
        is_universal,
        generates_clifford,
        has_non_clifford,
        diagnostic,
    }
}

// ============================================================================
// 9. Measurement and Born Rule
// ============================================================================

/// Result of a quantum measurement.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementResult {
    /// Measured outcome (computational basis index).
    pub outcome: usize,
    /// Probability of this outcome.
    pub probability: f64,
    /// Post-measurement state (collapsed).
    pub post_state: QuantumRegister,
}

/// Perform computational basis measurement on qubit `target` of a register.
/// Returns probabilities for |0> and |1> outcomes.
pub fn measure_qubit(reg: &QuantumRegister, target: usize) -> (f64, f64) {
    let dim = reg.dimension();
    let mask = 1 << (reg.n_qubits - 1 - target);

    let (prob0, prob1) = (0..dim).fold((0.0, 0.0), |(p0, p1), i| {
        let amp_sq = reg.get(i).norm_sqr();
        match (i & mask) == 0 {
            true => (p0 + amp_sq, p1),
            false => (p0, p1 + amp_sq),
        }
    });

    (prob0, prob1)
}

/// Projector onto |0> on qubit `target` in n-qubit system.
pub fn projector_zero(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) == 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

/// Projector onto |1> on qubit `target` in n-qubit system.
pub fn projector_one(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) != 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

// ============================================================================
// 10. Entanglement Witness
// ============================================================================

/// Entanglement properties of a two-qubit state.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntanglementWitness {
    /// Concurrence C in [0, 1]. C = 0 means separable.
    pub concurrence: f64,
    /// Whether state is entangled (C > 0).
    pub is_entangled: bool,
    /// Schmidt coefficients (for pure bipartite states).
    pub schmidt_coeffs: Vec<f64>,
    /// Entanglement entropy (von Neumann entropy of reduced density matrix).
    pub entanglement_entropy: f64,
}

/// Compute concurrence for a two-qubit pure state.
///
/// For |psi> = sum_{ij} a_{ij} |ij>, the concurrence is:
/// C = 2|a_{00}*a_{11} - a_{01}*a_{10}|.
pub fn concurrence_pure_2qubit(reg: &QuantumRegister) -> f64 {
    (reg.n_qubits != 2).then_some(0.0).unwrap_or_else(|| {
        let a00 = reg.get(0);
        let a01 = reg.get(1);
        let a10 = reg.get(2);
        let a11 = reg.get(3);
        2.0 * (a00 * a11 - a01 * a10).norm()
    })
}

/// Compute Schmidt decomposition for bipartite pure state.
///
/// For a state |psi> in H_A tensor H_B, returns Schmidt coefficients
/// lambda_i such that |psi> = sum_i sqrt(lambda_i) |a_i> tensor |b_i>.
pub fn schmidt_decomposition(reg: &QuantumRegister, n_a: usize) -> Vec<f64> {
    let n_b = reg.n_qubits - n_a;
    let dim_a = 1 << n_a;
    let dim_b = 1 << n_b;

    // Build coefficient matrix C[i_a][i_b] = amplitude[i_a * dim_b + i_b].
    // Schmidt coefficients are singular values of C.
    // For simplicity, compute C^dag C and take sqrt of eigenvalues.

    // C^dag C is dim_b x dim_b.
    let c_dag_c: Vec<Complex64> = (0..dim_b)
        .flat_map(|j1| {
            (0..dim_b).map(move |j2| {
                (0..dim_a)
                    .map(|i| {
                        let c1 = reg.get(i * dim_b + j1);
                        let c2 = reg.get(i * dim_b + j2);
                        c1.conj() * c2
                    })
                    .sum::<Complex64>()
            })
        })
        .collect();

    // Extract eigenvalues (for 2x2 case, use quadratic formula).
    match dim_b {
        1 => vec![c_dag_c.first().map(|c| c.re.sqrt()).unwrap_or(0.0)],
        2 => {
            let a = c_dag_c[0].re;
            let b = c_dag_c[1];
            let c = c_dag_c[2];
            let d = c_dag_c[3].re;
            let trace = a + d;
            let det = a * d - (b * c).re;
            let disc = (trace * trace - 4.0 * det).max(0.0).sqrt();
            let l1 = ((trace + disc) / 2.0).max(0.0).sqrt();
            let l2 = ((trace - disc) / 2.0).max(0.0).sqrt();
            vec![l1, l2].into_iter().filter(|&x| x > 1e-12).collect()
        }
        _ => {
            // General case: return diagonal approximation.
            (0..dim_b)
                .map(|i| c_dag_c[i * dim_b + i].re.max(0.0).sqrt())
                .filter(|&x| x > 1e-12)
                .collect()
        }
    }
}

/// Compute entanglement witness for 2-qubit state.
pub fn entanglement_witness_2qubit(reg: &QuantumRegister) -> EntanglementWitness {
    let concurrence = concurrence_pure_2qubit(reg);
    let schmidt_coeffs = schmidt_decomposition(reg, 1);

    // Entanglement entropy: S = -sum_i lambda_i^2 * log(lambda_i^2).
    let entanglement_entropy = schmidt_coeffs
        .iter()
        .map(|&s| {
            let p = s * s;
            match p > 1e-12 {
                true => -p * p.ln(),
                false => 0.0,
            }
        })
        .sum();

    EntanglementWitness {
        concurrence,
        is_entangled: concurrence > 1e-10,
        schmidt_coeffs,
        entanglement_entropy,
    }
}

// ============================================================================
// 11. No-Cloning Theorem (Formal Structure)
// ============================================================================

/// No-cloning theorem proof structure.
///
/// Theorem: There exists no unitary U such that for all |psi>:
///   U(|psi> tensor |0>) = |psi> tensor |psi>.
///
/// Proof sketch:
/// 1. Assume such U exists.
/// 2. For orthogonal |a>, |b>: U(|a>|0>) = |a>|a>, U(|b>|0>) = |b>|b>.
/// 3. Consider |+> = (|a> + |b>)/sqrt(2).
/// 4. By linearity: U(|+>|0>) = (|a>|a> + |b>|b>)/sqrt(2).
/// 5. But cloning requires: |+>|+> = (|a>|a> + |a>|b> + |b>|a> + |b>|b>)/2.
/// 6. These are unequal => contradiction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoCloningVerdict {
    /// Fidelity between U(|psi>|0>) and |psi>|psi>.
    pub cloning_fidelity: f64,
    /// Whether perfect cloning was achieved.
    pub perfect_cloning: bool,
    /// Diagnostic explaining the obstruction.
    pub diagnostic: String,
}

/// Test if a unitary achieves cloning for a given input state.
///
/// Computes fidelity F = |<psi psi|U|psi 0>|^2.
pub fn test_cloning(u: &QuantumGate, input: &QubitState) -> NoCloningVerdict {
    // Build |psi> tensor |0>.
    let psi_reg = QuantumRegister {
        n_qubits: 1,
        amplitudes: vec![input.alpha, input.beta],
    };
    let zero_reg = QuantumRegister::zero_state(1);
    let input_reg = psi_reg.tensor(&zero_reg);

    // Apply U.
    let output = u.apply(&input_reg);

    // Build target |psi> tensor |psi>.
    let target = psi_reg.tensor(&psi_reg);

    let cloning_fidelity = output.fidelity(&target);
    let perfect_cloning = cloning_fidelity > 1.0 - 1e-10;

    let diagnostic = match perfect_cloning {
        true => "WARNING: Apparent perfect cloning detected — verify unitarity.".into(),
        false => format!(
            "NO-CLONING CONFIRMED: Cloning fidelity = {:.6} < 1. \
             The no-cloning theorem holds as expected.",
            cloning_fidelity
        ),
    };

    NoCloningVerdict {
        cloning_fidelity,
        perfect_cloning,
        diagnostic,
    }
}

// ============================================================================
// 12. Quantum Circuit (Gate Composition)
// ============================================================================

/// A quantum circuit as a sequence of gates.
///
/// In categorical terms, a circuit is a composition of morphisms:
/// C = G_n . G_{n-1} . ... . G_1 in the category Hilb.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCircuit {
    /// Number of qubits.
    pub n_qubits: usize,
    /// Sequence of (gate, target_qubits).
    pub gates: Vec<CircuitGate>,
}

/// A gate in a circuit, with its target qubits.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CircuitGate {
    /// The gate matrix.
    pub gate: QuantumGate,
    /// Target qubit indices (least significant = rightmost).
    pub targets: Vec<usize>,
}

impl QuantumCircuit {
    /// Create empty circuit on n qubits.
    pub fn new(n_qubits: usize) -> Self {
        Self {
            n_qubits,
            gates: Vec::new(),
        }
    }

    /// Add a single-qubit gate on target qubit.
    pub fn add_single(&mut self, gate: QuantumGate, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![target],
        });
    }

    /// Add a two-qubit gate (control, target).
    pub fn add_two(&mut self, gate: QuantumGate, control: usize, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![control, target],
        });
    }

    /// Circuit depth (number of gate layers).
    pub fn depth(&self) -> usize {
        self.gates.len()
    }

    /// Total gate count.
    pub fn gate_count(&self) -> usize {
        self.gates.len()
    }

    /// Compile circuit to full unitary matrix.
    pub fn to_unitary(&self) -> QuantumGate {
        let dim = 1 << self.n_qubits;
        self.gates
            .iter()
            .fold(QuantumGate::identity(dim), |acc, cg| {
                let full_gate = self.embed_gate(&cg.gate, &cg.targets);
                full_gate.compose(&acc)
            })
    }

    /// Execute circuit on initial state.
    pub fn execute(&self, initial: &QuantumRegister) -> QuantumRegister {
        self.gates.iter().fold(initial.clone(), |state, cg| {
            let full_gate = self.embed_gate(&cg.gate, &cg.targets);
            full_gate.apply(&state)
        })
    }

    /// Embed a small gate into the full n-qubit space.
    fn embed_gate(&self, gate: &QuantumGate, targets: &[usize]) -> QuantumGate {
        let dim = 1 << self.n_qubits;

        match targets.len() {
            1 => {
                // Single-qubit gate on target.
                let t = targets[0];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let other_bits_match = (i ^ j) & !(1 << (self.n_qubits - 1 - t)) == 0;
                            match other_bits_match {
                                true => {
                                    let c = gate.get(t_bit_i, t_bit_j);
                                    (c.re, c.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            2 => {
                // Two-qubit gate on control, target.
                let c = targets[0];
                let t = targets[1];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let c_bit_i = (i >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let c_bit_j = (j >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let gate_i = c_bit_i * 2 + t_bit_i;
                            let gate_j = c_bit_j * 2 + t_bit_j;
                            let mask =
                                (1 << (self.n_qubits - 1 - c)) | (1 << (self.n_qubits - 1 - t));
                            let other_bits_match = (i ^ j) & !mask == 0;
                            match other_bits_match {
                                true => {
                                    let elem = gate.get(gate_i, gate_j);
                                    (elem.re, elem.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            _ => QuantumGate::identity(dim),
        }
    }
}

// ============================================================================
// 13. Quantum Errors (CPTP Maps)
// ============================================================================

/// A quantum channel as a CPTP (completely positive trace-preserving) map.
///
/// Represented via Kraus operators: rho -> sum_k E_k rho E_k^dag.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumChannel {
    /// Dimension.
    pub dim: usize,
    /// Kraus operators.
    pub kraus_ops: Vec<QuantumGate>,
}

impl QuantumChannel {
    /// Check trace-preserving: sum_k E_k^dag E_k = I.
    pub fn is_trace_preserving(&self, tol: f64) -> bool {
        let sum = self
            .kraus_ops
            .iter()
            .fold(QuantumGate::identity(self.dim), |acc, e| {
                let e_dag_e = e.dagger().compose(e);
                // Add to accumulator (element-wise).
                let matrix = acc
                    .matrix
                    .iter()
                    .zip(e_dag_e.matrix.iter())
                    .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re - 1.0, a_im + b_im)) // subtract identity contribution later
                    .collect();
                QuantumGate {
                    dim: self.dim,
                    matrix,
                }
            });

        // Should be zero matrix (we subtracted I for each Kraus op, need to add back (n-1)*I).
        let n = self.kraus_ops.len();
        let correction = (n - 1) as f64;
        let sum_corrected_norm: f64 = sum
            .matrix
            .iter()
            .enumerate()
            .map(|(idx, &(re, im))| {
                let i = idx / self.dim;
                let j = idx % self.dim;
                let diag_correction = (i == j).then_some(correction).unwrap_or(0.0);
                let re_c = re + diag_correction;
                re_c * re_c + im * im
            })
            .sum::<f64>()
            .sqrt();

        sum_corrected_norm < tol
    }
}

/// Depolarizing channel: with probability p, replace state with I/d.
/// E_0 = sqrt(1-p) * I, E_k = sqrt(p/3) * sigma_k for k = X, Y, Z.
pub fn depolarizing_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p_3 = (p / 3.0).sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e2 = {
        let mut g = pauli_y();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e3 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1, e2, e3],
    }
}

/// Bit-flip channel: X with probability p.
/// E_0 = sqrt(1-p) * I, E_1 = sqrt(p) * X.
pub fn bit_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

/// Phase-flip channel: Z with probability p.
/// E_0 = sqrt(1-p) * I, E_1 = sqrt(p) * Z.
pub fn phase_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

/// Amplitude damping channel (T1 decay): |1> -> |0> with rate gamma.
/// E_0 = [[1, 0], [0, sqrt(1-gamma)]], E_1 = [[0, sqrt(gamma)], [0, 0]].
pub fn amplitude_damping_channel(gamma: f64) -> QuantumChannel {
    let sqrt_1_g = (1.0 - gamma).sqrt();
    let sqrt_g = gamma.sqrt();

    let e0 = QuantumGate::from_2x2([[ONE, ZERO], [ZERO, Complex64::new(sqrt_1_g, 0.0)]]);

    let e1 = QuantumGate::from_2x2([[ZERO, Complex64::new(sqrt_g, 0.0)], [ZERO, ZERO]]);

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

// ============================================================================
// 14. BQP Characterization
// ============================================================================

/// BQP (Bounded-error Quantum Polynomial time) decision problem instance.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BQPInstance {
    /// Problem size parameter n.
    pub size: usize,
    /// Number of qubits used.
    pub n_qubits: usize,
    /// Circuit depth (polynomial in n).
    pub circuit_depth: usize,
    /// Acceptance probability for YES instances.
    pub yes_probability: f64,
    /// Acceptance probability for NO instances.
    pub no_probability: f64,
    /// Whether this satisfies BQP promise gap.
    pub satisfies_bqp_promise: bool,
}

/// Check if a circuit satisfies BQP promise (2/3 vs 1/3 gap).
pub fn check_bqp_promise(yes_prob: f64, no_prob: f64) -> bool {
    yes_prob >= 2.0 / 3.0 && no_prob <= 1.0 / 3.0
}

/// Simulate a BQP decision circuit and return acceptance probability.
pub fn simulate_bqp_acceptance(circuit: &QuantumCircuit, accept_states: &[usize]) -> f64 {
    let initial = QuantumRegister::zero_state(circuit.n_qubits);
    let final_state = circuit.execute(&initial);
    accept_states.iter().map(|&i| final_state.prob(i)).sum()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ========== Qubit State Tests ==========

    #[test]
    fn test_qubit_zero_state() {
        let q = QubitState::zero();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 1.0).abs() < 1e-10);
        assert!(q.prob_one().abs() < 1e-10);
    }

    #[test]
    fn test_qubit_one_state() {
        let q = QubitState::one();
        assert!(q.is_normalized(1e-10));
        assert!(q.prob_zero().abs() < 1e-10);
        assert!((q.prob_one() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_plus_state() {
        let q = QubitState::plus();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 0.5).abs() < 1e-10);
        assert!((q.prob_one() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_same_state() {
        let q = QubitState::plus();
        assert!((q.fidelity(&q) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_orthogonal() {
        let q0 = QubitState::zero();
        let q1 = QubitState::one();
        assert!(q0.fidelity(&q1).abs() < 1e-10);
    }

    // ========== Gate Tests ==========

    #[test]
    fn test_hadamard_squared_is_identity() {
        let h = hadamard();
        let h2 = h.compose(&h);
        let id = QuantumGate::identity(2);
        assert!(h2.frobenius_distance(&id) < 1e-10, "H^2 must equal I");
    }

    #[test]
    fn test_hadamard_is_unitary() {
        let h = hadamard();
        assert!(h.is_unitary(1e-10), "Hadamard must be unitary");
    }

    #[test]
    fn test_pauli_x_squared_is_identity() {
        let x = pauli_x();
        let x2 = x.compose(&x);
        let id = QuantumGate::identity(2);
        assert!(x2.frobenius_distance(&id) < 1e-10, "X^2 must equal I");
    }

    #[test]
    fn test_pauli_y_squared_is_identity() {
        let y = pauli_y();
        let y2 = y.compose(&y);
        let id = QuantumGate::identity(2);
        assert!(y2.frobenius_distance(&id) < 1e-10, "Y^2 must equal I");
    }

    #[test]
    fn test_pauli_z_squared_is_identity() {
        let z = pauli_z();
        let z2 = z.compose(&z);
        let id = QuantumGate::identity(2);
        assert!(z2.frobenius_distance(&id) < 1e-10, "Z^2 must equal I");
    }

    #[test]
    fn test_s_gate_squared_is_z() {
        let s = s_gate();
        let s2 = s.compose(&s);
        let z = pauli_z();
        assert!(s2.frobenius_distance(&z) < 1e-10, "S^2 must equal Z");
    }

    #[test]
    fn test_t_gate_is_unitary() {
        let t = t_gate();
        assert!(t.is_unitary(1e-10), "T gate must be unitary");
    }

    #[test]
    fn test_cnot_is_unitary() {
        let cn = cnot();
        assert!(cn.is_unitary(1e-10), "CNOT must be unitary");
    }

    #[test]
    fn test_cnot_entangles() {
        // CNOT(|+>|0>) = (|00> + |11>)/sqrt(2) (Bell state).
        let mut circuit = QuantumCircuit::new(2);
        circuit.add_single(hadamard(), 0);
        circuit.add_two(cnot(), 0, 1);

        let initial = QuantumRegister::zero_state(2);
        let final_state = circuit.execute(&initial);

        // Check entanglement.
        let witness = entanglement_witness_2qubit(&final_state);
        assert!(witness.is_entangled, "Bell state must be entangled");
        assert!(
            (witness.concurrence - 1.0).abs() < 1e-8,
            "Bell state has maximal concurrence"
        );
    }

    #[test]
    fn test_toffoli_is_unitary() {
        let tof = toffoli();
        assert!(tof.is_unitary(1e-10), "Toffoli must be unitary");
    }

    #[test]
    fn test_swap_is_unitary() {
        let sw = swap();
        assert!(sw.is_unitary(1e-10), "SWAP must be unitary");
    }

    #[test]
    fn test_swap_squared_is_identity() {
        let sw = swap();
        let sw2 = sw.compose(&sw);
        let id = QuantumGate::identity(4);
        assert!(sw2.frobenius_distance(&id) < 1e-10, "SWAP^2 must equal I");
    }

    // ========== Born Rule Tests ==========

    #[test]
    fn test_born_rule_zero_state() {
        let reg = QuantumRegister::zero_state(1);
        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 1.0).abs() < 1e-10);
        assert!(p1.abs() < 1e-10);
    }

    #[test]
    fn test_born_rule_hadamard_state() {
        let mut reg = QuantumRegister::zero_state(1);
        let h = hadamard();
        // Apply H manually.
        reg = QuantumGate::identity(2).apply(&reg);
        let h_full =
            QuantumGate::from_2x2([[inv_sqrt2(), inv_sqrt2()], [inv_sqrt2(), -inv_sqrt2()]]);
        reg = h_full.apply(&reg);

        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_probabilities_sum_to_one() {
        let reg = QuantumRegister::basis_state(3, 5);
        let probs = reg.probabilities();
        let sum: f64 = probs.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10);
    }

    // ========== Entanglement Tests ==========

    #[test]
    fn test_separable_state_has_zero_concurrence() {
        // |00> is separable.
        let reg = QuantumRegister::zero_state(2);
        let conc = concurrence_pure_2qubit(&reg);
        assert!(conc.abs() < 1e-10, "Separable state must have C=0");
    }

    #[test]
    fn test_bell_state_has_maximal_concurrence() {
        // |00> + |11> / sqrt(2).
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let conc = concurrence_pure_2qubit(&reg);
        assert!(
            (conc - 1.0).abs() < 1e-8,
            "Bell state must have C=1, got {}",
            conc
        );
    }

    #[test]
    fn test_schmidt_decomposition_separable() {
        // |00> has one Schmidt coefficient = 1.
        let reg = QuantumRegister::zero_state(2);
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 1);
        assert!((coeffs[0] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_schmidt_decomposition_bell_state() {
        // Bell state has two equal Schmidt coefficients.
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 2);
        coeffs.iter().for_each(|&c| {
            assert!((c - FRAC_1_SQRT_2).abs() < 1e-8);
        });
    }

    // ========== Universality Tests ==========

    #[test]
    fn test_clifford_t_is_universal() {
        let h = hadamard();
        let t = t_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &t, &cn]);
        assert!(verdict.is_universal, "H, T, CNOT must be universal");
        assert_eq!(verdict.gate_set_type, GateSetType::Clifford_T);
    }

    #[test]
    fn test_clifford_only_not_universal() {
        let h = hadamard();
        let s = s_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &s, &cn]);
        assert!(!verdict.is_universal, "H, S, CNOT is not universal");
        assert!(verdict.generates_clifford);
        assert!(!verdict.has_non_clifford);
    }

    // ========== No-Cloning Tests ==========

    #[test]
    fn test_no_cloning_theorem() {
        // CNOT cannot clone arbitrary states.
        let cn = cnot();
        let plus = QubitState::plus();
        let verdict = test_cloning(&cn, &plus);
        assert!(
            !verdict.perfect_cloning,
            "No-cloning theorem must hold: perfect cloning should be impossible"
        );
        assert!(
            verdict.cloning_fidelity < 1.0 - 1e-8,
            "Cloning fidelity must be < 1"
        );
    }

    #[test]
    fn test_cnot_clones_computational_basis() {
        // CNOT does clone computational basis states (special case).
        let cn = cnot();
        let zero = QubitState::zero();
        let verdict = test_cloning(&cn, &zero);
        // |0>|0> -> |0>|0> works trivially.
        assert!(
            verdict.cloning_fidelity > 0.99,
            "CNOT clones |0> state (edge case)"
        );
    }

    // ========== Circuit Tests ==========

    #[test]
    fn test_circuit_identity_preserves_state() {
        let circuit = QuantumCircuit::new(2);
        let initial = QuantumRegister::basis_state(2, 2);
        let final_state = circuit.execute(&initial);
        assert!((final_state.fidelity(&initial) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_hadamard_creates_superposition() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);

        let initial = QuantumRegister::zero_state(1);
        let final_state = circuit.execute(&initial);

        let (p0, p1) = measure_qubit(&final_state, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_to_unitary() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);
        circuit.add_single(pauli_z(), 0);
        circuit.add_single(hadamard(), 0);

        let u = circuit.to_unitary();
        // H Z H = X.
        let x = pauli_x();
        assert!(u.frobenius_distance(&x) < 1e-8, "H Z H must equal X");
    }

    // ========== Quantum Error Channel Tests ==========

    #[test]
    fn test_depolarizing_channel_valid() {
        let channel = depolarizing_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 4);
        // All Kraus ops should be 2x2.
        channel.kraus_ops.iter().for_each(|e| {
            assert_eq!(e.dim, 2);
        });
    }

    #[test]
    fn test_bit_flip_channel_valid() {
        let channel = bit_flip_channel(0.2);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_phase_flip_channel_valid() {
        let channel = phase_flip_channel(0.3);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_amplitude_damping_channel_valid() {
        let channel = amplitude_damping_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    // ========== Rotation Gates Tests ==========

    #[test]
    fn test_rx_is_unitary() {
        let rx_pi = rx(PI);
        assert!(rx_pi.is_unitary(1e-10), "Rx(pi) must be unitary");
    }

    #[test]
    fn test_ry_is_unitary() {
        let ry_pi = ry(PI);
        assert!(ry_pi.is_unitary(1e-10), "Ry(pi) must be unitary");
    }

    #[test]
    fn test_rz_is_unitary() {
        let rz_pi = rz(PI);
        assert!(rz_pi.is_unitary(1e-10), "Rz(pi) must be unitary");
    }

    #[test]
    fn test_rx_pi_is_iX() {
        // Rx(pi) = -i X (up to global phase).
        let rx_pi = rx(PI);
        let x = pauli_x();
        // Check |Rx(pi) - (-i)X| or check equivalence up to phase.
        // Process fidelity.
        let trace = rx_pi.dagger().compose(&x).trace();
        let fidelity = (trace.norm() / 2.0).powi(2);
        assert!(fidelity > 0.99, "Rx(pi) ~ -iX");
    }

    // ========== BQP Tests ==========

    #[test]
    fn test_bqp_promise_gap() {
        assert!(check_bqp_promise(0.67, 0.33));
        assert!(check_bqp_promise(1.0, 0.0));
        assert!(!check_bqp_promise(0.5, 0.5));
    }

    // ========== Tensor Product Tests ==========

    #[test]
    fn test_register_tensor_product() {
        let reg0 = QuantumRegister::zero_state(1);
        let reg1 = QuantumRegister::basis_state(1, 1);
        let tensor = reg0.tensor(&reg1);
        assert_eq!(tensor.n_qubits, 2);
        // |0> tensor |1> = |01> = basis state 1.
        assert!((tensor.get(1).norm_sqr() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_gate_tensor_product() {
        let h = hadamard();
        let x = pauli_x();
        let hx = h.tensor(&x);
        assert_eq!(hx.dim, 4);
        assert!(hx.is_unitary(1e-10), "H tensor X must be unitary");
    }

    // ========== Additional Coverage ==========

    #[test]
    fn test_quantum_register_inner_product() {
        let reg1 = QuantumRegister::zero_state(2);
        let reg2 = QuantumRegister::basis_state(2, 0);
        let inner = reg1.inner(&reg2);
        assert!((inner.re - 1.0).abs() < 1e-10);
        assert!(inner.im.abs() < 1e-10);
    }

    #[test]
    fn test_gate_trace() {
        let id = QuantumGate::identity(4);
        let tr = id.trace();
        assert!((tr.re - 4.0).abs() < 1e-10);
        assert!(tr.im.abs() < 1e-10);
    }

    #[test]
    fn test_iswap_is_unitary() {
        let isw = iswap();
        assert!(isw.is_unitary(1e-10), "iSWAP must be unitary");
    }

    #[test]
    fn test_sqrt_swap_is_unitary() {
        let ssw = sqrt_swap();
        assert!(ssw.is_unitary(1e-10), "sqrt(SWAP) must be unitary");
    }

    #[test]
    fn test_sqrt_swap_squared_is_swap() {
        let ssw = sqrt_swap();
        let ssw2 = ssw.compose(&ssw);
        let sw = swap();
        assert!(
            ssw2.frobenius_distance(&sw) < 1e-8,
            "sqrt(SWAP)^2 must equal SWAP"
        );
    }

    #[test]
    fn test_fredkin_is_unitary() {
        let fred = fredkin();
        assert!(fred.is_unitary(1e-10), "Fredkin must be unitary");
    }

    #[test]
    fn test_cz_is_unitary() {
        let cz_gate = cz();
        assert!(cz_gate.is_unitary(1e-10), "CZ must be unitary");
    }

    #[test]
    fn test_phase_gate_is_unitary() {
        let p = phase_gate(PI / 3.0);
        assert!(p.is_unitary(1e-10), "Phase gate must be unitary");
    }

    #[test]
    fn test_projectors_sum_to_identity() {
        let p0 = projector_zero(2, 0);
        let p1 = projector_one(2, 0);
        let sum = {
            let matrix = p0
                .matrix
                .iter()
                .zip(p1.matrix.iter())
                .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re, a_im + b_im))
                .collect();
            QuantumGate { dim: 4, matrix }
        };
        let id = QuantumGate::identity(4);
        assert!(sum.frobenius_distance(&id) < 1e-10, "P_0 + P_1 = I");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l453_quantum_computing__quantum_circuits.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_circuits.rs bytes=41557 sha256=bcf69072582f9739474bb2e63bb8a304906292c5801512beadf6ae3ca0fdafa1

use num_complex::Complex64;
use serde::{Deserialize, Serialize};
use std::f64::consts::{FRAC_1_SQRT_2, PI};

pub const ZERO: Complex64 = Complex64::new(0.0, 0.0);

pub const ONE: Complex64 = Complex64::new(1.0, 0.0);

pub const I: Complex64 = Complex64::new(0.0, 1.0);

pub fn inv_sqrt2() -> Complex64 {
    Complex64::new(FRAC_1_SQRT_2, 0.0)
}

pub fn exp_i(theta: f64) -> Complex64 {
    Complex64::from_polar(1.0, theta)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QubitState {
    pub alpha: (f64, f64),
    pub beta: (f64, f64),
}

impl QubitState {
    pub fn zero() -> Self {
        Self {
            alpha: (1.0, 0.0),
            beta: (0.0, 0.0),
        }
    }

    pub fn one() -> Self {
        Self {
            alpha: (0.0, 0.0),
            beta: (1.0, 0.0),
        }
    }

    pub fn plus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (FRAC_1_SQRT_2, 0.0),
        }
    }

    pub fn minus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (-FRAC_1_SQRT_2, 0.0),
        }
    }

    pub fn from_amplitudes(alpha: Complex64, beta: Complex64) -> Self {
        let norm_sq = alpha.norm_sqr() + beta.norm_sqr();
        let factor = norm_sq.sqrt().recip();
        Self {
            alpha: (alpha.re * factor, alpha.im * factor),
            beta: (beta.re * factor, beta.im * factor),
        }
    }

    pub fn alpha_c64(&self) -> Complex64 {
        Complex64::new(self.alpha.0, self.alpha.1)
    }

    pub fn beta_c64(&self) -> Complex64 {
        Complex64::new(self.beta.0, self.beta.1)
    }

    pub fn as_vec(&self) -> [Complex64; 2] {
        [self.alpha_c64(), self.beta_c64()]
    }

    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq = self.alpha_c64().norm_sqr() + self.beta_c64().norm_sqr();
        (norm_sq - 1.0).abs() < tol
    }

    pub fn prob_zero(&self) -> f64 {
        self.alpha_c64().norm_sqr()
    }

    pub fn prob_one(&self) -> f64 {
        self.beta_c64().norm_sqr()
    }

    pub fn inner(&self, other: &QubitState) -> Complex64 {
        self.alpha_c64().conj() * other.alpha_c64() + self.beta_c64().conj() * other.beta_c64()
    }

    pub fn fidelity(&self, other: &QubitState) -> f64 {
        self.inner(other).norm_sqr()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumRegister {
    pub n_qubits: usize,
    pub amplitudes: Vec<(f64, f64)>,
}

impl QuantumRegister {
    pub fn zero_state(n_qubits: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == 0 { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    pub fn basis_state(n_qubits: usize, index: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == index { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    pub fn dimension(&self) -> usize {
        1 << self.n_qubits
    }

    pub fn get(&self, i: usize) -> Complex64 {
        self.amplitudes
            .get(i)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    pub fn set(&mut self, i: usize, val: Complex64) {
        self.amplitudes
            .get_mut(i)
            .map(|amp| *amp = (val.re, val.im));
    }

    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq: f64 = self
            .amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .sum();
        (norm_sq - 1.0).abs() < tol
    }

    pub fn prob(&self, i: usize) -> f64 {
        let amp = self.get(i);
        amp.norm_sqr()
    }

    pub fn probabilities(&self) -> Vec<f64> {
        self.amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .collect()
    }

    pub fn measure(&self) -> (usize, QuantumRegister) {
        let probs = self.probabilities();
        let (outcome, _) =
            probs
                .iter()
                .enumerate()
                .fold((0, 0.0_f64), |(max_i, max_p), (i, &p)| {
                    if p > max_p {
                        (i, p)
                    } else {
                        (max_i, max_p)
                    }
                });
        (
            outcome,
            QuantumRegister::basis_state(self.n_qubits, outcome),
        )
    }

    pub fn inner(&self, other: &QuantumRegister) -> Complex64 {
        self.amplitudes
            .iter()
            .zip(other.amplitudes.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let a = Complex64::new(a_re, a_im);
                let b = Complex64::new(b_re, b_im);
                a.conj() * b
            })
            .sum()
    }

    pub fn fidelity(&self, other: &QuantumRegister) -> f64 {
        self.inner(other).norm_sqr()
    }

    pub fn tensor(&self, other: &QuantumRegister) -> QuantumRegister {
        let n_qubits = self.n_qubits + other.n_qubits;
        let amplitudes = self
            .amplitudes
            .iter()
            .flat_map(|&(a_re, a_im)| {
                let a = Complex64::new(a_re, a_im);
                other.amplitudes.iter().map(move |&(b_re, b_im)| {
                    let b = Complex64::new(b_re, b_im);
                    let c = a * b;
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumRegister {
            n_qubits,
            amplitudes,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumGate {
    pub dim: usize,
    pub matrix: Vec<(f64, f64)>,
}

impl QuantumGate {
    pub fn identity(dim: usize) -> Self {
        let matrix = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { (1.0, 0.0) } else { (0.0, 0.0) }))
            .collect();
        Self { dim, matrix }
    }

    pub fn get(&self, i: usize, j: usize) -> Complex64 {
        let idx = i * self.dim + j;
        self.matrix
            .get(idx)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    pub fn set(&mut self, i: usize, j: usize, val: Complex64) {
        let idx = i * self.dim + j;
        self.matrix.get_mut(idx).map(|e| *e = (val.re, val.im));
    }

    pub fn from_2x2(m: [[Complex64; 2]; 2]) -> Self {
        let matrix = vec![
            (m[0][0].re, m[0][0].im),
            (m[0][1].re, m[0][1].im),
            (m[1][0].re, m[1][0].im),
            (m[1][1].re, m[1][1].im),
        ];
        Self { dim: 2, matrix }
    }

    pub fn apply(&self, reg: &QuantumRegister) -> QuantumRegister {
        let amplitudes = (0..self.dim)
            .map(|i| {
                let val: Complex64 = (0..self.dim).map(|j| self.get(i, j) * reg.get(j)).sum();
                (val.re, val.im)
            })
            .collect();
        QuantumRegister {
            n_qubits: reg.n_qubits,
            amplitudes,
        }
    }

    pub fn compose(&self, other: &QuantumGate) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let val: Complex64 = (0..self.dim)
                        .map(|k| self.get(i, k) * other.get(k, j))
                        .sum();
                    (val.re, val.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    pub fn dagger(&self) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let c = self.get(j, i).conj();
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    pub fn is_unitary(&self, tol: f64) -> bool {
        let product = self.dagger().compose(self);
        let id = QuantumGate::identity(self.dim);
        product.frobenius_distance(&id) < tol
    }

    pub fn frobenius_distance(&self, other: &QuantumGate) -> f64 {
        self.matrix
            .iter()
            .zip(other.matrix.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let diff = Complex64::new(a_re - b_re, a_im - b_im);
                diff.norm_sqr()
            })
            .sum::<f64>()
            .sqrt()
    }

    pub fn tensor(&self, other: &QuantumGate) -> QuantumGate {
        let dim = self.dim * other.dim;
        let matrix = (0..self.dim)
            .flat_map(|i1| {
                (0..other.dim).flat_map(move |i2| {
                    (0..self.dim).flat_map(move |j1| {
                        let a = self.get(i1, j1);
                        (0..other.dim).map(move |j2| {
                            let b = other.get(i2, j2);
                            let c = a * b;
                            (c.re, c.im)
                        })
                    })
                })
            })
            .collect();
        QuantumGate { dim, matrix }
    }

    pub fn trace(&self) -> Complex64 {
        (0..self.dim).map(|i| self.get(i, i)).sum()
    }
}

pub fn hadamard() -> QuantumGate {
    let h = inv_sqrt2();
    QuantumGate::from_2x2([[h, h], [h, -h]])
}

pub fn pauli_x() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, ONE], [ONE, ZERO]])
}

pub fn pauli_y() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, -I], [I, ZERO]])
}

pub fn pauli_z() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, -ONE]])
}

pub fn s_gate() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, I]])
}

pub fn t_gate() -> QuantumGate {
    let phase = exp_i(PI / 4.0);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

pub fn rx(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new(0.0, -(theta / 2.0).sin());
    QuantumGate::from_2x2([[c, s], [s, c]])
}

pub fn ry(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new((theta / 2.0).sin(), 0.0);
    QuantumGate::from_2x2([[c, -s], [s, c]])
}

pub fn rz(theta: f64) -> QuantumGate {
    let exp_neg = exp_i(-theta / 2.0);
    let exp_pos = exp_i(theta / 2.0);
    QuantumGate::from_2x2([[exp_neg, ZERO], [ZERO, exp_pos]])
}

pub fn phase_gate(phi: f64) -> QuantumGate {
    let phase = exp_i(phi);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

pub fn cnot() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(2, 2, ZERO);
    gate.set(2, 3, ONE);
    gate.set(3, 2, ONE);
    gate.set(3, 3, ZERO);
    gate
}

pub fn cz() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(3, 3, -ONE);
    gate
}

pub fn swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, ONE);
    gate.set(2, 1, ONE);
    gate.set(2, 2, ZERO);
    gate
}

pub fn iswap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, I);
    gate.set(2, 1, I);
    gate.set(2, 2, ZERO);
    gate
}

pub fn sqrt_swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    let half = Complex64::new(0.5, 0.0);
    let half_i = Complex64::new(0.0, 0.5);
    gate.set(1, 1, half + half_i);
    gate.set(1, 2, half - half_i);
    gate.set(2, 1, half - half_i);
    gate.set(2, 2, half + half_i);
    gate
}

pub fn toffoli() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(6, 6, ZERO);
    gate.set(6, 7, ONE);
    gate.set(7, 6, ONE);
    gate.set(7, 7, ZERO);
    gate
}

pub fn fredkin() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(5, 5, ZERO);
    gate.set(5, 6, ONE);
    gate.set(6, 5, ONE);
    gate.set(6, 6, ZERO);
    gate
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateSetType {
    Clifford_T,
    Rotation_CNOT,
    CliffordOnly,
    Custom,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UniversalityVerdict {
    pub gate_set_type: GateSetType,
    pub is_universal: bool,
    pub generates_clifford: bool,
    pub has_non_clifford: bool,
    pub diagnostic: String,
}

pub fn check_universality(gates: &[&QuantumGate]) -> UniversalityVerdict {
    let h = hadamard();
    let t = t_gate();
    let cn = cnot();
    let s = s_gate();

    let has_hadamard = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&h) < 1e-8);
    let has_t = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&t) < 1e-8);
    let has_cnot = gates
        .iter()
        .any(|g| g.dim == 4 && g.frobenius_distance(&cn) < 1e-8);
    let has_s = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&s) < 1e-8);

    let generates_clifford = has_hadamard && (has_s || has_t) && has_cnot;
    let has_non_clifford = has_t; // T gate is non-Clifford.

    let is_universal = generates_clifford && has_non_clifford;

    let gate_set_type = match (has_hadamard, has_t, has_cnot, has_s) {
        (true, true, true, _) => GateSetType::Clifford_T,
        (true, false, true, true) => GateSetType::CliffordOnly,
        _ => GateSetType::Custom,
    };

    let diagnostic = match is_universal {
        true => format!(
            "UNIVERSAL: Gate set generates SU(2^n) via Solovay-Kitaev. \
             H={}, T={}, CNOT={}.",
            has_hadamard, has_t, has_cnot
        ),
        false => format!(
            "NOT UNIVERSAL: Missing components. H={}, T={}, CNOT={}. \
             Clifford={}, Non-Clifford={}.",
            has_hadamard, has_t, has_cnot, generates_clifford, has_non_clifford
        ),
    };

    UniversalityVerdict {
        gate_set_type,
        is_universal,
        generates_clifford,
        has_non_clifford,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementResult {
    pub outcome: usize,
    pub probability: f64,
    pub post_state: QuantumRegister,
}

pub fn measure_qubit(reg: &QuantumRegister, target: usize) -> (f64, f64) {
    let dim = reg.dimension();
    let mask = 1 << (reg.n_qubits - 1 - target);

    let (prob0, prob1) = (0..dim).fold((0.0, 0.0), |(p0, p1), i| {
        let amp_sq = reg.get(i).norm_sqr();
        match (i & mask) == 0 {
            true => (p0 + amp_sq, p1),
            false => (p0, p1 + amp_sq),
        }
    });

    (prob0, prob1)
}

pub fn projector_zero(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) == 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

pub fn projector_one(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) != 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntanglementWitness {
    pub concurrence: f64,
    pub is_entangled: bool,
    pub schmidt_coeffs: Vec<f64>,
    pub entanglement_entropy: f64,
}

pub fn concurrence_pure_2qubit(reg: &QuantumRegister) -> f64 {
    (reg.n_qubits != 2).then_some(0.0).unwrap_or_else(|| {
        let a00 = reg.get(0);
        let a01 = reg.get(1);
        let a10 = reg.get(2);
        let a11 = reg.get(3);
        2.0 * (a00 * a11 - a01 * a10).norm()
    })
}

pub fn schmidt_decomposition(reg: &QuantumRegister, n_a: usize) -> Vec<f64> {
    let n_b = reg.n_qubits - n_a;
    let dim_a = 1 << n_a;
    let dim_b = 1 << n_b;

    let c_dag_c: Vec<Complex64> = (0..dim_b)
        .flat_map(|j1| {
            (0..dim_b).map(move |j2| {
                (0..dim_a)
                    .map(|i| {
                        let c1 = reg.get(i * dim_b + j1);
                        let c2 = reg.get(i * dim_b + j2);
                        c1.conj() * c2
                    })
                    .sum::<Complex64>()
            })
        })
        .collect();

    match dim_b {
        1 => vec![c_dag_c.first().map(|c| c.re.sqrt()).unwrap_or(0.0)],
        2 => {
            let a = c_dag_c[0].re;
            let b = c_dag_c[1];
            let c = c_dag_c[2];
            let d = c_dag_c[3].re;
            let trace = a + d;
            let det = a * d - (b * c).re;
            let disc = (trace * trace - 4.0 * det).max(0.0).sqrt();
            let l1 = ((trace + disc) / 2.0).max(0.0).sqrt();
            let l2 = ((trace - disc) / 2.0).max(0.0).sqrt();
            vec![l1, l2].into_iter().filter(|&x| x > 1e-12).collect()
        }
        _ => {
            (0..dim_b)
                .map(|i| c_dag_c[i * dim_b + i].re.max(0.0).sqrt())
                .filter(|&x| x > 1e-12)
                .collect()
        }
    }
}

pub fn entanglement_witness_2qubit(reg: &QuantumRegister) -> EntanglementWitness {
    let concurrence = concurrence_pure_2qubit(reg);
    let schmidt_coeffs = schmidt_decomposition(reg, 1);

    let entanglement_entropy = schmidt_coeffs
        .iter()
        .map(|&s| {
            let p = s * s;
            match p > 1e-12 {
                true => -p * p.ln(),
                false => 0.0,
            }
        })
        .sum();

    EntanglementWitness {
        concurrence,
        is_entangled: concurrence > 1e-10,
        schmidt_coeffs,
        entanglement_entropy,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoCloningVerdict {
    pub cloning_fidelity: f64,
    pub perfect_cloning: bool,
    pub diagnostic: String,
}

pub fn test_cloning(u: &QuantumGate, input: &QubitState) -> NoCloningVerdict {
    let psi_reg = QuantumRegister {
        n_qubits: 1,
        amplitudes: vec![input.alpha, input.beta],
    };
    let zero_reg = QuantumRegister::zero_state(1);
    let input_reg = psi_reg.tensor(&zero_reg);

    let output = u.apply(&input_reg);

    let target = psi_reg.tensor(&psi_reg);

    let cloning_fidelity = output.fidelity(&target);
    let perfect_cloning = cloning_fidelity > 1.0 - 1e-10;

    let diagnostic = match perfect_cloning {
        true => "WARNING: Apparent perfect cloning detected — verify unitarity.".into(),
        false => format!(
            "NO-CLONING CONFIRMED: Cloning fidelity = {:.6} < 1. \
             The no-cloning theorem holds as expected.",
            cloning_fidelity
        ),
    };

    NoCloningVerdict {
        cloning_fidelity,
        perfect_cloning,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCircuit {
    pub n_qubits: usize,
    pub gates: Vec<CircuitGate>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CircuitGate {
    pub gate: QuantumGate,
    pub targets: Vec<usize>,
}

impl QuantumCircuit {
    pub fn new(n_qubits: usize) -> Self {
        Self {
            n_qubits,
            gates: Vec::new(),
        }
    }

    pub fn add_single(&mut self, gate: QuantumGate, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![target],
        });
    }

    pub fn add_two(&mut self, gate: QuantumGate, control: usize, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![control, target],
        });
    }

    pub fn depth(&self) -> usize {
        self.gates.len()
    }

    pub fn gate_count(&self) -> usize {
        self.gates.len()
    }

    pub fn to_unitary(&self) -> QuantumGate {
        let dim = 1 << self.n_qubits;
        self.gates
            .iter()
            .fold(QuantumGate::identity(dim), |acc, cg| {
                let full_gate = self.embed_gate(&cg.gate, &cg.targets);
                full_gate.compose(&acc)
            })
    }

    pub fn execute(&self, initial: &QuantumRegister) -> QuantumRegister {
        self.gates.iter().fold(initial.clone(), |state, cg| {
            let full_gate = self.embed_gate(&cg.gate, &cg.targets);
            full_gate.apply(&state)
        })
    }

    fn embed_gate(&self, gate: &QuantumGate, targets: &[usize]) -> QuantumGate {
        let dim = 1 << self.n_qubits;

        match targets.len() {
            1 => {
                let t = targets[0];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let other_bits_match = (i ^ j) & !(1 << (self.n_qubits - 1 - t)) == 0;
                            match other_bits_match {
                                true => {
                                    let c = gate.get(t_bit_i, t_bit_j);
                                    (c.re, c.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            2 => {
                let c = targets[0];
                let t = targets[1];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let c_bit_i = (i >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let c_bit_j = (j >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let gate_i = c_bit_i * 2 + t_bit_i;
                            let gate_j = c_bit_j * 2 + t_bit_j;
                            let mask =
                                (1 << (self.n_qubits - 1 - c)) | (1 << (self.n_qubits - 1 - t));
                            let other_bits_match = (i ^ j) & !mask == 0;
                            match other_bits_match {
                                true => {
                                    let elem = gate.get(gate_i, gate_j);
                                    (elem.re, elem.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            _ => QuantumGate::identity(dim),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumChannel {
    pub dim: usize,
    pub kraus_ops: Vec<QuantumGate>,
}

impl QuantumChannel {
    pub fn is_trace_preserving(&self, tol: f64) -> bool {
        let sum = self
            .kraus_ops
            .iter()
            .fold(QuantumGate::identity(self.dim), |acc, e| {
                let e_dag_e = e.dagger().compose(e);
                let matrix = acc
                    .matrix
                    .iter()
                    .zip(e_dag_e.matrix.iter())
                    .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re - 1.0, a_im + b_im)) // subtract identity contribution later
                    .collect();
                QuantumGate {
                    dim: self.dim,
                    matrix,
                }
            });

        let n = self.kraus_ops.len();
        let correction = (n - 1) as f64;
        let sum_corrected_norm: f64 = sum
            .matrix
            .iter()
            .enumerate()
            .map(|(idx, &(re, im))| {
                let i = idx / self.dim;
                let j = idx % self.dim;
                let diag_correction = (i == j).then_some(correction).unwrap_or(0.0);
                let re_c = re + diag_correction;
                re_c * re_c + im * im
            })
            .sum::<f64>()
            .sqrt();

        sum_corrected_norm < tol
    }
}

pub fn depolarizing_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p_3 = (p / 3.0).sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e2 = {
        let mut g = pauli_y();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e3 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1, e2, e3],
    }
}

pub fn bit_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

pub fn phase_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

pub fn amplitude_damping_channel(gamma: f64) -> QuantumChannel {
    let sqrt_1_g = (1.0 - gamma).sqrt();
    let sqrt_g = gamma.sqrt();

    let e0 = QuantumGate::from_2x2([[ONE, ZERO], [ZERO, Complex64::new(sqrt_1_g, 0.0)]]);

    let e1 = QuantumGate::from_2x2([[ZERO, Complex64::new(sqrt_g, 0.0)], [ZERO, ZERO]]);

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BQPInstance {
    pub size: usize,
    pub n_qubits: usize,
    pub circuit_depth: usize,
    pub yes_probability: f64,
    pub no_probability: f64,
    pub satisfies_bqp_promise: bool,
}

pub fn check_bqp_promise(yes_prob: f64, no_prob: f64) -> bool {
    yes_prob >= 2.0 / 3.0 && no_prob <= 1.0 / 3.0
}

pub fn simulate_bqp_acceptance(circuit: &QuantumCircuit, accept_states: &[usize]) -> f64 {
    let initial = QuantumRegister::zero_state(circuit.n_qubits);
    let final_state = circuit.execute(&initial);
    accept_states.iter().map(|&i| final_state.prob(i)).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qubit_zero_state() {
        let q = QubitState::zero();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 1.0).abs() < 1e-10);
        assert!(q.prob_one().abs() < 1e-10);
    }

    #[test]
    fn test_qubit_one_state() {
        let q = QubitState::one();
        assert!(q.is_normalized(1e-10));
        assert!(q.prob_zero().abs() < 1e-10);
        assert!((q.prob_one() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_plus_state() {
        let q = QubitState::plus();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 0.5).abs() < 1e-10);
        assert!((q.prob_one() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_same_state() {
        let q = QubitState::plus();
        assert!((q.fidelity(&q) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_orthogonal() {
        let q0 = QubitState::zero();
        let q1 = QubitState::one();
        assert!(q0.fidelity(&q1).abs() < 1e-10);
    }

    #[test]
    fn test_hadamard_squared_is_identity() {
        let h = hadamard();
        let h2 = h.compose(&h);
        let id = QuantumGate::identity(2);
        assert!(h2.frobenius_distance(&id) < 1e-10, "H^2 must equal I");
    }

    #[test]
    fn test_hadamard_is_unitary() {
        let h = hadamard();
        assert!(h.is_unitary(1e-10), "Hadamard must be unitary");
    }

    #[test]
    fn test_pauli_x_squared_is_identity() {
        let x = pauli_x();
        let x2 = x.compose(&x);
        let id = QuantumGate::identity(2);
        assert!(x2.frobenius_distance(&id) < 1e-10, "X^2 must equal I");
    }

    #[test]
    fn test_pauli_y_squared_is_identity() {
        let y = pauli_y();
        let y2 = y.compose(&y);
        let id = QuantumGate::identity(2);
        assert!(y2.frobenius_distance(&id) < 1e-10, "Y^2 must equal I");
    }

    #[test]
    fn test_pauli_z_squared_is_identity() {
        let z = pauli_z();
        let z2 = z.compose(&z);
        let id = QuantumGate::identity(2);
        assert!(z2.frobenius_distance(&id) < 1e-10, "Z^2 must equal I");
    }

    #[test]
    fn test_s_gate_squared_is_z() {
        let s = s_gate();
        let s2 = s.compose(&s);
        let z = pauli_z();
        assert!(s2.frobenius_distance(&z) < 1e-10, "S^2 must equal Z");
    }

    #[test]
    fn test_t_gate_is_unitary() {
        let t = t_gate();
        assert!(t.is_unitary(1e-10), "T gate must be unitary");
    }

    #[test]
    fn test_cnot_is_unitary() {
        let cn = cnot();
        assert!(cn.is_unitary(1e-10), "CNOT must be unitary");
    }

    #[test]
    fn test_cnot_entangles() {
        let mut circuit = QuantumCircuit::new(2);
        circuit.add_single(hadamard(), 0);
        circuit.add_two(cnot(), 0, 1);

        let initial = QuantumRegister::zero_state(2);
        let final_state = circuit.execute(&initial);

        let witness = entanglement_witness_2qubit(&final_state);
        assert!(witness.is_entangled, "Bell state must be entangled");
        assert!(
            (witness.concurrence - 1.0).abs() < 1e-8,
            "Bell state has maximal concurrence"
        );
    }

    #[test]
    fn test_toffoli_is_unitary() {
        let tof = toffoli();
        assert!(tof.is_unitary(1e-10), "Toffoli must be unitary");
    }

    #[test]
    fn test_swap_is_unitary() {
        let sw = swap();
        assert!(sw.is_unitary(1e-10), "SWAP must be unitary");
    }

    #[test]
    fn test_swap_squared_is_identity() {
        let sw = swap();
        let sw2 = sw.compose(&sw);
        let id = QuantumGate::identity(4);
        assert!(sw2.frobenius_distance(&id) < 1e-10, "SWAP^2 must equal I");
    }

    #[test]
    fn test_born_rule_zero_state() {
        let reg = QuantumRegister::zero_state(1);
        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 1.0).abs() < 1e-10);
        assert!(p1.abs() < 1e-10);
    }

    #[test]
    fn test_born_rule_hadamard_state() {
        let mut reg = QuantumRegister::zero_state(1);
        let h = hadamard();
        reg = QuantumGate::identity(2).apply(&reg);
        let h_full =
            QuantumGate::from_2x2([[inv_sqrt2(), inv_sqrt2()], [inv_sqrt2(), -inv_sqrt2()]]);
        reg = h_full.apply(&reg);

        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_probabilities_sum_to_one() {
        let reg = QuantumRegister::basis_state(3, 5);
        let probs = reg.probabilities();
        let sum: f64 = probs.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_separable_state_has_zero_concurrence() {
        let reg = QuantumRegister::zero_state(2);
        let conc = concurrence_pure_2qubit(&reg);
        assert!(conc.abs() < 1e-10, "Separable state must have C=0");
    }

    #[test]
    fn test_bell_state_has_maximal_concurrence() {
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let conc = concurrence_pure_2qubit(&reg);
        assert!(
            (conc - 1.0).abs() < 1e-8,
            "Bell state must have C=1, got {}",
            conc
        );
    }

    #[test]
    fn test_schmidt_decomposition_separable() {
        let reg = QuantumRegister::zero_state(2);
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 1);
        assert!((coeffs[0] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_schmidt_decomposition_bell_state() {
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 2);
        coeffs.iter().for_each(|&c| {
            assert!((c - FRAC_1_SQRT_2).abs() < 1e-8);
        });
    }

    #[test]
    fn test_clifford_t_is_universal() {
        let h = hadamard();
        let t = t_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &t, &cn]);
        assert!(verdict.is_universal, "H, T, CNOT must be universal");
        assert_eq!(verdict.gate_set_type, GateSetType::Clifford_T);
    }

    #[test]
    fn test_clifford_only_not_universal() {
        let h = hadamard();
        let s = s_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &s, &cn]);
        assert!(!verdict.is_universal, "H, S, CNOT is not universal");
        assert!(verdict.generates_clifford);
        assert!(!verdict.has_non_clifford);
    }

    #[test]
    fn test_no_cloning_theorem() {
        let cn = cnot();
        let plus = QubitState::plus();
        let verdict = test_cloning(&cn, &plus);
        assert!(
            !verdict.perfect_cloning,
            "No-cloning theorem must hold: perfect cloning should be impossible"
        );
        assert!(
            verdict.cloning_fidelity < 1.0 - 1e-8,
            "Cloning fidelity must be < 1"
        );
    }

    #[test]
    fn test_cnot_clones_computational_basis() {
        let cn = cnot();
        let zero = QubitState::zero();
        let verdict = test_cloning(&cn, &zero);
        assert!(
            verdict.cloning_fidelity > 0.99,
            "CNOT clones |0> state (edge case)"
        );
    }

    #[test]
    fn test_circuit_identity_preserves_state() {
        let circuit = QuantumCircuit::new(2);
        let initial = QuantumRegister::basis_state(2, 2);
        let final_state = circuit.execute(&initial);
        assert!((final_state.fidelity(&initial) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_hadamard_creates_superposition() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);

        let initial = QuantumRegister::zero_state(1);
        let final_state = circuit.execute(&initial);

        let (p0, p1) = measure_qubit(&final_state, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_to_unitary() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);
        circuit.add_single(pauli_z(), 0);
        circuit.add_single(hadamard(), 0);

        let u = circuit.to_unitary();
        let x = pauli_x();
        assert!(u.frobenius_distance(&x) < 1e-8, "H Z H must equal X");
    }

    #[test]
    fn test_depolarizing_channel_valid() {
        let channel = depolarizing_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 4);
        channel.kraus_ops.iter().for_each(|e| {
            assert_eq!(e.dim, 2);
        });
    }

    #[test]
    fn test_bit_flip_channel_valid() {
        let channel = bit_flip_channel(0.2);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_phase_flip_channel_valid() {
        let channel = phase_flip_channel(0.3);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_amplitude_damping_channel_valid() {
        let channel = amplitude_damping_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_rx_is_unitary() {
        let rx_pi = rx(PI);
        assert!(rx_pi.is_unitary(1e-10), "Rx(pi) must be unitary");
    }

    #[test]
    fn test_ry_is_unitary() {
        let ry_pi = ry(PI);
        assert!(ry_pi.is_unitary(1e-10), "Ry(pi) must be unitary");
    }

    #[test]
    fn test_rz_is_unitary() {
        let rz_pi = rz(PI);
        assert!(rz_pi.is_unitary(1e-10), "Rz(pi) must be unitary");
    }

    #[test]
    fn test_rx_pi_is_iX() {
        let rx_pi = rx(PI);
        let x = pauli_x();
        let trace = rx_pi.dagger().compose(&x).trace();
        let fidelity = (trace.norm() / 2.0).powi(2);
        assert!(fidelity > 0.99, "Rx(pi) ~ -iX");
    }

    #[test]
    fn test_bqp_promise_gap() {
        assert!(check_bqp_promise(0.67, 0.33));
        assert!(check_bqp_promise(1.0, 0.0));
        assert!(!check_bqp_promise(0.5, 0.5));
    }

    #[test]
    fn test_register_tensor_product() {
        let reg0 = QuantumRegister::zero_state(1);
        let reg1 = QuantumRegister::basis_state(1, 1);
        let tensor = reg0.tensor(&reg1);
        assert_eq!(tensor.n_qubits, 2);
        assert!((tensor.get(1).norm_sqr() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_gate_tensor_product() {
        let h = hadamard();
        let x = pauli_x();
        let hx = h.tensor(&x);
        assert_eq!(hx.dim, 4);
        assert!(hx.is_unitary(1e-10), "H tensor X must be unitary");
    }

    #[test]
    fn test_quantum_register_inner_product() {
        let reg1 = QuantumRegister::zero_state(2);
        let reg2 = QuantumRegister::basis_state(2, 0);
        let inner = reg1.inner(&reg2);
        assert!((inner.re - 1.0).abs() < 1e-10);
        assert!(inner.im.abs() < 1e-10);
    }

    #[test]
    fn test_gate_trace() {
        let id = QuantumGate::identity(4);
        let tr = id.trace();
        assert!((tr.re - 4.0).abs() < 1e-10);
        assert!(tr.im.abs() < 1e-10);
    }

    #[test]
    fn test_iswap_is_unitary() {
        let isw = iswap();
        assert!(isw.is_unitary(1e-10), "iSWAP must be unitary");
    }

    #[test]
    fn test_sqrt_swap_is_unitary() {
        let ssw = sqrt_swap();
        assert!(ssw.is_unitary(1e-10), "sqrt(SWAP) must be unitary");
    }

    #[test]
    fn test_sqrt_swap_squared_is_swap() {
        let ssw = sqrt_swap();
        let ssw2 = ssw.compose(&ssw);
        let sw = swap();
        assert!(
            ssw2.frobenius_distance(&sw) < 1e-8,
            "sqrt(SWAP)^2 must equal SWAP"
        );
    }

    #[test]
    fn test_fredkin_is_unitary() {
        let fred = fredkin();
        assert!(fred.is_unitary(1e-10), "Fredkin must be unitary");
    }

    #[test]
    fn test_cz_is_unitary() {
        let cz_gate = cz();
        assert!(cz_gate.is_unitary(1e-10), "CZ must be unitary");
    }

    #[test]
    fn test_phase_gate_is_unitary() {
        let p = phase_gate(PI / 3.0);
        assert!(p.is_unitary(1e-10), "Phase gate must be unitary");
    }

    #[test]
    fn test_projectors_sum_to_identity() {
        let p0 = projector_zero(2, 0);
        let p1 = projector_one(2, 0);
        let sum = {
            let matrix = p0
                .matrix
                .iter()
                .zip(p1.matrix.iter())
                .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re, a_im + b_im))
                .collect();
            QuantumGate { dim: 4, matrix }
        };
        let id = QuantumGate::identity(4);
        assert!(sum.frobenius_distance(&id) < 1e-10, "P_0 + P_1 = I");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_circuits.rs
