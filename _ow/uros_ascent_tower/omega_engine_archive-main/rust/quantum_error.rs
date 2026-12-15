// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l074__quantum_error.rs bytes=11561 sha256=bd27db5177f5156710740e4269b9aaeedac1c1d4ae831aee2bf33f9e1ce39643
//! # L074 — Quantum Error Correction
//! status: Coal
//! Protecting quantum information from decoherence.
//! CSS codes, stabilizer formalism, surface codes (toric code).
//! The Tower uses error correction as a model for Coal→Diamond repair.
//! Tower: down → l058 (QM), l044 (tensor products = encoded states)

/// Stabilizer code: defined by commuting Pauli group elements.
#[derive(Debug, Clone)]
pub struct StabilizerCode {
    pub n: usize, // physical qubits
    pub k: usize, // logical qubits
    pub d: usize, // code distance
}

impl StabilizerCode {
    pub fn rate(&self) -> f64 {
        self.k as f64 / self.n as f64
    }
    /// [[n,k,d]] code: n physical, k logical, d distance (detects d-1 errors, corrects ⌊(d-1)/2⌋).
    pub fn correctable_errors(&self) -> usize {
        (self.d - 1) / 2
    }
    /// Quantum Hamming bound (sphere packing): Σ_{j=0}^{t} C(n,j)·3^j ≤ 2^{n-k}.
    pub fn hamming_bound_satisfied(&self) -> bool {
        let t = self.correctable_errors();
        let bound: u64 = (0..=t)
            .map(|j| {
                let c: u64 = (0..j as u64).fold(1, |acc, i| acc * (self.n as u64 - i) / (i + 1));
                c * 3u64.pow(j as u32)
            })
            .sum();
        bound <= 2u64.pow((self.n - self.k) as u32)
    }
}

/// Toric code (surface code): [[2L²-2L+2, 2, L]] on L×L torus. Excellent for near-term QC.
pub fn toric_code(l: usize) -> StabilizerCode {
    StabilizerCode {
        n: 2 * l * l,
        k: 2,
        d: l,
    }
}

/// Threshold theorem: below error rate p_th ≈ 1%, fault-tolerant computation is possible.
pub fn below_threshold(physical_error_rate: f64) -> bool {
    physical_error_rate < 0.01
}

// ═══════════════════════════════════════════════════════════════════
// Phase-Flip Code [[3,1,1]]
// ═══════════════════════════════════════════════════════════════════
//
// The 3-qubit phase-flip code encodes 1 logical qubit into 3 physical qubits.
// It protects against Z (phase-flip) errors.
//
// Encoding:
//   |0⟩_L = |+++⟩
//   |1⟩_L = |---⟩
// where |±⟩ = (|0⟩ ± |1⟩) / √2
//
// Stabilizers: X₁X₂, X₂X₃
//
// A Z error on qubit i flips the sign in the |±⟩ basis:
//   Z|+⟩ = |-⟩, Z|-⟩ = |+⟩
//
// Syndrome measurement detects which qubit had the error.

/// Phase-flip error on qubit i (Z_i in computational basis).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseFlipError {
    pub qubit: usize, // 0, 1, or 2 for [[3,1,1]] code
}

/// Syndrome measurement result for phase-flip code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseSyndrome {
    pub s1: bool, // X₁X₂ measurement (true = -1 eigenvalue)
    pub s2: bool, // X₂X₃ measurement (true = -1 eigenvalue)
}

impl PhaseSyndrome {
    /// Diagnose which qubit had the phase-flip error from syndrome.
    ///
    /// Syndrome table:
    ///   s1=0, s2=0 → no error
    ///   s1=1, s2=0 → error on qubit 0
    ///   s1=1, s2=1 → error on qubit 1
    ///   s1=0, s2=1 → error on qubit 2
    pub fn diagnose(&self) -> Option<usize> {
        match (self.s1, self.s2) {
            (false, false) => None,   // No error
            (true, false) => Some(0), // Z₀ error
            (true, true) => Some(1),  // Z₁ error
            (false, true) => Some(2), // Z₂ error
        }
    }
}

/// The [[3,1,1]] phase-flip code.
#[derive(Debug)]
pub struct PhaseFlipCode {
    /// State in |±⟩ basis: true = |+⟩, false = |-⟩
    pub qubits: [bool; 3],
}

impl PhaseFlipCode {
    /// Encode logical |0⟩ = |+++⟩
    pub fn encode_zero() -> Self {
        Self {
            qubits: [true, true, true],
        }
    }

    /// Encode logical |1⟩ = |---⟩
    pub fn encode_one() -> Self {
        Self {
            qubits: [false, false, false],
        }
    }

    /// Apply a phase-flip (Z) error on qubit i.
    /// In |±⟩ basis, Z flips |+⟩ ↔ |-⟩.
    pub fn apply_z_error(&mut self, qubit: usize) {
        if qubit < 3 {
            self.qubits[qubit] = !self.qubits[qubit];
        }
    }

    /// Measure the syndrome (stabilizers X₁X₂ and X₂X₃).
    ///
    /// In |±⟩ basis:
    /// - X₁X₂ gives -1 iff qubits 0 and 1 differ (one +, one -)
    /// - X₂X₃ gives -1 iff qubits 1 and 2 differ
    pub fn measure_syndrome(&self) -> PhaseSyndrome {
        PhaseSyndrome {
            s1: self.qubits[0] != self.qubits[1],
            s2: self.qubits[1] != self.qubits[2],
        }
    }

    /// Apply correction based on syndrome.
    pub fn correct(&mut self, syndrome: &PhaseSyndrome) {
        if let Some(qubit) = syndrome.diagnose() {
            self.apply_z_error(qubit); // Z² = I, so applying Z corrects Z
        }
    }

    /// Decode: measure in computational basis.
    /// Majority vote of the three qubits in |±⟩ basis.
    pub fn decode(&self) -> bool {
        // Count number of |+⟩ (true) qubits
        let plus_count = self.qubits.iter().filter(|&&b| b).count();
        // Majority: 2 or more |+⟩ → logical |0⟩, else logical |1⟩
        plus_count >= 2
    }
}

/// Verify the parity constraint: syndrome s1 XOR s2 encodes error location.
pub fn verify_parity_syndrome_constraint(error_qubit: Option<usize>) -> bool {
    let mut code = PhaseFlipCode::encode_zero();

    if let Some(q) = error_qubit {
        code.apply_z_error(q);
    }

    let syndrome = code.measure_syndrome();
    let diagnosed = syndrome.diagnose();

    diagnosed == error_qubit
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_toric_code() {
        let tc = toric_code(5);
        assert_eq!(tc.d, 5);
        assert_eq!(tc.k, 2);
        assert_eq!(tc.correctable_errors(), 2);
    }

    // ═══ Test 36: [[3,1,1]] Phase-Flip Code ═══

    #[test]
    fn test_encode_logical_zero() {
        let code = PhaseFlipCode::encode_zero();
        // |0⟩_L = |+++⟩
        assert_eq!(code.qubits, [true, true, true]);
        assert!(
            code.decode(),
            "Logical |0⟩ should decode to 0 (true = |+⟩ majority)"
        );
    }

    #[test]
    fn test_encode_logical_one() {
        let code = PhaseFlipCode::encode_one();
        // |1⟩_L = |---⟩
        assert_eq!(code.qubits, [false, false, false]);
        assert!(
            !code.decode(),
            "Logical |1⟩ should decode to 1 (false = |-⟩ majority)"
        );
    }

    #[test]
    fn test_no_error_syndrome() {
        let code = PhaseFlipCode::encode_zero();
        let syndrome = code.measure_syndrome();

        // No error: all qubits same, so stabilizers give +1
        assert_eq!(syndrome.s1, false);
        assert_eq!(syndrome.s2, false);
        assert_eq!(syndrome.diagnose(), None);
    }

    #[test]
    fn test_z2_error_syndrome_diagnosis() {
        // Test the specific case from the problem: Z_2 error
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(1); // Error on qubit 1 (middle)

        let syndrome = code.measure_syndrome();

        // Z₁ error: flips qubit 1, so:
        // - X₁X₂ measures -1 (qubits 0,1 differ): s1 = true
        // - X₂X₃ measures -1 (qubits 1,2 differ): s2 = true
        assert!(syndrome.s1, "Z₁ error: X₁X₂ should give -1");
        assert!(syndrome.s2, "Z₁ error: X₂X₃ should give -1");

        // Diagnosis should identify qubit 1
        assert_eq!(
            syndrome.diagnose(),
            Some(1),
            "Z₁ error syndrome (1,1) should diagnose qubit 1"
        );
    }

    #[test]
    fn test_z0_error_syndrome() {
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(0); // Error on qubit 0

        let syndrome = code.measure_syndrome();

        // Z₀ error: flips qubit 0
        // - X₁X₂ measures -1 (qubits 0,1 differ): s1 = true
        // - X₂X₃ measures +1 (qubits 1,2 same): s2 = false
        assert!(syndrome.s1);
        assert!(!syndrome.s2);
        assert_eq!(syndrome.diagnose(), Some(0));
    }

    #[test]
    fn test_z2_qubit_error_syndrome() {
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(2); // Error on qubit 2

        let syndrome = code.measure_syndrome();

        // Z₂ error: flips qubit 2
        // - X₁X₂ measures +1 (qubits 0,1 same): s1 = false
        // - X₂X₃ measures -1 (qubits 1,2 differ): s2 = true
        assert!(!syndrome.s1);
        assert!(syndrome.s2);
        assert_eq!(syndrome.diagnose(), Some(2));
    }

    #[test]
    fn test_error_correction_recovers_logical() {
        // Apply Z error, measure syndrome, correct, verify recovery
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(error_qubit) => {
                        let mut code = PhaseFlipCode::encode_zero();
                        code.apply_z_error(error_qubit);

                        // Before correction: decoding may be wrong
                        let syndrome = code.measure_syndrome();

                        // Apply correction
                        code.correct(&syndrome);

                        // After correction: should decode correctly
                        assert!(
                            code.decode(),
                            "After correcting Z_{} error, should decode to |0⟩",
                            error_qubit
                        );

                        // Syndrome should now be trivial
                        let syndrome_after = code.measure_syndrome();
                        assert_eq!(
                            syndrome_after.diagnose(),
                            None,
                            "After correction, syndrome should indicate no error"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_parity_syndrome_constraint() {
        // Verify the parity constraint works for all single-qubit errors
        assert!(verify_parity_syndrome_constraint(None), "No error case");
        assert!(verify_parity_syndrome_constraint(Some(0)), "Z₀ error");
        assert!(verify_parity_syndrome_constraint(Some(1)), "Z₁ error");
        assert!(verify_parity_syndrome_constraint(Some(2)), "Z₂ error");
    }

    #[test]
    fn test_code_parameters() {
        // [[3,1,1]] code: n=3 physical, k=1 logical, d=1 distance
        // (Can detect 0 errors, not actually protect against anything by itself,
        // but combined with bit-flip code gives Shor's [[9,1,3]] code)
        let code = StabilizerCode { n: 3, k: 1, d: 1 };
        assert_eq!(code.n, 3);
        assert_eq!(code.k, 1);
        assert_eq!(code.correctable_errors(), 0); // d=1 means can correct 0 errors

        // This is a repetition code in the |±⟩ basis
        assert!((code.rate() - 1.0 / 3.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l074__quantum_error.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_error.rs bytes=7175 sha256=1ed3b144ecfdb6adab0ae828e7e4613c8351689f4c7da901efb630a4f66b23da

#[derive(Debug, Clone)]
pub struct StabilizerCode {
    pub n: usize, // physical qubits
    pub k: usize, // logical qubits
    pub d: usize, // code distance
}

impl StabilizerCode {
    pub fn rate(&self) -> f64 {
        self.k as f64 / self.n as f64
    }
    pub fn correctable_errors(&self) -> usize {
        (self.d - 1) / 2
    }
    pub fn hamming_bound_satisfied(&self) -> bool {
        let t = self.correctable_errors();
        let bound: u64 = (0..=t)
            .map(|j| {
                let c: u64 = (0..j as u64).fold(1, |acc, i| acc * (self.n as u64 - i) / (i + 1));
                c * 3u64.pow(j as u32)
            })
            .sum();
        bound <= 2u64.pow((self.n - self.k) as u32)
    }
}

pub fn toric_code(l: usize) -> StabilizerCode {
    StabilizerCode {
        n: 2 * l * l,
        k: 2,
        d: l,
    }
}

pub fn below_threshold(physical_error_rate: f64) -> bool {
    physical_error_rate < 0.01
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseFlipError {
    pub qubit: usize, // 0, 1, or 2 for [[3,1,1]] code
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhaseSyndrome {
    pub s1: bool, // X₁X₂ measurement (true = -1 eigenvalue)
    pub s2: bool, // X₂X₃ measurement (true = -1 eigenvalue)
}

impl PhaseSyndrome {
    pub fn diagnose(&self) -> Option<usize> {
        match (self.s1, self.s2) {
            (false, false) => None,   // No error
            (true, false) => Some(0), // Z₀ error
            (true, true) => Some(1),  // Z₁ error
            (false, true) => Some(2), // Z₂ error
        }
    }
}

#[derive(Debug)]
pub struct PhaseFlipCode {
    pub qubits: [bool; 3],
}

impl PhaseFlipCode {
    pub fn encode_zero() -> Self {
        Self {
            qubits: [true, true, true],
        }
    }

    pub fn encode_one() -> Self {
        Self {
            qubits: [false, false, false],
        }
    }

    pub fn apply_z_error(&mut self, qubit: usize) {
        if qubit < 3 {
            self.qubits[qubit] = !self.qubits[qubit];
        }
    }

    pub fn measure_syndrome(&self) -> PhaseSyndrome {
        PhaseSyndrome {
            s1: self.qubits[0] != self.qubits[1],
            s2: self.qubits[1] != self.qubits[2],
        }
    }

    pub fn correct(&mut self, syndrome: &PhaseSyndrome) {
        if let Some(qubit) = syndrome.diagnose() {
            self.apply_z_error(qubit); // Z² = I, so applying Z corrects Z
        }
    }

    pub fn decode(&self) -> bool {
        let plus_count = self.qubits.iter().filter(|&&b| b).count();
        plus_count >= 2
    }
}

pub fn verify_parity_syndrome_constraint(error_qubit: Option<usize>) -> bool {
    let mut code = PhaseFlipCode::encode_zero();

    if let Some(q) = error_qubit {
        code.apply_z_error(q);
    }

    let syndrome = code.measure_syndrome();
    let diagnosed = syndrome.diagnose();

    diagnosed == error_qubit
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_toric_code() {
        let tc = toric_code(5);
        assert_eq!(tc.d, 5);
        assert_eq!(tc.k, 2);
        assert_eq!(tc.correctable_errors(), 2);
    }

    #[test]
    fn test_encode_logical_zero() {
        let code = PhaseFlipCode::encode_zero();
        assert_eq!(code.qubits, [true, true, true]);
        assert!(
            code.decode(),
            "Logical |0⟩ should decode to 0 (true = |+⟩ majority)"
        );
    }

    #[test]
    fn test_encode_logical_one() {
        let code = PhaseFlipCode::encode_one();
        assert_eq!(code.qubits, [false, false, false]);
        assert!(
            !code.decode(),
            "Logical |1⟩ should decode to 1 (false = |-⟩ majority)"
        );
    }

    #[test]
    fn test_no_error_syndrome() {
        let code = PhaseFlipCode::encode_zero();
        let syndrome = code.measure_syndrome();

        assert_eq!(syndrome.s1, false);
        assert_eq!(syndrome.s2, false);
        assert_eq!(syndrome.diagnose(), None);
    }

    #[test]
    fn test_z2_error_syndrome_diagnosis() {
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(1); // Error on qubit 1 (middle)

        let syndrome = code.measure_syndrome();

        assert!(syndrome.s1, "Z₁ error: X₁X₂ should give -1");
        assert!(syndrome.s2, "Z₁ error: X₂X₃ should give -1");

        assert_eq!(
            syndrome.diagnose(),
            Some(1),
            "Z₁ error syndrome (1,1) should diagnose qubit 1"
        );
    }

    #[test]
    fn test_z0_error_syndrome() {
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(0); // Error on qubit 0

        let syndrome = code.measure_syndrome();

        assert!(syndrome.s1);
        assert!(!syndrome.s2);
        assert_eq!(syndrome.diagnose(), Some(0));
    }

    #[test]
    fn test_z2_qubit_error_syndrome() {
        let mut code = PhaseFlipCode::encode_zero();
        code.apply_z_error(2); // Error on qubit 2

        let syndrome = code.measure_syndrome();

        assert!(!syndrome.s1);
        assert!(syndrome.s2);
        assert_eq!(syndrome.diagnose(), Some(2));
    }

    #[test]
    fn test_error_correction_recovers_logical() {
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(error_qubit) => {
                        let mut code = PhaseFlipCode::encode_zero();
                        code.apply_z_error(error_qubit);

                        let syndrome = code.measure_syndrome();

                        code.correct(&syndrome);

                        assert!(
                            code.decode(),
                            "After correcting Z_{} error, should decode to |0⟩",
                            error_qubit
                        );

                        let syndrome_after = code.measure_syndrome();
                        assert_eq!(
                            syndrome_after.diagnose(),
                            None,
                            "After correction, syndrome should indicate no error"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_parity_syndrome_constraint() {
        assert!(verify_parity_syndrome_constraint(None), "No error case");
        assert!(verify_parity_syndrome_constraint(Some(0)), "Z₀ error");
        assert!(verify_parity_syndrome_constraint(Some(1)), "Z₁ error");
        assert!(verify_parity_syndrome_constraint(Some(2)), "Z₂ error");
    }

    #[test]
    fn test_code_parameters() {
        let code = StabilizerCode { n: 3, k: 1, d: 1 };
        assert_eq!(code.n, 3);
        assert_eq!(code.k, 1);
        assert_eq!(code.correctable_errors(), 0); // d=1 means can correct 0 errors

        assert!((code.rate() - 1.0 / 3.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_error.rs
