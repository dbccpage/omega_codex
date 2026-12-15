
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
